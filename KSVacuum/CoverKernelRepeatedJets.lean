import KSVacuum.CoverKernelCoordinate

/-!
# Higher derivatives of the repeated stationary point and inverse chart
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Filter Topology
namespace Sheets
variable {I A Ω : Type} {r : ℕ}

open Coordinates
variable [Fintype I] [Fintype A] [Fintype Ω]
variable {F : Ω → (A → ℝ) → ℝ} {p : Ω → A → Lift I} {v : I → ℝ}

variable [NeZero r]

open Metric

theorem repeat_entry {k : ℕ} {U : (Copies I r → ℝ) → ℝ} {f : (I → ℝ) → ℝ}
    (e : ∀ᶠ x in 𝓝 v, f x = U (duplicate I r x))
    (a : ContDiffAt ℝ k U (duplicate I r v)) (j : Fin k → I) :
    entry f v j = ∑ b : Fin k → Copies I r,
      if (fun i => (b i).1) = j then entry U (duplicate I r v) b else 0 := by
  let q : Copies I r → Lift I := fun i => (i.1,0)
  have u : f =ᶠ[𝓝 v] U ∘ sample q := e
  have t := sample_entry q j (f:=U) (v:=v) a
  unfold entry at *
  rw [(u.iteratedFDeriv ℝ k).eq_of_nhds]
  exact t

variable {T : Type} [Fintype T]
variable {R : ℝ} {k : ℕ} {x : T → ℝ}
variable {W : (T → ℝ) → I → ℝ} {Y : (Copies T r → ℝ) → Copies I r → ℝ}
variable {Z : (T → ℝ) → Ω → (A → ℝ) → ℝ}

theorem stationary_jets (i : Copies I r) (j : Fin k → T)
    (a : ContDiffAt ℝ k (fun y => Y y i) (duplicate T r x))
    (g : ∀ᶠ w in 𝓝 x, (∀ u, ContDiffAt ℝ 1 (Z w u) (sample (p u) (W w))) ∧
      Coordinates.force (action p (Z w)) (W w) = 0 ∧ W w ∈ closedBall 0 R ∧
      Set.InjOn (Coordinates.force (repeated r p (Z w))) (closedBall 0 R) ∧
      Y (duplicate T r w) ∈ closedBall 0 R ∧
      Coordinates.force (repeated r p (Z w)) (Y (duplicate T r w)) = 0) :
    entry (fun w => W w i.1) x j = ∑ b : Fin k → Copies T r,
      if (fun l => (b l).1) = j then
        entry (fun w => Y w i) (duplicate T r x) b else 0 := by
  refine repeat_entry ?_ a j
  filter_upwards [g] with w m
  obtain ⟨h,s,d,t,c,u⟩ := m
  exact congrFun (stationary_repeat h s d t c u).symm i

variable [DecidableEq I]
variable {α c M V L : ℝ} {n : ℕ} {G : Grid I} {H : Grid (Copies I r)}
variable {Q : (I → ℝ) → Mat I} {U : (Copies I r → ℝ) → Mat (Copies I r)}

theorem back_jets (a : Family G α c M V n R L Q) (b : Family H α c M V n R L U)
    (s : Small V α c M n L R) (t : 0 < R)
    (h : ∀ x ∈ ball 0 R, Intertwines Prod.fst (Q x) (U (duplicate I r x)))
    (w : v ∈ ball 0 (2*cutScale V α c M R n))
    (i : Copies I r) (j : Fin k → I)
    (u : ContDiffAt ℝ k (fun y => back (chart U) (closedBall 0 R) y i) (duplicate I r v)) :
    entry (fun y => back (chart Q) (closedBall 0 R) y i.1) v j =
      ∑ b : Fin k → Copies I r, if (fun l => (b l).1) = j then
        entry (fun y => back (chart U) (closedBall 0 R) y i) (duplicate I r v) b else 0 := by
  have z : ∀ᶠ y in 𝓝 v, back (chart Q) (closedBall 0 R) y i.1 =
      back (chart U) (closedBall 0 R) (duplicate I r y) i := by
    filter_upwards [isOpen_ball.mem_nhds w] with y e
    exact congrFun (back_repeat a b s t h (ball_subset_closedBall e)).symm i
  refine (repeat_entry (f:=fun y => back (chart Q) (closedBall 0 R) y i.1) z u j).trans ?_
  exact sum_congr rfl fun _ _ => conditional_eq Iff.rfl _

end Sheets

end KSVacuum.Hessian.Cover
