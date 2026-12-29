import KSVacuum.LocalJetPencil

/-!
# Uniform spatial tests on the entire compact resolvent paths
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)
variable {H K : (I → ℝ) → Mat I} {u v : I → ℝ}
open scoped MatrixOrder
variable [DecidableEq I] {c M R L : ℝ} {a b : ℝ → ℝ}
  (q : Family G α c M V s R L H)
  (h : ∀ z ∈ ball 0 R, MatrixTest G β n B z H)
  (e : 0 < β) (l : 0 ≤ B) (hx : x ∈ ball 0 R)

def pathRate (α c M β : ℝ) (n : ℕ) := invRate (min β (decay α c M)) n

def pathCost (V α c M β B : ℝ) (s n : ℕ) :=
  invCost V (min β (decay α c M)) (B+1) (2 / margin c) s n

include q e in
omit [DecidableEq I] in
theorem path_rate (n : ℕ) : 0 < pathRate α c M β n ∧ pathRate α c M β n ≤ β :=
  let t := inv_rate (lt_min e q.center.range.1) n
  ⟨t.1,t.2.trans (min_le_left ..)⟩

theorem path_cost (hc : 0 < c) (V α M β B : ℝ) (s n : ℕ) :
    0 ≤ pathCost V α c M β B s n :=
  (div_nonneg (by norm_num) (margin_pos hc).le).trans (inv_cost ..)

include q h e l hx in
theorem normalized_resolvent {a b : ℝ} (u : a ∈ Set.Icc (0:ℝ) 1) (v : b ∈ Set.Icc (0:ℝ) 1)
    (d : 1 ≤ a+b) :
    MatrixTest G (pathRate α c M β n) n (pathCost V α c M β B s n) x
      (fun y => (pencil (H y) a b)⁻¹) := by
  have g := q.control _ (ball_subset_closedBall hx)
  have t := (h x hx).pencil_test l (a := a) (b := b)
    (by rw [abs_of_nonneg u.1]; exact u.2) (by rw [abs_of_nonneg v.1]; exact v.2)
  have r : 0 ≤ 2 / margin c := div_nonneg (by norm_num) (margin_pos g.gap).le
  have y := t.weaken (by positivity) (min_le_left β (decay α c M)) le_rfl le_rfl
  apply y.inverse (lt_min e g.range.1) q.geometry q.volume (by positivity) r
    (pencil_nonsingular (q.definite (ball_subset_closedBall hx)) u.1 v.1 d)
  intro i j
  exact (g.uniform_entry u.1 v.1 d i j).trans
    (mul_le_mul_of_nonneg_left (attenuate_mono G (min_le_right ..) i j) r)

include q h
theorem joint_resolvent (d : Hessian.Path a b)
    (da : ContDiff ℝ ∞ a) (db : ContDiff ℝ ∞ b) (i j : I) :
    Joint (ball 0 R) (fun y t => (pencil (H y) (a t) (b t))⁻¹ i j) := by
  intro z hz t ht
  obtain ⟨u,v,p⟩ := d.positive t ht
  apply inverse_entry_smooth (Q := fun y : (I → ℝ) × ℝ => pencil (H y.1) (a y.2) (b y.2))
    _ (pencil_nonsingular (q.definite (ball_subset_closedBall hz)) u v p)
  intro k l
  simp only [pencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((da.contDiffAt.comp (z,t) contDiffAt_snd).mul
    ((h z hz k l).smooth.comp (z,t) contDiffAt_fst)).add
    ((db.contDiffAt.comp (z,t) contDiffAt_snd).mul contDiffAt_const)

include e l hx in
theorem integrated_resolvent (d : Hessian.Path a b)
    (da : ContDiff ℝ ∞ a) (db : ContDiff ℝ ∞ b)
    (p : ∀ t ∈ Set.Icc (0:ℝ) 1, a t ≤ 1 ∧ b t ≤ 1) :
    MatrixTest G (pathRate α c M β n) n (pathCost V α c M β B s n) x
      (fun y => Hessian.integral (fun t => (pencil (H y) (a t) (b t))⁻¹)) := by
  apply MatrixTest.integrate isOpen_ball hx (joint_resolvent q h d da db)
  intro t ht
  obtain ⟨u,v,z⟩ := d.positive t ht
  exact normalized_resolvent q h e l hx ⟨u,(p t ht).1⟩ ⟨v,(p t ht).2⟩ z

end KSVacuum.Hessian.Coordinates
