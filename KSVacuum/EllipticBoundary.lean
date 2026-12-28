import KSVacuum.EllipticForce

/-!
# Boundary data for a column of the exact unequal-torus inverse
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)

def responseSlice (g f : AxisMap k) (v : System N m) : Slice N :=
  ⟨v.1,physicalForce g f N m v.2.1⟩

def sampled (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (i : Link m) (σ : ℝ) (d : Fin T) :=
  responseSlice g f (columnResponse h p' hc e i σ d)

theorem from_system (hp : 0 ≤ α) (l : α ≤ β) (d : ColumnMass g m N)
    (b : ColumnMass f m N) (u : System N m) (s : ‖(weights g f β z m).up u‖ ≤ H) :
    Boundary (responseSlice g f u) k α (exp (4*α)*H) z := by
  have p := (norm_nonneg _).trans s
  constructor
  · intro a
    apply (weighted_component k z u.1 l a).trans
    exact ((norm_fst_le ((weights g f β z m).up u)).trans s).trans
      (le_mul_of_one_le_left p (one_le_exp (by positivity)))
  intro a
  refine force_decay hp l d b u.2.1 p (fun j => ?_) a
  have v := (norm_fst_le ((weights g f β z m).up u).2).trans
    ((norm_snd_le ((weights g f β z m).up u)).trans s)
  exact (weighted_point (fun t : Link m => coarseProfile g f β z t.2) u.2.1 j).trans v

def boundaryCost (B : ℝ) := exp 1 * jointBound B

theorem boundaryCost_nonneg (B : ℝ) : 0 ≤ boundaryCost B :=
  mul_nonneg (exp_pos _).le (joint_nonneg _)

theorem boundary_rate (p : 0 < B) : ∃ α, Rate B α ∧ α ≤ jointExponent B :=
  rate_exists p (joint_positive p)

theorem sampled_boundary (r : Rate B α) (l : α ≤ jointExponent B) (d : ColumnMass g m N)
    (b : ColumnMass f m N) (i : Link m) (σ : ℝ) (j : Fin T) :
    Boundary (sampled h p' hc e i σ j) k α
      (boundaryCost B * exp (-α * timeDistance j)) (anchor g f N i.2) := by
  have s := l.trans (min_le_left _ _)
  have t := l.trans (min_le_right _ _)
  refine (from_system r.pos.le s d b _ (columnResponse_norm h p' hc e i σ j)).mono ?_
  rw [boundaryCost,mul_assoc]
  have u : -timeRate B * timeDistance j ≤ -α * timeDistance j :=
    mul_le_mul_of_nonneg_right (neg_le_neg t) (by positivity)
  exact mul_le_mul (exp_le_exp.mpr (by linarith [r.pos,r.small]))
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr u) (joint_nonneg _))
    (mul_nonneg (joint_nonneg _) (exp_pos _).le) (exp_pos _).le

end KSVacuum.Uneven.Slab.Elliptic
