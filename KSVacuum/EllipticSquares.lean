import KSVacuum.EllipticFar

/-!
# Closed observation squares and local Euclidean norms
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}
open Hessian

def box (k : ℕ) (R : ℝ) (z : Site N) :=
  univ.filter fun x => (PlaneGrid N).d z x ≤ (k:ℝ)*R

theorem mem_box {x : Site N} :
    x ∈ box k R z ↔ (PlaneGrid N).d z x ≤ (k:ℝ)*R := by simp [box]

theorem box_count (p : 1 ≤ (k:ℝ)*R) (z : Site N) :
    ((box k R z).card:ℝ) ≤ (4*k*R:ℝ)^2 := by
  let j := ⌊(k:ℝ)*R⌋₊
  have v : (PlaneGrid N).Volume 4 2 := by
    convert (Grid.cycle_volume N).box (Grid.cycle_volume N) (by norm_num) using 1
    norm_num
  have b : box k R z ⊆ (PlaneGrid N).ball (j+1:ℝ) z := by
    intro y h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Grid.flip]
    exact (mem_box.mp h).trans_lt (Nat.lt_floor_add_one _)
  have l : (j:ℝ) ≤ k*R := Nat.floor_le (by linarith)
  have t : (1:ℝ)+j ≤ 2*k*R := by linarith
  apply (Nat.cast_le.mpr (card_le_card b)).trans
  apply (v z j).trans
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t 2)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

def cut (S : Finset (Site N)) (v : Nodes N) : Nodes N :=
  WithLp.toLp 2 (fun x => if x ∈ S then v x else 0)

omit [NeZero N] in
theorem cut_at (S : Finset (Site N)) (v : Nodes N) (x : Site N) :
    cut S v x = if x ∈ S then v x else 0 := rfl

variable {S : Finset (Site N)}

theorem cut_norm (S : Finset (Site N)) (v : Nodes N) :
    ‖cut S v‖ = window S v := by
  unfold window
  rw [← sqrt_sq (norm_nonneg (cut S v)),EuclideanSpace.norm_sq_eq]
  simp [cut_at,apply_ite]

theorem cut_le (S : Finset (Site N)) (v : Nodes N) : ‖cut S v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [cut_norm,window,sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

omit [NeZero N] in
theorem cut_add (S : Finset (Site N)) (v w : Nodes N) :
    cut S (v+w) = cut S v + cut S w := by
  ext i
  by_cases p : i ∈ S <;> simp [cut_at,p]

omit [NeZero N] in
theorem cut_sub (S : Finset (Site N)) (v w : Nodes N) :
    cut S (v-w) = cut S v - cut S w := by
  ext i
  by_cases p : i ∈ S <;> simp [cut_at,p]

theorem cut_point (hH : 0 ≤ H) (l : ∀ y ∈ S, ‖v y‖ ≤ H) :
    ‖cut S v‖ ≤ √(S.card:ℝ) * H := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [cut_norm,window,sq_sqrt (by positivity),mul_pow,sq_sqrt (Nat.cast_nonneg _),
    ← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y hy => pow_le_pow_left₀ (norm_nonneg _) (l y hy) 2

theorem box_point (p : 1 ≤ (k:ℝ)*R) (hH : 0 ≤ H) (l : ∀ y ∈ box k R z, ‖v y‖ ≤ H) :
    ‖cut (box k R z) v‖ ≤ 4*(k:ℝ)*R*H := by
  apply (cut_point hH l).trans
  apply mul_le_mul_of_nonneg_right _ hH
  exact sqrt_le_iff.mpr ⟨by linarith, box_count p z⟩

end KSVacuum.Uneven.Slab.Elliptic
