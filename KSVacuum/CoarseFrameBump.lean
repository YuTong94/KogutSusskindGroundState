import KSVacuum.CoarseFrameOffsets

/-!
# A compactly supported Lipschitz cutoff on each periodic box
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

variable {N M T D : ℕ} [NeZero N] [NeZero M] [NeZero T] {x y : Vert N M T}

def ramp (D t : ℕ) : ℝ := min 1 (max 0 (2 - (t:ℝ)/D))

theorem ramp_bound (D t : ℕ) : ramp D t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem ramp_small (h : 0 < D) {t : ℕ} (a : t ≤ D) : ramp D t = 1 := by
  have e : (t:ℝ)/D ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast a)
  exact min_eq_left ((show 1 ≤ 2 - (t:ℝ)/D by linarith).trans (le_max_right ..))

theorem ramp_large (h : 0 < D) {t : ℕ} (a : 2*D ≤ t) : ramp D t = 0 := by
  have e : 2 ≤ (t:ℝ)/D := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast a)
  rw [ramp,max_eq_left (by linarith),min_eq_right zero_le_one]

theorem ramp_change (h : 0 < D) {t v : ℕ} (a : t ≤ v+1) :
    ramp D v - ramp D t ≤ 1/(D:ℝ) := by
  have e : (t:ℝ)/D ≤ (v:ℝ)/D + 1/D := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast a) (by positivity)
  have f : 0 ≤ 1/(D:ℝ) := by positivity
  unfold ramp
  simp only [min_def,max_def]
  split_ifs <;> linarith

def bump (D : ℕ) (x y : Vert N M T) :=
  ramp D ((Hessian.Grid.torus N M T).dist x y)

theorem bump_one (h : 0 < D) (b : Near D x y) : bump D x y = 1 :=
  ramp_small h ((Mesh.torus_iff ..).mpr b)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem bump_zero (h : 0 < D)
    (b : 2*D ≤ (Hessian.Grid.torus N M T).dist x y) : bump D x y = 0 :=
  ramp_large h b

theorem bump_step (h : 0 < D) (x : Vert N M T) (e : Edge N M T) :
    |bump D x e.1 - bump D x (tip e)| ≤ 1/(D:ℝ) := by
  let g := Hessian.Grid.torus N M T
  have a : g.dist e.1 (tip e) ≤ 1 := (Mesh.torus_iff ..).mpr (near_tip _)
  have b : g.dist (tip e) e.1 ≤ 1 := (g.sym ..).trans_le a
  exact abs_sub_le_iff.mpr ⟨
    ramp_change h ((g.triangle x e.1 (tip e)).trans (Nat.add_le_add le_rfl a)),
    ramp_change h ((g.triangle x (tip e) e.1).trans (Nat.add_le_add le_rfl b))⟩

end KSVacuum.Haar.Forest.Rect.CoarseFrame
