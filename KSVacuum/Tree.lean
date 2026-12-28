import KSVacuum.PeriodError

/-!
# Coordinate tree gauge on the finite torus

The based frame follows the bottom row and then each column. Interior
vertical edges and bottom-row tree edges are exactly trivialized. The seam
calculation keeps the two rooted periods explicit.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Axis
variable {N : ℕ}

def tree (hn : 0 < N) (U : Links) : Frame :=
  fun v => development U (liftSite (residue hn v.1, residue hn v.2))

theorem tree_periodic (hn : 0 < N) (U : Links) : Periodic N (tree hn U) := by
  intro v i
  cases i <;> simp [tree, move, residue_add]

theorem tree_frame (hn : 0 < N) {U : Links} (hu : Unitary U) : IsFrame (tree hn U) :=
  fun _ => development_isFrame hu _

theorem tree_eq (hn : 0 < N) (U : Links) (v : Site)
    (hx : 0 ≤ v.1 ∧ v.1 < N) (hy : 0 ≤ v.2 ∧ v.2 < N) :
    tree hn U v = development U v := by
  simp only [tree, liftSite, residue_cast, Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt hy.1 hy.2]

theorem tree_at_site (hn : 0 < N) (U : Links) (v : Sites N) :
    tree hn U (liftSite v) = development U (liftSite v) :=
  tree_eq hn U _ (by simp [liftSite]) (by simp [liftSite])

theorem tree_based (hn : 0 < N) (U : Links) : tree hn U 0 = 1 := by
  rw [tree_eq hn U _ (by simpa) (by simpa), development_origin]

theorem tree_vertical (hn : 0 < N) {U : Links} (hu : Unitary U)
    (a b : ℕ) (ha : a < N) (hb : b+1 < N) :
    gauge (tree hn U) U (a,b) y = 1 := by
  rw [gauge, twist, tree_eq hn U (a,b) (by simp; omega) (by simp; omega),
    development_y hu, tree_eq hn U (move _ _ _) (by simp [move]; omega)
      (by simp [move]; omega)]
  exact unit_star (development_isFrame hu _)

theorem tree_bottom (hn : 0 < N) {U : Links} (hu : Unitary U) (a : ℕ) (ha : a+1 < N) :
    gauge (tree hn U) U (a,0) x = 1 := by
  have hs : development U (a,0) * U (a,0) x = development U ((a:ℤ)+1,0) := by
    simp only [development_formula, line_zero, mul_one]
    rw [← line_succ hu]
    simp [move]
  rw [gauge, twist, tree_eq hn U (a,0) (by simp; omega) (by simp; omega), hs,
    tree_eq hn U (move _ _ _) (by simp [move]; omega) (by simp [move]; omega)]
  exact unit_star (development_isFrame hu _)

theorem development_error {U : Links} (hu : Unitary U) {δ : ℝ} (hc : Curvature U δ)
    (v : Sites N) (i : Axis) :
    ‖development U (liftSite v) * U (liftSite v) i - development U (move (liftSite v) i 1)‖ ≤
      N * δ := by
  have hδ := hc.nonneg
  rcases v with ⟨a,b⟩
  cases i with
  | x =>
    change ‖development U (a.val,b.val) * U (a.val,b.val) x -
      development U ((a.val:ℤ)+1,b.val)‖ ≤ _
    rw [development_formula, development_formula, ← line_succ hu, mul_assoc, mul_assoc,
      norm_mul_diff (line_unitary hu _ _ _), norm_sub_rev]
    have e := hc.edge_segment hu (a.val,0) x y b.val
    simp only [move, zero_add] at e
    simp only [move, Prod.fst_zero, Prod.snd_zero, zero_add, line_nat]
    exact e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast b.isLt.le) hδ)
  | y =>
    change ‖development U (a.val,b.val) * U (a.val,b.val) y -
      development U (a.val,(b.val:ℤ)+1)‖ ≤ _
    rw [development_y hu, sub_self, norm_zero]
    positivity

theorem development_seam_x {U : Links} (hu : Unitary U) (hp : Periodic N U) (b : ℤ) :
    ‖development U (N,b) - development U (0,b)‖ = ‖winding U N x - 1‖ := by
  have e : line U (N,0) y b = line U 0 y b := by
    simpa [move] using line_periodic hp 0 y x b
  rw [development_formula, development_formula, line_zero, line_nat, e, ← norm_diff_mul
    (line_unitary hu 0 y b) (winding U N x) 1]
  rfl

theorem development_seam_y {U : Links} (hu : Unitary U) (hp : Periodic N U)
    {δ : ℝ} (hc : Curvature U δ) (a : ℕ) (ha : a < N) :
    ‖development U (a,N) - development U (a,0)‖ ≤
      (N:ℝ)^2 * δ + ‖winding U N y - 1‖ := by
  have e := hc.rectangle hu 0 x y a N
  rw [segment_periodic hp] at e
  simp only [move, Prod.fst_zero, Prod.snd_zero, zero_add] at e
  rw [development_formula, development_formula, line_zero, line_nat, line_nat, mul_one]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (winding U N y * segment U 0 x a) _).trans
  apply add_le_add
  · apply e.trans
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha.le)
      (mul_nonneg (by positivity) hc.nonneg)
  · rw [← norm_diff_mul (segment_unitary hu 0 x a) (winding U N y) 1, one_mul]

theorem tree_seam (hn : 0 < N) {U : Links} (hu : Unitary U) (hp : Periodic N U)
    {δ : ℝ} (hc : Curvature U δ) (v : Sites N) (i : Axis) :
    ‖development U (move (liftSite v) i 1) - tree hn U (move (liftSite v) i 1)‖ ≤
      (N:ℝ)^2 * δ + ‖winding U N i - 1‖ := by
  have hδ := hc.nonneg
  rcases v with ⟨a,b⟩
  cases i with
  | x =>
    change ‖development U ((a.val:ℤ)+1,b.val) - tree hn U ((a.val:ℤ)+1,b.val)‖ ≤ _
    rcases lt_or_eq_of_le (show (a.val:ℤ)+1 ≤ N by omega) with h | h
    · rw [tree_eq hn _ _ (by dsimp; omega) (by dsimp; omega), sub_self, norm_zero]
      positivity
    · have he : tree hn U (N,b.val) = tree hn U (0,b.val) := by
        simpa [move] using tree_periodic hn U (0,b.val) x
      rw [h, he, tree_eq hn _ _ (by dsimp; omega) (by dsimp; omega), development_seam_x hu hp]
      exact le_add_of_nonneg_left (by positivity)
  | y =>
    change ‖development U (a.val,(b.val:ℤ)+1) - tree hn U (a.val,(b.val:ℤ)+1)‖ ≤ _
    rcases lt_or_eq_of_le (show (b.val:ℤ)+1 ≤ N by omega) with h | h
    · rw [tree_eq hn _ _ (by dsimp; omega) (by dsimp; omega), sub_self, norm_zero]
      positivity
    · have he : tree hn U (a.val,N) = tree hn U (a.val,0) := by
        simpa [move] using tree_periodic hn U (a.val,0) y
      rw [h, he, tree_eq hn _ _ (by dsimp; omega) (by dsimp; omega)]
      exact development_seam_y hu hp hc a.val a.isLt

theorem tree_residual (hn : 0 < N) {U : Links} (hu : Unitary U) (hp : Periodic N U)
    {δ : ℝ} (hc : Curvature U δ) (v : Site) (i : Axis) :
    ‖gauge (tree hn U) U v i - 1‖ ≤
      N*δ + ((N:ℝ)^2 * δ + ‖winding U N i - 1‖) := by
  rw [← (periodic_gauge (tree_periodic hn U) hp).restrict hn v]
  let w := (residue hn v.1, residue hn v.2)
  have ht := tree_frame hn hu (move (liftSite w) i 1)
  rw [gauge, twist, ← norm_diff_mul ht, mul_assoc _ (star _) _, star_unit ht,
    mul_one, one_mul, tree_at_site]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (development_error hu hc w i) (tree_seam hn hu hp hc w i))

end KSVacuum
