import KSVacuum.HaarTree

/-!
# Identifying the Haar construction with quaternion tree gauge

The representation into quaternions can be any group representation
taking the edge values to the corresponding unit links.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum.Haar
variable {N : ℕ} {G : Type*} [Group G] (hn : 0 < N) (ρ : G →* ℍ)
  {U : Edge N → G} {A : Links}

theorem map_path (u : Fin (N-1) → G) (v : Site) (i : Axis)
    (h : ∀ j : Fin (N-1), ρ (u j) = A (move v i j.val) i)
    (j : ℕ) (hj : j < N) : ρ (transport u j) = segment A v i j := by
  induction j with
  | zero => exact map_one _
  | succ j ih =>
    have he : j < N-1 := by omega
    rw [transport,dite_eq_left he,map_mul,ih (by omega),h,segment]

theorem map_frame (h : ∀ e : Edge N, ρ (U e) = A (liftSite e.1) e.2) (v : Sites N) :
    ρ (frame hn (fun i => U i.val) v) = tree hn A (liftSite v) := by
  rw [frame,map_mul,tree_at_site,liftSite,development_formula,line_nat,line_nat]
  apply congrArg₂ (· * ·)
  · apply map_path _ _ _ _ _ _ v.1.isLt
    intro j
    simpa [bottom,liftSite,move] using h (bottom hn j).val
  · apply map_path _ _ _ _ _ _ v.2.isLt
    intro j
    simpa [vertical,liftSite,move] using h (vertical v.1 j).val

theorem map_fix (hu : Unitary A)
    (h : ∀ e : Edge N, ρ (U e) = A (liftSite e.1) e.2) (i : Free N) :
    ρ (fix hn U i) = gauge (tree hn A) A (liftSite i.val.1) i.val.2 := by
  let w := move (liftSite i.val.1) i.val.2 1
  let g := frame hn (fun i => U i.val) (target hn i.val)
  have e : ρ g = tree hn A w := (map_frame hn ρ h _).trans
    ((tree_periodic hn A).restrict hn w)
  have ei : ρ g⁻¹ = star (tree hn A w) := by
    rw [← e,← one_mul (star _),← map_one ρ,← inv_mul_cancel g,map_mul,mul_assoc,
      unit_star (e ▸ tree_frame hn hu w),mul_one]
  unfold fix gauge twist
  rw [map_mul,map_mul,map_frame hn ρ h,h,ei]

end KSVacuum.Haar
