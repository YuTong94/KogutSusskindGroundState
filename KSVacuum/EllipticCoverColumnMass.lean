import KSVacuum.EllipticCoverRowMass

/-!
# Column masses for the infinite matrix by finite windows
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable {g f : AxisMap k} {e l : Bool} {H : ℝ} {z p : Point} {a : Fin 3}

def Columns (g f : AxisMap k) :=
  ∀ (a : Fin 3) (p : Point), Summable (fun z => ‖entry g f a p z‖) ∧
    (∑' z, ‖entry g f a p z‖) ≤ 1

theorem reduce_inj (S : Finset Point) :
    ∀ᶠ d in atTop, Set.InjOn (reduce (width d)) S := by
  filter_upwards [(eventually_all_finite S.finite_toSet).mpr (fun z _ => rep_agrees z)]
    with d h u hu v hv e
  exact (h u hu).symm.trans ((congrArg rep e).trans (h v hv))

variable (s r : Pattern n) (hb : 0 < b) [NeZero b]

theorem finite_mass (a : Fin 3) (p : Point) (d : ℕ) :
    (∑ z, ‖paddedEntry s r hb a p d z‖) ≤ 1 := by
  simp only [paddedEntry,cellEntry,Complex.norm_real,norm_of_nonneg (kernel2_nonneg ..)]
  have m : 1 ≤ ((b*n:ℕ):ℝ) := by exact_mod_cast (s.axis hb).large
  exact (le_mul_of_one_le_left (sum_nonneg (fun _ _ => kernel2_nonneg ..)) m).trans
    ((mass s hb d).plane (mass r hb d) _ _ _)

theorem mass_window (a : Fin 3) (p : Point) (S : Finset Point) :
    ∑ z ∈ S, ‖entry (s.axis hb) (r.axis hb) a p z‖ ≤ 1 := by
  apply le_of_tendsto (tendsto_finsetSum S (fun z _ => (matrix_limit s r hb a p z).norm))
  filter_upwards [reduce_inj S] with d h
  refine le_trans ?_ (finite_mass s r hb a p d)
  rw [← sum_image (f := fun z => ‖paddedEntry s r hb a p d z‖) h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)

omit [NeZero b] in
theorem columns : Columns (s.axis hb) (r.axis hb) := by
  let : NeZero b := ⟨hb.ne'⟩
  intro a p
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) (mass_window s r hb a p),
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (mass_window s r hb a p)⟩

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
