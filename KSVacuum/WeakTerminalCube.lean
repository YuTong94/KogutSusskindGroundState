import KSVacuum.WeakTerminalVolume
import KSVacuum.WeakTerminalAngles
import KSVacuum.ArrayChartGeometry
import KSVacuum.ChartDensity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The principal angular domain lies inside the product Haar chart
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

open Atlas.ArrayChart

theorem small_link_box : ∃ d : ℝ, Atlas.LinkBox d ∧ 3*d ≤ 1 := by
  obtain ⟨u,h⟩ := Atlas.link_box
  let d := min u (1/3)
  have p : 0 < d := lt_min h.pos (by norm_num)
  have e : d ≤ u := min_le_left _ _
  exact ⟨d,⟨p,fun x a => h.inverse x (a.trans_le e),by linarith [h.small],
    fun x a => h.lower x (a.trans_le e),fun x a => h.upper x (a.trans_le e)⟩,
    by linarith [show d ≤ 1/3 from min_le_right _ _]⟩

theorem triples_le (z : Space hl (Fin n)) (i : Labels hl n) :
    ‖triples hl z i‖ ≤ ‖angle hl z i.1 i.2‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro a
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [angle_sq]
  exact Finset.single_le_sum (f := fun b => ‖z (i.1,i.2,b)‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)

theorem angle_le (z : Space hl (Fin n)) (i : Labels hl n) :
    ‖angle hl z i.1 i.2‖ ≤ 3 * ‖triples hl z i‖ := by
  have h (a : Fin 3) : ‖z (i.1,i.2,a)‖^2 ≤ ‖triples hl z i‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (triples hl z i) a) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [angle_sq,Fin.sum_univ_three]
  nlinarith [h 0,h 1,h 2,sq_nonneg ‖triples hl z i‖]

variable {d : ℝ}

theorem cube_small (s : 3*d ≤ 1) {z : Space hl (Fin n)} (a : z ∈ cube hl d)
    (j : Fin n) (q : Slot hl) : ‖angle hl z j q‖ ≤ 1 := by
  have e := (mem_coords (triples hl z)).mp a (j,q)
  exact (angle_le hl z (j,q)).trans (by linarith)

theorem cube_principal (s : 3*d ≤ 1) {z : Space hl (Fin n)} (a : z ∈ cube hl d) :
    principal hl z :=
  fun j q => (cube_small hl s a j q).trans_lt (by linarith [Real.pi_gt_three])

theorem cube_rotates (h : Atlas.LinkBox d) {z : Space hl (Fin n)} (a : z ∈ cube hl d) :
    rotations hl z ∈ restriction hl d := by
  have e : put (1 : Values hl n) (triples hl z) = rotations hl z := by
    funext i
    simp [put,rotations]
  rw [← e]
  exact put_mem h (1 : Values hl n) (triples hl z) a

theorem domain_cube {m M N : ℕ} {hm : 1 < m} {x b : ℝ}
    (r : Plan L M) (hr : r.Large) (g : GridAt m hm N x b L) (hx : 0 < x) (u : 1 ≤ R x)
    (p : ChartScale m) (e : p.d x < d) (Ω : GroupQ) :
    domain hl r (finRotate n) (twist Ω) b x ⊆ cube hl d := by
  intro z a
  refine (mem_coords (triples hl z)).mpr fun i => (triples_le hl z i).trans_lt ?_
  exact ((a.2.to_cube a.1 hr (twist_unit Ω) g hx u p).2 i.1 i.2).trans_lt e

end KSVacuum.Weak.TerminalChart
