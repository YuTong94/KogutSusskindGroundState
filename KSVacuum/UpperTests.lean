import KSVacuum.AdmissibleBall
import KSVacuum.TreeGauge

/-!
# The upper chart lies in a polynomially enlarged small cube

This is the reverse inclusion needed to bound the density on the full
retained set. The principal-angle restriction prevents other logarithm
branches from being counted as small links.
-/

noncomputable section
open scoped Quaternion
open Real NormedSpace
namespace KSVacuum.Weak
open Coordinates
variable {L M : ℕ} {ι : Type*} [Fintype ι] {x b : ℝ}

def principal (hl : 0 < L) (z : Space hl ι) :=
  ∀ j s, ‖angle hl z j s‖ < 2*Real.pi

theorem spatial_principal {hl : 0 < L} {z : Space hl ι} (h : principal hl z)
    (j : ι) (v : Site) (i : Axis) : ‖spatial hl z j v i‖ < 2*Real.pi := by
  unfold spatial branchFill
  split
  · rw [norm_zero]; positivity
  · exact h _ _

theorem temporal_principal {hl : 0 < L} {z : Space hl ι} (h : principal hl z)
    (j : ι) (v : Site) : ‖temporal hl z j v‖ < 2*Real.pi := by
  unfold temporal rootFill
  split
  · rw [norm_zero]; positivity
  · exact h _ _

theorem temporal_skew (hl : 0 < L) (z : Space hl ι) (j : ι) (v : Site) :
    (temporal hl z j v).re = 0 := by
  unfold temporal rootFill
  split <;> rfl

theorem principal_ball {hl : 0 < L} {z : Space hl ι}
    (hx : 0 < x) (hx' : x ≤ 1) (hz : z ∈ Metric.ball 0 (x^ρ)) : principal hl z := by
  intro j s
  have h : ‖z‖ < x^ρ := by simpa using hz
  have e := rpow_le_one hx.le hx' (show 0 ≤ ρ by unfold ρ; norm_num)
  have hπ := sin_le (show 0 ≤ Real.pi/2 by positivity)
  rw [sin_pi_div_two] at hπ
  linarith [angle_bound hl z j s]

variable {hl : 0 < L} {z : Space hl ι} {r : Plan L M} {τ : ι → ι} {w : ι → ℍ}

namespace Retained
variable (t : Retained hl r τ w b x z)
include t

theorem space_bound (hr : r.Large) (hp : principal hl z) (hb : 0 < b) (h : b ≤ x)
    (j : ι) (v : Site) (i : Axis) : ‖Coordinates.spatial hl z j v i‖ ≤ 4*Real.pi*(L:ℝ)^4*x^η := by
  let A := Coordinates.spatial hl z j
  have ha := spatial_angular hl z j
  have hu := expLinks_unitary ha 1
  have hper : Periodic L (expLinks A 1) := by
    intro u k
    funext a
    simp only [expLinks,A,spatial_periodic hl z j u k]
  have hc : Curvature (expLinks A 1) (x^η) := by
    intro u
    have he := ((chord_round (plaquette_unitary hu u)).1.trans (t.spatial j u)).trans
      (rpow_le_rpow hb.le h eta_pos.le)
    exact le_trans (by linarith [norm_nonneg (plaquette (expLinks A 1) u - 1)] :
      _ ≤ 2*‖plaquette (expLinks A 1) u - 1‖) he
  have e := angular_bound hr hl hu hper hc (t.winding j) v i
  have he := tree_of_ZeroTree hl (spatial_tree hl z j)
  simp only [residualLog,gauge,twist,he,star_one,one_mul,mul_one] at e
  rw [expLinks,one_smul,angularLog_exp (ha v i) (spatial_principal hp j v i)] at e
  exact e

theorem time_bound (hw : ∀ j, ‖w j‖ = 1) (hp : principal hl z) (hb : 0 < b) (h : b ≤ x)
    (j : ι) (v : Sites L) :
    ‖temporal hl z j (liftSite v)‖ ≤ 2*Real.pi*L*x^η := by
  let A := expLinks (Coordinates.spatial hl z j) 1
  let B := expLinks (Coordinates.spatial hl z (τ j)) 1
  let W := timeExp (temporal hl z j) (w j)
  have ha := expLinks_unitary (spatial_angular hl z j) 1
  have hc := expLinks_unitary (spatial_angular hl z (τ j)) 1
  have hu : IsFrame W := by
    intro u
    unfold W
    rw [timeExp,norm_mul,angular_exp_norm (temporal_skew hl z j u),hw,one_mul]
  have ht : TimeRegular A B W (x^η) := by
    intro u i
    have h₁ : ‖W u * B u i‖ = 1 := by rw [norm_mul,hu u,hc u i,one_mul]
    have h₂ : ‖mixedFace A B W u i‖ = 1 := by
      rw [mixedFace,norm_mul,norm_mul,Quaternion.norm_star,ha u i,hu _,h₁,one_mul,one_mul]
    have he := ((chord_round h₂).1.trans (t.mixed j u i)).trans
      (rpow_le_rpow hb.le h eta_pos.le)
    rw [mixedFace,← norm_diff_mul h₁,mul_assoc _ (star _) _,star_unit h₁,mul_one,one_mul] at he
    linarith only [he,norm_nonneg (A u i * W (move u i 1) - W u * B u i)]
  have e := time_distance hl ha hc ht v
  simp only [timeTree,across,tree_of_ZeroTree hl (spatial_tree hl z j),
    tree_of_ZeroTree hl (spatial_tree hl z (τ j)),star_one,one_mul,mul_one] at e
  have k := temporal_skew hl z j (liftSite v)
  have eq : W 0 = w j := by simp [W,timeExp,temporal_root]
  rw [eq,show W (liftSite v) = NormedSpace.exp ((1/2:ℝ) • temporal hl z j (liftSite v)) * w j
    from rfl] at e
  have e' : ‖NormedSpace.exp ((1/2:ℝ) • temporal hl z j (liftSite v)) - 1‖ ≤ 2*L*x^η := by
    rw [← norm_diff_mul (hw j),one_mul]
    exact e
  rw [← round_exp k (temporal_principal hp j _).le]
  exact ((chord_round (angular_exp_norm k _)).2.trans
    (mul_le_mul_of_nonneg_left e' pi_pos.le)).trans_eq (by ring)

end Retained
end KSVacuum.Weak
