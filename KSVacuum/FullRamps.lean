import KSVacuum.ScheduledRamps
import KSVacuum.CutoffSymmetry
import KSVacuum.EvolutionIntertwining

/-!
# Lifting the adiabatic theorem to unrestricted evolution

Simulating the full finite Hamiltonians on a physical input gives the
same error bound. No gap along the unrestricted path is required.
-/

noncomputable section
open Module
namespace KSVacuum.Physical.Ramp
open Poly Adiabatic
attribute [local instance] complete

variable {N m n : ℕ} {hn : 0 < N} {j : Sector} {hm : 1 < m} {a X T δ : ℝ}
  {hd : 2 ≤ finrank ℂ (band hn .physical n)}

theorem hermitian (hm : 1 < m) (x u : ℝ) :
    (H (embed hn j n) hm x u).toLinearMap.IsSymmetric := by
  intro v w
  rw [ContinuousLinearMap.coe_coe,H_apply,H_apply]
  exact compressed_symmetric _ _ _ _ _ _

theorem physical_H (hm : 1 < m) (x u : ℝ) (v : band hn .physical n) :
    H (embed hn .full n) hm x u (liftBand hn n v) =
      liftBand hn n (H (embed hn .physical n) hm x u v) := by
  rw [H_apply,H_apply,intertwine]

def target (hn : 0 < N) (hm : 1 < m) (hd : 2 ≤ finrank ℂ (band hn .physical n))
    (x u : ℝ) := liftBand hn n (vector (embed hn .physical n) hm hd x u)

theorem target_unit (hd : 2 ≤ finrank ℂ (band hn .physical n)) (hm : 1 < m) (x u : ℝ) :
    ‖target hn hm hd x u‖ = 1 := by
  rw [target,LinearIsometry.norm_map,vector_unit]

structure FullFollows (hn : 0 < N) (hm : 1 < m) (hd : 2 ≤ finrank ℂ (band hn .physical n))
    (a X T δ : ℝ) : Prop where
  phases : ∃ F G, UnitaryPath (up (embed hn .full n) hm a X) T F ∧
    UnitaryPath (down (embed hn .full n) hm X) T G ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖c • target hn hm hd X 0 - G 1 (F 1 (target hn hm hd a 1))‖ ≤ δ

theorem Follows.full (f : Follows (embed hn .physical n) hm hd a X T δ)
    (ha : 0 < a) (h : a ≤ X) : FullFollows hn hm hd a X T δ := by
  let J := liftBand hn n
  let U := embed hn .full n
  obtain ⟨P,Q,p,q,c,hc,e⟩ := f.phases
  obtain ⟨F,hF⟩ := unitary_path_exists T (up_data U hm ha h).continuous
    (fun _ _ => hermitian _ _ _)
  obtain ⟨G,hG⟩ := unitary_path_exists T (down_data U hm (ha.trans_le h)).continuous
    (fun _ _ => hermitian _ _ _)
  have h₁ : 1 ∈ interval := ⟨zero_le_one,le_rfl⟩
  have k (v) : F 1 (J v) = J (P 1 v) :=
    p.intertwine hF J (fun _ _ => physical_H hm _ _) h₁ v
  have l (v) : G 1 (J v) = J (Q 1 v) :=
    q.intertwine hG J (fun _ _ => physical_H hm _ _) h₁ v
  refine ⟨F,G,hF,hG,c,hc,?_⟩
  change ‖c • J _ - G 1 (F 1 (J _))‖ ≤ δ
  rw [k,l,← map_smul,← map_sub,J.norm_map]
  exact e

end KSVacuum.Physical.Ramp
