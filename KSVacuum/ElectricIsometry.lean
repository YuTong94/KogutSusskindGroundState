import KSVacuum.WordIntertwining
import KSVacuum.ClosedEnergy

/-!
# Extension of Casimir symmetries to the full form domain
-/

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test
attribute [local instance] complete

variable {N : ℕ} {hn : 0 < N}

def approx (hn : 0 < N) (n : ℕ) (v : Hilbert N) : States hn .full :=
  encode hn n ((space N n).orthogonalProjectionOnto v)

theorem approx_value (n : ℕ) (v : Hilbert N) : (approx hn n v).val = proj N n v := rfl

theorem approx_energy (n : ℕ) (v : Hilbert N) : casimir (approx hn n v) = probe hn n v := rfl

namespace PreservesWords
variable {U : Hilbert N →ₗᵢ[ℂ] Hilbert N} (a : PreservesWords U)
include a

theorem commutes (n : ℕ) (v : Hilbert N) :
    proj N n (U v) = U (proj N n v) := commute (fun _ => a.stable) v

theorem test_eq (hn : 0 < N) (n : ℕ) (v : Hilbert N) : probe hn n (U v) = probe hn n v := by
  have h : U (approx hn n v).val = (approx hn n (U v)).val := (a.commutes n v).symm
  have k := a.electric_band hn (v := approx hn n v) (v' := approx hn n (U v)) h
    (u := approx hn n v) (u' := approx hn n (U v)) (proj_member n v) h
  rw [electric_diag,electric_diag] at k
  exact Complex.ofReal_injective k

theorem smooth_map (v : States hn .full) : U v.val ∈ sobolev hn :=
  probe_domain (r := casimir v) fun n => (a.test_eq hn n v.val).le.trans (probe_le n v)

def act (hn : 0 < N) (a : PreservesWords U) : States hn .full →ₗᵢ[ℂ] States hn .full where
  toFun v := ⟨U v.val,a.smooth_map v⟩
  map_add' _ _ := Subtype.ext (map_add U _ _)
  map_smul' _ _ := Subtype.ext (map_smul U _ _)
  norm_map' _ := U.norm_map _

theorem act_val (v : States hn .full) : (a.act hn v).val = U v.val := rfl

theorem invariant (v : States hn .full) : casimir (a.act hn v) = casimir v := by
  have h := probe_limit (a.act hn v)
  simp only [act_val,a.test_eq] at h
  exact tendsto_nhds_unique h (probe_limit v)

end PreservesWords
end KSVacuum.Physical.Poly
