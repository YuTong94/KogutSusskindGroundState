import KSVacuum.CircleRestriction
import KSVacuum.EndpointVacuum

/-!
# A high kinetic-energy vector in the physical spin space

Subtract the lower-degree projection from the nth power of the
plaquette. Restriction to the circle proves the result is nonzero.
The electric floor is therefore a lower bound on the operator norm
even when the cutoff is restricted to physical vectors.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N n : ℕ} (hn : 0 < N) (hN : 2 ≤ N)
include hN

theorem face_power_mem (n : ℕ) : face hn ^ n ∈ cut N n := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem _ _
  | succ n ih => rw [pow_succ]; exact cut_mul ih (face_mem hn hN)

theorem physical_power (n : ℕ) :
    wave N (face hn ^ n) ∈ band hn .physical n := by
  have h := of_cut (face_power_mem hn hN n)
  exact ⟨h,smooth_of_mem hn h,wave_fixed hn (by
    intro g U
    rw [pow_apply,pow_apply,point_fixed])⟩

theorem strict_band (n : ℕ) :
    wave N (face hn ^ (n+1)) ∉ space N n := by
  rintro ⟨f,hf,e⟩
  exact face_power_new hn hN n ((wave_injective N e) ▸ hf)

theorem top_spin (h : 1 ≤ n) :
    ∃ v : band hn .physical n, v ≠ 0 ∧
      weight n * ‖v‖^2 ≤ casimir (embed hn .physical n v) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let w : States hn .physical :=
    ⟨wave N (face hn ^ (k+1)),(physical_power hn hN (k+1)).2⟩
  let U := embed hn .physical k
  let z := dropped U w
  have hz : z.val ∈ space N (k+1) :=
    Submodule.sub_mem _ (physical_power hn hN (k+1)).1
      (mono (Nat.le_succ k) (in_cutoff k w))
  let v : band hn .physical (k+1) := ⟨z.val,hz,z.property⟩
  refine ⟨v,?_,sector_floor (outside k w)⟩
  intro e
  have ez : dropped U w = 0 := by
    have he : v.val = 0 := congrArg Subtype.val e
    exact Subtype.ext he
  have k' : kept U w = w := by simpa only [ez,add_zero] using recombine U w
  have l : (kept U w).val ∈ space N k := in_cutoff k w
  rw [k'] at l
  exact strict_band hn hN k l

end KSVacuum.Physical.Poly
