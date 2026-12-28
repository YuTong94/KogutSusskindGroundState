import KSVacuum.EndpointTerms

/-!
# A polynomial-weight unitary expansion of the actual cutoff

Each local block is given by one-link diagonal energies or a finite
sum of products of integer moment tables and radicals. The product
basis is regrouped by the active links in each term.
-/

noncomputable section
open Finset
open scoped InnerProductSpace Classical
namespace KSVacuum.Physical.Tensor
open Haar Poly
attribute [local instance] Physical.complete

variable {N m n : ℕ} (hn : 0 < N) (hm : 1 < m) (x : ℝ)

abbrev Active (hn : 0 < N) (n : ℕ) (a : Term N) := Inside (zone hn a) n
abbrev Passive (hn : 0 < N) (n : ℕ) (a : Term N) := Outside (zone hn a) n

def order (hn : 0 < N) (n : ℕ) (a : Term N) :
    OrthonormalBasis (Active hn n a × Passive hn n a) ℂ (band hn .full n) :=
  regroup hn (zone hn a) n

def small (hn : 0 < N) (x : ℝ) (n : ℕ) (a : Term N) : Active hn n a → Active hn n a → ℂ :=
  match a with
  | .inl e => fun i j => ((x:ℂ)/2) * PW.electricBlock e i j
  | .inr v => fun i j => (x:ℂ)⁻¹ * PW.magneticBlock hn v i j

theorem small_eq (n : ℕ) (a : Term N) :
    small hn x n a = block (zone hn a) (entry hn x a) := by
  cases a with
  | inl e =>
    funext i j
    exact congrArg (((x:ℂ)/2) * ·) (PW.electric_block e i j).symm
  | inr v =>
    funext i j
    exact congrArg ((x:ℂ)⁻¹ * ·) (PW.magnetic_block hn v i j).symm

theorem small_bound {x : ℝ} (hx : 0 < x) (n : ℕ) (a : Term N) (i j : Active hn n a) :
    ‖small hn x n a i j‖ ≤ cap N n x := by
  rw [small_eq]
  exact term_bound hn hx _ _ _

theorem active_size (n : ℕ) (a : Term N) : Fintype.card (Active hn n a) ≤ (n+1)^12 := by
  change Fintype.card (Inside (zone hn a) n) ≤ _
  unfold Inside
  rw [Fintype.card_fun,Fintype.card_coe]
  apply (Nat.pow_le_pow_left (size_cubic n) _).trans
  rw [← pow_mul]
  have h := zone_card hn a
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem expansion (n : ℕ) :
    LCU.localSum (order hn n) (small hn x n) = endpoint hn hm x n := by
  apply LCU.basis_ext (fullBasis hn n)
  intro j
  apply (fullBasis hn n).repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,fullBasis_apply,
    fullBasis_apply,endpoint_terms,LCU.localSum,sum_apply,inner_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [small_eq]
  exact local_entry _ hn (term_local hn x n a) i j

abbrev Labels (hn : 0 < N) (n : ℕ) := LCU.Choices (Active hn n)

def expansionLCU (n : ℕ) : LCU.Decomposition (Labels hn n) (endpoint hn hm x n) where
  w := (LCU.decomposition (order hn n) (small hn x n)).w
  u := (LCU.decomposition (order hn n) (small hn x n)).u
  nonneg := (LCU.decomposition (order hn n) (small hn x n)).nonneg
  unit := (LCU.decomposition (order hn n) (small hn x n)).unit
  eq := (LCU.decomposition (order hn n) (small hn x n)).eq.trans (expansion hn hm x n)

theorem label_count (n : ℕ) : Fintype.card (Labels hn n) ≤ 6*N^2*(n+1)^24 := by
  apply (LCU.choices_bound (active_size hn n)).trans_eq
  rw [term_count,← pow_mul]
  ring

def massBound (N n : ℕ) (x : ℝ) := 3*(N:ℝ)^2*((n:ℝ)+1)^24*cap N n x

theorem mass_bound {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (expansionLCU hn hm x n).mass ≤ massBound N n x := by
  apply (LCU.total_bound (order hn n) (small hn x n) (cap_nonneg _ _ hx)
    (small_bound hn hx n) (active_size hn n)).trans_eq
  rw [term_count,massBound]
  push_cast
  ring

theorem pulse_count {x : ℝ} (hx : 0 < x) (n : ℕ) (t : ℝ) :
    (expansionLCU hn hm x n).count t ≤ ⌈|t| * massBound N n x/Real.log 2⌉₊ + 1 := by
  have hp := Real.log_pos (show 1 < (2:ℝ) by norm_num)
  unfold LCU.Decomposition.count
  gcongr
  exact mass_bound _ _ hx _

set_option synthInstance.maxSize 512 in
theorem simulate_endpoint (n p : ℕ) (t : ℝ) (v : band hn .full n) :
    let d := expansionLCU hn hm x n
    ‖(d.step t p ^ d.count t) (d.input t p v) -
      d.input t p (Simulation.pulse t (endpoint hn hm x n) v)‖ ≤ (1/2:ℝ)^p * ‖v‖ :=
  (expansionLCU hn hm x n).ideal t p (endpoint_symmetric hn hm x n) v

end KSVacuum.Physical.Tensor
