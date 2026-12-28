import KSVacuum.EndpointTerms

/-!
# A polynomial-weight unitary expansion of the actual cutoff

Each matrix element is specified by a fixed choice of spectator
labels. The basis used to define the expansion is the same product
basis in each term, up to splitting its link indices.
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
  block (zone hn a) (entry hn x a)

theorem small_bound {x : ℝ} (hx : 0 < x) (n : ℕ) (a : Term N) (i j : Active hn n a) :
    ‖small hn x n a i j‖ ≤ cap N n x := term_bound hn hx _ _ _

theorem active_size (n : ℕ) (a : Term N) : Fintype.card (Active hn n a) ≤ (n+1)^16 :=
  inside_size _ (zone_card hn a) _

theorem expansion (n : ℕ) :
    LCU.localSum (order hn n) (small hn x n) = endpoint hn hm x n := by
  apply LCU.basis_ext (fullBasis hn n)
  intro j
  apply (fullBasis hn n).repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,fullBasis_apply,
    fullBasis_apply,endpoint_terms,LCU.localSum,sum_apply,inner_sum]
  exact sum_congr rfl fun a _ => local_entry _ hn (term_local hn x n a) i j

abbrev Labels (hn : 0 < N) (n : ℕ) := LCU.Choices (Active hn n)

def expansionLCU (n : ℕ) : LCU.Decomposition (Labels hn n) (endpoint hn hm x n) where
  w := (LCU.decomposition (order hn n) (small hn x n)).w
  u := (LCU.decomposition (order hn n) (small hn x n)).u
  nonneg := (LCU.decomposition (order hn n) (small hn x n)).nonneg
  unit := (LCU.decomposition (order hn n) (small hn x n)).unit
  eq := (LCU.decomposition (order hn n) (small hn x n)).eq.trans (expansion hn hm x n)

theorem label_count (n : ℕ) : Fintype.card (Labels hn n) ≤ 14*N^2*(n+1)^32 := by
  apply (LCU.choices_bound (active_size hn n)).trans_eq
  rw [term_count,← pow_mul]
  ring

def massBound (N n : ℕ) (x : ℝ) := 7*(N:ℝ)^2*((n:ℝ)+1)^32*cap N n x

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
