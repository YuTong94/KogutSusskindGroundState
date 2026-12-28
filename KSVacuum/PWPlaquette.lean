import KSVacuum.PWMagnetic

/-!
# Radical formula for every supported block of the actual magnetic operator
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor Test Quadrature.Hopf Axis
variable {N n : ℕ} {hn : 0 < N}

def localFactor (l : Four (Edge N)) (p : Channel) (e : Edge N) (i j : Idx n) :=
  evaluateEntry 4 i j (fun _ : Unit => channelTerm l p e)

theorem localFactor_eq (l : Four (Edge N)) (p : Channel) (e : Edge N) (i j : Idx n) :
    localFactor l p e i j = ∫ q, (channelTerm l p e).val q *
      (phi j q * conj (phi i q)) ∂probability := by
  rw [localFactor,entry_eq i j (fun _ => channel_small l p e)]
  apply integral_congr_ae
  filter_upwards with q
  rw [Terms.one_eval]
  ring

theorem channel_entry (i j : Multi N n) (l : Four (Edge N)) (p : Channel) :
    channelEntry i j l p = ∏ e, localFactor l p e (i e) (j e) := by
  unfold channelEntry channel pairKernel
  simp_rw [← prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (E := fun _ : Edge N => GroupQ)
    (fun e q => (channelTerm l p e).val q * (phi (j e) q * conj (phi (i e) q)))]
  exact prod_congr rfl fun e _ => (localFactor_eq _ _ _ _ _).symm

def channelBlock (hn : 0 < N) (v : Sites N) (p : Channel)
    (i j : Inside (sides hn v) n) :=
  ∏ e : {e // e ∈ sides hn v}, localFactor (wordLinks hn v) p e.val (i e) (j e)

theorem channel_block (hn : 0 < N) (v : Sites N) (p : Channel)
    (i j : Inside (sides hn v) n) (r : Outside (sides hn v) n) :
    channelEntry (join _ i r) (join _ j r) (wordLinks hn v) p = channelBlock hn v p i j := by
  rw [channel_entry,← Fintype.prod_subtype_mul_prod_subtype (· ∈ sides hn v)]
  have h (e : {e // e ∉ sides hn v}) :
      localFactor (wordLinks hn v) p e.val (join _ i r e) (join _ j r e) = 1 := by
    rw [join_out,join_out,localFactor_eq,channel_out v p e.property]
    simp only [one_val,one_mul,phi_ortho,ite_true]
  simp only [h,prod_const_one,mul_one,join_mem,channelBlock]
  exact prod_congr (by ext; simp) fun _ _ => rfl

def magneticBlock (hn : 0 < N) (v : Sites N) (i j : Inside (sides hn v) n) :=
  4*(N:ℂ)^2 * ((if i = j then 1 else 0) - ∑ p, (sign p:ℂ) * channelBlock hn v p i j)

theorem magnetic_block (hn : 0 < N) (v : Sites N) (i j : Inside (sides hn v) n) :
    block (sides hn v) (magneticEntry hn v) i j = magneticBlock hn v i j := by
  rw [block,magnetic_sum_entry,magneticBlock]
  simp only [channel_block]
  have e : ∀ r : Outside (sides hn v) n, join _ i r = join _ j r ↔ i = j := by
    intro r
    simp [join]
  simp only [e]

theorem channels_count : Fintype.card Channel = 256 := by
  simp [Channel,Four]

end KSVacuum.Physical.PW
