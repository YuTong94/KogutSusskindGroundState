import KSVacuum.TreeWaves
import KSVacuum.LinkConversion
import KSVacuum.SuccessRecord

/-!
# Combining digitization, conversion to spins and tree undo

A conversion error of 4/S⁹ per link suffices. For example the taper
width can be decreased from S^−116 to S^−120 while keeping considerable
slack at spin S^140. The taper hypotheses are explicit.
-/

noncomputable section
open Finset
namespace KSVacuum.Physical.Tensor
open Haar Poly Ramp Initialization

variable {N m S : ℕ} {X : ℝ} (hn : 0 < N) (hm : 1 < m) (hX : 0 < X)
  (hS : 2 ≤ S) (hN : N ≤ S)

abbrev OneConversion (S : ℕ) :=
  EuclideanSpace ℂ (Cell S) →ₗᵢ[ℂ] subspace (2*S^140)

def Converted (f : LocalMap (Cell S)) (F : OneConversion S) :=
  ∀ x, ‖f x - (F x).val‖ ≤ (4/(S:ℝ)^9)*‖x‖

def Ready (f : LocalMap (Cell S)) :=
  ∃ e : Edge 1, Taper (by decide : 0 < 1) e (2*S^140) (1/(S:ℝ)^9) (1/(S:ℝ)^9) f

include hS in
theorem conversion_exists {f : LocalMap (Cell S)} (h : Ready f) :
    ∃ F : OneConversion S, Converted f F := by
  obtain ⟨e,t⟩ := h
  have p : 0 < S := by omega
  have h2 : 2 ≤ (S:ℝ) := by exact_mod_cast hS
  have a : 2 < (S:ℝ)^9 := lt_of_lt_of_le (by norm_num : (2:ℝ) < 2^9)
    (pow_le_pow_left₀ (by norm_num) h2 _)
  obtain ⟨U,b⟩ := polar_conversion f (by positivity) (by positivity) (by positivity)
    (by rw [← add_div,div_lt_iff₀ (by positivity)]; linarith) t
  exact ⟨U,fun x => (b x).trans_eq (by ring)⟩

def idealCells (f : LocalMap (Cell S)) : Hilbert N :=
  unfix hn (assemble (fun _ => f) (clean (binned (X := X) hn hm hS)))

def initialRegister (F : OneConversion S) : band hn .full (twiceSpin S) :=
  treeOutput hn (enough_padding hS hN) F (clean (prepared hn hm hX hS hN))

theorem initial_norm (F : OneConversion S) : ‖initialRegister hn hm hX hS hN F‖ ≤ 1 := by
  rw [initialRegister,tree_norm]
  exact (clean_norm _).trans (prepared_norm _ _ _ _ _)

include hn hS hN in
theorem sum_scale : Fintype.card (Free N) * (4/(S:ℝ)^9) ≤ 8/(S:ℝ)^7 := by
  have hp : 0 < S := by omega
  rw [free_count hn]
  have a : N^2 + 1 ≤ 2*S^2 := by
    have : 1 ≤ S^2 := Nat.one_le_pow _ _ hp
    have : N^2 ≤ S^2 := by gcongr
    omega
  have t : ((N^2 + 1 : ℕ):ℝ) ≤ 2*(S:ℝ)^2 := by exact_mod_cast a
  exact (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ 4/(S:ℝ)^9)).trans_eq (by field_simp; norm_num)

theorem conversion_error (hc : digitConstant (floorConstant m X) ≤ (S:ℝ)^2)
    {f : LocalMap (Cell S)} {F : OneConversion S} (t : Converted f F) :
    ‖idealCells (X := X) hn hm hS f - (initialRegister hn hm hX hS hN F).val‖ ≤
      9/(S:ℝ)^7 := by
  let a := clean (binned (X := X) hn hm hS)
  let b := clean (prepared hn hm hX hS hN)
  let q := fun _ : Free N => f
  let r := fun _ : Free N => convert F
  change ‖unfix hn (assemble q a) - unfix hn (assemble r b)‖ ≤ _
  rw [← map_sub,LinearIsometry.norm_map]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (assemble q b) _).trans
  rw [assemble_dist,norm_sub_rev a]
  have k := (clean_dist _ _).trans (scheduled_digits hn hm hX hS hN hc)
  have d := accumulated q r (by positivity : 0 ≤ 4/(S:ℝ)^9) (fun _ => t) b
  have r' := (mul_le_of_le_one_right (by positivity : 0 ≤ (Fintype.card (Free N):ℝ) *
    (4/(S:ℝ)^9)) ((clean_norm _).trans (prepared_norm hn hm hX hS hN))).trans
    (sum_scale hn hS hN)
  exact (add_le_add k (d.trans r')).trans_eq (by ring)

end KSVacuum.Physical.Tensor
