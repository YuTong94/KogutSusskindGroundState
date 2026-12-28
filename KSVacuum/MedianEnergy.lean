import KSVacuum.MajorityTail
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Locating the energy by a median

The median is an actual sorted order statistic. Failed preparations can
be assigned any recorded value.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Measurement

variable {α : Type*} {n p : ℕ} {d a ε : ℝ} {P Q : α → Prop}

theorem majority_mono {w : Fin n → α} (h : majority P w) (k : ∀ i, P (w i) → Q (w i)) :
    majority Q w := by
  apply lt_of_lt_of_le h
  exact Nat.mul_le_mul_left _ (card_le_card (fun i hi => mem_filter.mpr
    ⟨mem_univ _,k i (mem_filter.mp hi).2⟩))

theorem majority_count (w : Fin n → α) (P : α → Prop) (q : Fin n → Prop) [DecidablePred q]
    (h : ∀ i, P (w i) ↔ q i) : majority P w ↔ n < 2 * #{i | q i} := by
  have e : (univ.filter fun i => P (w i)) = univ.filter q := by
    ext i
    simp only [mem_filter,h]
  rw [majority,e]

theorem majority_not {w : Fin n → α} (h : majority (fun a => ¬P a) w) : ¬majority P w := by
  have e := card_filter_add_card_filter_not (s := univ) (fun i => P (w i))
  rw [card_univ,Fintype.card_fin] at e
  rw [majority_count w _ (fun i => ¬ P (w i)) (fun _ => Iff.rfl)] at h
  unfold majority
  omega

theorem majority_perm {w : Fin n → α} (h : majority P w) (σ : Equiv.Perm (Fin n)) :
    majority P (w ∘ σ) := by
  unfold majority at *
  rw [card_filter] at h ⊢
  rw [← Equiv.sum_comp σ (fun i => if P (w i) then (1:ℕ) else 0)] at h
  exact h

def pivot (p : ℕ) : Fin (rounds p) := ⟨rounds p / 2,by unfold rounds; omega⟩
def median (p : ℕ) (w : Fin (rounds p) → ℝ) := (w ∘ Tuple.sort w) (pivot p)

def middle (hn : 0 < n) (w : Fin n → ℝ) := (w ∘ Tuple.sort w) ⟨n/2,by omega⟩

theorem middle_range (hn : 0 < n) {w : Fin n → ℝ} (h : majority (fun t => |t-a| ≤ d) w) :
    |middle hn w-a| ≤ d := by
  have k := majority_perm h (Tuple.sort w)
  have f := Tuple.monotone_sort w
  have up : majority (fun t => t ≤ a+d) (w ∘ Tuple.sort w) :=
    majority_mono k fun i hi => by linarith [(abs_le.mp hi).2]
  have lo : majority (fun t => ¬t < a-d) (w ∘ Tuple.sort w) :=
    majority_mono k fun i hi => by linarith [(abs_le.mp hi).1]
  have u : middle hn w ≤ a+d := by
    apply (Tuple.lt_card_le_iff_apply_le_of_monotone f).mp
    rw [majority_count _ _ (fun i => (w ∘ Tuple.sort w) i ≤ a+d) (fun _ => Iff.rfl)] at up
    dsimp only
    omega
  have l : a-d ≤ middle hn w := by
    by_contra! b
    have r := (Tuple.lt_card_lt_iff_apply_lt_of_monotone f).mpr (show
      (w ∘ Tuple.sort w) (⟨n/2,by omega⟩ : Fin n) < a-d from b)
    apply majority_not (P := fun t => t < a-d) lo
    rw [majority_count (w ∘ Tuple.sort w) (fun t => t < a-d) (fun i => (w ∘ Tuple.sort w) i < a-d) (fun _ => Iff.rfl)]
    dsimp only at r
    omega
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem median_range {w : Fin (rounds p) → ℝ} (h : majority (fun t => |t-a| ≤ d) w) :
    |median p w-a| ≤ d :=
  middle_range (by unfold rounds; omega) h

theorem median_estimate [Fintype α] (q : Law α) (value : α → ℝ)
    (h : 29/50 ≤ q.prob (fun i => |value i-a| ≤ d)) (he : (1/2:ℝ)^p ≤ ε) :
    1-ε/100 ≤ (q.iid (rounds p)).prob (fun w => |median p (value ∘ w)-a| ≤ d) :=
  (majority_bits q h he).trans ((q.iid _).prob_mono fun _ hw => median_range hw)

theorem threshold {t b g : ℝ} (ht : |t-a| ≤ d) (hd : 4*d < g) (hb : a+g ≤ b) :
    a+d ≤ t+2*d ∧ t+2*d < b-d := by
  obtain ⟨l,u⟩ := abs_le.mp ht
  constructor <;> linarith

end KSVacuum.Measurement
