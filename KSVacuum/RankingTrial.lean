import KSVacuum.ReadoutStates

/-!
# The median record of one candidate

The low-energy region is defined for analysis by the unknown bottom
plus the resolution. The actual score uses just the detector values.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Measurement.Spectrum

variable {E ι α : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι] [Fintype α] {T : E →ₗ[ℂ] E} {a g B d δ : ℝ} {p : ℕ}
  (s : Spectrum ι T a g B) (D : Detector α)

abbrev Log (α : Type) (p : ℕ) := Option (Fin (rounds p) → α)

def estimate (D : Detector α) (p : ℕ) (y : Fin (rounds p) → α) := median p (D.value ∘ y)

def ranking (p : ℕ) (x : E) (h : ‖x‖ ≤ 1) : Trial (Log α p) E :=
  ((D.parallel s.energy (rounds p)).branches s.basis h).trial
    (s.unit s.o) (estimate D p)

theorem estimate_good (h : ∀ j, D.Accurate (s.energy j) d) (he : (1/2:ℝ)^p ≤ δ) (j : ι) :
    1-δ/100 ≤ ((D.parallel s.energy (rounds p)).law j).prob
      (fun y => |estimate D p y - s.energy j| ≤ d) := by
  rw [Detector.parallel_law]
  exact median_estimate _ _ ((by norm_num : (29:ℝ)/50 ≤ 49/50).trans (h j)) he

theorem ground_low (h : ∀ j, D.Accurate (s.energy j) d) (he : (1/2:ℝ)^p ≤ δ) :
    1-δ/100 ≤ ((D.parallel s.energy (rounds p)).law s.o).prob
      (fun y => estimate D p y ≤ a+d) := by
  apply (s.estimate_good D h he s.o).trans
  apply Law.prob_mono
  intro y hy
  rw [s.bottom] at hy
  linarith [(abs_le.mp hy).2]

theorem excited_low (h : ∀ j, D.Accurate (s.energy j) d) (he : (1/2:ℝ)^p ≤ δ)
    (hg : 2*d < g) (j : ι) (hj : j ≠ s.o) :
    ((D.parallel s.energy (rounds p)).law j).prob (fun y => estimate D p y ≤ a+d) ≤ δ/100 := by
  have k := s.estimate_good D h he j
  let l := (D.parallel s.energy (rounds p)).law j
  apply le_trans (b := l.prob (fun y => ¬ |estimate D p y - s.energy j| ≤ d))
  · apply Law.prob_mono
    intro y hy e
    linarith [(abs_le.mp e).1,s.gap j hj,s.bottom]
  rw [Law.complement]
  unfold l
  linarith

theorem ranking_ground (h : ∀ j, D.Accurate (s.energy j) d) (he : (1/2:ℝ)^p ≤ δ)
    (x : E) (hx : ‖x‖ ≤ 1) :
    weight (s.basis s.o) x * (1-δ/100) ≤
      (s.ranking D p x hx).law.mean ((s.ranking D p x hx).ground (s.basis s.o) (a+d)) := by
  let r := D.parallel s.energy (rounds p)
  let q := r.branches s.basis hx
  apply (mul_le_mul_of_nonneg_left (s.ground_low D h he)
    (show 0 ≤ weight (s.basis s.o) x from sq_nonneg _)).trans_eq
  exact (r.marked_weight s.basis x (fun y => estimate D p y ≤ a+d) s.o).symm.trans
    (q.ground_eq (estimate D p) (s.unit s.o) (a+d)).symm

theorem ranking_loss (h : ∀ j, D.Accurate (s.energy j) d) (he : (1/2:ℝ)^p ≤ δ)
    (hg : 2*d < g) (x : E) (hx : ‖x‖ ≤ 1) :
    (s.ranking D p x hx).law.mean ((s.ranking D p x hx).loss (s.basis s.o) (a+d)) ≤ δ/100 := by
  let r := D.parallel s.energy (rounds p)
  let q := r.branches s.basis hx
  have hδ : 0 ≤ δ := le_trans (by positivity) he
  exact (q.loss_eq (estimate D p) (s.unit s.o) (a+d)).trans_le
    (r.loss_bound s.basis x (fun y => estimate D p y ≤ a+d) hx (by positivity)
      (s.excited_low D h he hg))

end KSVacuum.Measurement.Spectrum
