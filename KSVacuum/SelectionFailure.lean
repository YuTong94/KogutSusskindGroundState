import KSVacuum.SelectionWinner

/-!
# Ground weight after keeping exactly one register and discarding all records
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

variable {α β κ ι : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (w : κ → Mixed α E) (b : OrthonormalBasis ι ℂ E)
  (r : Readout ι β) (score : β → ℝ) {energy : ι → ℝ} {o : ι} {g d δ : ℝ}

theorem no_ground (o : ι) :
    (Law.joint fun i => (w i).experiment b r).prob (fun z => ∀ i, (z i).2 ≠ o) =
      ∏ i, (1-(w i).overlap (b o)) := by
  rw [joint_all (fun i => (w i).experiment b r) (fun _ z => z.2 ≠ o)]
  refine prod_congr rfl fun i _ => ?_
  exact ((Mixed.experiment (w i) b r).complement (fun z => z.2 = o)).trans
    (by rw [Mixed.spectral_ground])

theorem any_bad (bad : ∀ i, (r.law i).prob (fun y => ¬ |score y-energy i| ≤ d) ≤ δ) :
    (Law.joint fun i => (w i).experiment b r).prob
      (fun z => ∃ j, ¬ |score (z j).1.2-energy (z j).2| ≤ d) ≤
      Fintype.card κ * δ := by
  let P (x : (α × β) × ι) := ¬ |score x.1.2-energy x.2| ≤ d
  let q := fun i => (w i).experiment b r
  apply ((Law.joint q).union_many (fun i z => P (z i))).trans
  refine (sum_le_sum (g := fun _ => δ) ?_).trans_eq (by simp)
  intro i _
  have e : (Law.joint q).prob (fun z => P (z i)) = (q i).prob P :=
    Law.marginal q i (fun x => @ite ℝ (P x) (Classical.propDecidable _) 1 0)
  exact e.trans_le ((w i).bad_event b r (fun y j => ¬ |score y-energy j| ≤ d) bad)

variable [Nonempty κ]

theorem failure_bound (bad : ∀ i, (r.law i).prob (fun y => ¬ |score y-energy i| ≤ d) ≤ δ)
    (sep : ∀ i, i ≠ o → energy o + g ≤ energy i) (hg : 2*d < g) :
    1-(output w b r score).overlap (b o) ≤
      (∏ i, (1-(w i).overlap (b o))) + Fintype.card κ * δ := by
  let q := Law.joint fun i => (w i).experiment b r
  rw [output_ground,← q.complement,← no_ground w b r o]
  let P (z : κ → (α × β) × ι) := ∀ i, (z i).2 ≠ o
  let Q (z : κ → (α × β) × ι) := ∃ j, ¬ |score (z j).1.2-energy (z j).2| ≤ d
  apply le_trans _ (add_le_add le_rfl (any_bad w b r score bad))
  apply le_trans _ (q.union P Q)
  apply q.prob_mono
  intro z h
  by_contra! e
  unfold P Q at e
  push Not at e
  exact h (winner score sep hg z e.1 e.2)

end KSVacuum.Measurement.Selection
