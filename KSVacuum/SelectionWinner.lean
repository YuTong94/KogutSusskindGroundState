import KSVacuum.SelectionExperiment

/-!
# Discarding all records after the least reported score with fixed tie breaking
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
variable [Nonempty κ]

def key (s : κ → ℝ) (i : κ) : ℝ ×ₗ Fin (Fintype.card κ) := toLex (s i,Fintype.equivFin κ i)

def least (s : κ → ℝ) : κ := (univ.exists_min_image (key s) univ_nonempty).choose

theorem least_spec (s : κ → ℝ) (i : κ) :
    s (least s) < s i ∨ s (least s) = s i ∧
      Fintype.equivFin κ (least s) ≤ Fintype.equivFin κ i :=
  Prod.Lex.toLex_le_toLex.mp
    ((univ.exists_min_image (key s) univ_nonempty).choose_spec.2 i (mem_univ _))

theorem least_le (s : κ → ℝ) (i : κ) : s (least s) ≤ s i :=
  (least_spec s i).elim le_of_lt (fun h => h.1.le)

def pick (score : β → ℝ) (y : κ → α × β) := least (fun i => score (y i).2)

def output (w : κ → Mixed α E) (b : OrthonormalBasis ι ℂ E) (r : Readout ι β)
    (score : β → ℝ) : Mixed (κ → α × β) E where
  law := Law.joint (fun i => ((w i).measure b r).law)
  state y := ((w (pick score y)).measure b r).state (y (pick score y))
  unit y := ((w (pick score y)).measure b r).unit _

theorem output_ground (w : κ → Mixed α E) (b : OrthonormalBasis ι ℂ E) (r : Readout ι β)
    (score : β → ℝ) (o : ι) :
    (output w b r score).overlap (b o) =
      (Law.joint fun i => (w i).experiment b r).prob
        (fun z => (z (pick score (visible z))).2 = o) :=
  (chosen_probability (fun i => ((w i).measure b r).law)
    (fun i => ((w i).measure b r).energy b) (pick score) o).symm

omit [Fintype α] [Fintype β] [Fintype ι] in
theorem winner {energy : ι → ℝ} {o : ι} {g d : ℝ} (score : β → ℝ)
    (sep : ∀ i, i ≠ o → energy o + g ≤ energy i) (hg : 2*d < g)
    (z : κ → (α × β) × ι) (some : ∃ j, (z j).2 = o)
    (good : ∀ j, |score (z j).1.2-energy (z j).2| ≤ d) :
    (z (pick score (visible z))).2 = o := by
  obtain ⟨j,hj⟩ := some
  let i := pick score (visible z)
  have h : score (z i).1.2 ≤ score (z j).1.2 := least_le (fun k => score (z k).1.2) j
  have k := (abs_le.mp (good j)).2
  rw [hj] at k
  by_contra he
  linarith only [h,k,(abs_le.mp (good i)).1,sep _ he,hg]

end KSVacuum.Measurement.Selection
