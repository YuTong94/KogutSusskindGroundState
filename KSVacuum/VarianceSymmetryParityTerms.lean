import KSVacuum.VarianceSymmetryParityBounds

/-!
# Parity averaging commutes with testing the rooted tensors on periodic links
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d n m l : ℕ} {F : Coefficient d} {G : Entries} {α C : ℝ}

variable (V : Edge n m l → GroupQ)

def layerStep (k : ℕ) : Vert n m l := (0,0,k)

def nextLayer (k : ℕ) (V : Edge n m l → GroupQ) : Edge n m l → GroupQ :=
  V ∘ fun e => (e.1 + layerStep k,e.2)

theorem project_reverse :
    project n m l reverseLayer = -(layerStep 1 : Vert n m l) := by
  simp [TreeChart.project,reverseLayer,layerStep]

theorem slide_evaluate (F : Coefficient d) (v : Energy.Lattice) :
    evaluate (slideEntry reverseLayer F) v V =
      evaluate F (v+reverseLayer) (nextLayer 1 V) := by
  have a : nextLayer 1 V ∘ mapLinks (fun x => x + -layerStep 1) = V := by
    funext e
    simp [nextLayer,mapLinks]
  have e : project n m l v + -layerStep 1 = project n m l (v+reverseLayer) := by
    rw [project_plus,project_reverse]
  unfold evaluate
  conv_rhs => rw [← (offsetSlots reverseLayer d).tsum_eq
    (contribution F (v+reverseLayer) (nextLayer 1 V))]
  apply tsum_congr
  intro I
  have h := (moves_add (-layerStep 1)).monomial_transport (nextLayer 1 V) reverseLayer e I
  rw [a] at h
  exact congrArg (F (v+reverseLayer) (offsetSlots reverseLayer d I) * ·) h

theorem parity_evaluate (h : Controlled F α C) (p : 0 < α) (v : Energy.Lattice) :
    evaluate (parityEntry F) v V = (evaluate F v V +
      evaluate (slideEntry reverseLayer F) v V) / 2 := by
  unfold evaluate
  rw [← (h.absolute v p V).of_norm.tsum_add
    ((slide_controlled h reverseLayer).absolute v p V).of_norm,div_eq_mul_inv,← tsum_mul_right]
  apply tsum_congr
  intro I
  simp only [contribution,parityEntry]
  ring

variable [NeZero n] [NeZero m] [NeZero l]

theorem slide_root (a : RepeatingEntry n m l F) (x : Vert n m l) :
    evaluate (slideEntry reverseLayer F) (root x) V =
      evaluate F (root (x + -layerStep 1)) (nextLayer 1 V) := by
  rw [slide_evaluate]
  have b : project n m l (root x + reverseLayer) = project n m l (root (x + -layerStep 1)) := by
    rw [root_projects,project_plus,root_projects,project_reverse]
  have e := (moves_add (0 : Vert n m l)).tensor (nextLayer 1 V) b (by rw [b,add_zero]) a
  have t : nextLayer 1 V ∘ mapLinks (fun x => x + 0) = nextLayer 1 V := by
    funext i
    simp [mapLinks]
  rw [t] at e
  exact e

theorem parity_term (h : Controlled F α C) (p : 0 < α) (a : RepeatingEntry n m l F) :
    Series.term (parityEntry F) V = (Series.term F V + Series.term F (nextLayer 1 V))/2 := by
  have b : Series.term (slideEntry reverseLayer F) V = Series.term F (nextLayer 1 V) := by
    simp only [Series.term,slide_root V a]
    exact Equiv.sum_comp (Equiv.addRight (-layerStep 1 : Vert n m l))
      (fun x => evaluate F (root x) (nextLayer 1 V))
  rw [← b]
  unfold Series.term
  rw [← sum_add_distrib,sum_div]
  exact sum_congr rfl fun _ _ => parity_evaluate V h p _

end KSVacuum.Haar.Forest.Rect.Mesh
