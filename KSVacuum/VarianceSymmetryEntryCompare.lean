import KSVacuum.VarianceSymmetryLiftedJets
import KSVacuum.VarianceSymmetryDistance
import KSVacuum.VarianceSymmetryAdmissible
import KSVacuum.VarianceSymmetryMeshes

/-!
# A scalar comparison at every root controls all marked coefficients at once
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

def replicationRate (μ ν : ℝ) := min μ ν / 2^10

theorem replicationRate_pos {μ ν : ℝ} (p : 0 < μ) (q : 0 < ν) :
    0 < replicationRate μ ν := div_pos (lt_min p q) (by norm_num)

theorem replicationRate_le {μ ν : ℝ} (p : 0 < μ) (q : 0 < ν) :
    replicationRate μ ν ≤ ν :=
  (div_le_self (lt_min p q).le (by norm_num : (1:ℝ) ≤ 2^10)).trans (min_le_right ..)

def replicationPrice (k : ℕ) (R δ E U : ℝ) (K : ℕ → ℕ → ℝ) :=
  finitePrice 4 fun j => finitePrice 10 fun d =>
    |(k:ℝ)/(k:ℝ)^j| * tailPrice (|U| + E) (jetRadius R δ) (K j) d

theorem replicationPrice_bound {k j d : ℕ} {R δ E U : ℝ} {K : ℕ → ℕ → ℝ}
    (hj : j ≤ 4) (hd : d ≤ 10) :
    |(k:ℝ)/(k:ℝ)^j| * tailPrice (|U| + E) (jetRadius R δ) (K j) d ≤
      replicationPrice k R δ E U K :=
  (finitePrice_bound hd (fun d =>
    |(k:ℝ)/(k:ℝ)^j| * tailPrice (|U| + E) (jetRadius R δ) (K j) d)).trans (finitePrice_bound hj _)

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A δ σ : ℝ}
    {D : Responses g f c} {G : Entries}
    (w : Window k) (V : Edge n m l → GroupQ)

variable {R μ ν E U : ℝ} {K : ℕ → ℕ → ℝ}
  {L L' S : ℕ}

/-- Root comparisons are required on the original parent variables only. -/
def ValuesClose (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries)
    (δ : ℝ) (S : ℕ) (ν U : ℝ) : Prop :=
  ∀ (v : Energy.Lattice) (j : ℕ), j ≤ 4 → ∀ V, Curvature V δ →
    |P.parentOrder w α A γ J B D G V j (project n m l v) -
     Q.parentOrder w α A γ J B D G (V ∘ h.parent.edge) j (project n' m' l' v)| ≤ U * exp (-ν*S)

variable (e : P.ParentBounds w α A γ J B D G R δ μ E K)
    (e' : Q.ParentBounds w α A γ J B D G R δ μ E K)
    (s : h.ValuesClose w α A γ J B D G δ S ν U) (p : 0 < ν)
    (fit : FitsWindow n m l S) (a : S ≤ L) (b : S ≤ L')
include e e' s p fit a b

theorem entries_close :
    EntryClose (P.rescaledJets w α A γ J B D G L) (Q.rescaledJets w α A γ J B D G L')
      S (replicationRate μ ν) (replicationPrice k R δ E U K) := by
  intro j d hd _ v q r
  obtain ⟨u,t⟩ := hd.orders
  have x := P.orderChart_influence w j v e u
  have y := Q.orderChart_influence w j v e' u
  have z := h.parent.lifted_entry v x y p (A := U)
    (fun X hX => s v j u _ (jet_curvature hX)) fit a b q r
  rw [rescaledJets,rescaledJets,← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left z (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul (replicationPrice_bound u t) (exp_le_exp.mpr ?_) (exp_pos _).le
    (finitePrice_nonneg ..)
  rw [neg_mul,neg_le_neg_iff,replicationRate,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (lt_min e.rate p).le (Nat.cast_nonneg _))
    (by positivity) (pow_le_pow_right₀ (by norm_num) t)

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
