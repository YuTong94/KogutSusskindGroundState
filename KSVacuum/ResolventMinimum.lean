import KSVacuum.RealModes

/-!
# Variational construction of one implicit heat step

Only positive time and finite volume are used in this construction.
No extra regularity assumption on the input wave is required.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

namespace Problem
variable {s : ℝ} {v : Hilbert N}

open Set Metric Poly

def cost (s : ℝ) (f : Hilbert N) (w : p.State) := s * p.Q w + ‖w.val-f‖^2

def costs (s : ℝ) (f : Hilbert N) (r : ℝ) : Set (Hilbert N) :=
  {v | ∃ w : p.State, w.val = v ∧ p.cost s f w ≤ r}

theorem costs_iff (hs : 0 < s) (f : Hilbert N) (r : ℝ) :
    v ∈ p.costs s f r ↔
      v ∈ sublevel p.pos p.hm p.j p.x p.u ((r - ‖v-f‖^2)/s) := by
  constructor
  · rintro ⟨w,rfl,k⟩
    exact ⟨w,rfl,(le_div_iff₀' hs).mpr (le_sub_iff_add_le.mpr k)⟩
  rintro ⟨w,rfl,k⟩
  exact ⟨w,rfl,le_sub_iff_add_le.mp ((le_div_iff₀' hs).mp k)⟩

theorem costs_closed (hs : 0 < s) (f : Hilbert N) (r : ℝ) :
    IsClosed (p.costs s f r) := by
  have e : p.costs s f r = (allowed p.pos p.j : Set (Hilbert N)) ∩
      ⋂ n, {v | test p.pos p.hm p.x p.u n v ≤ (r - ‖v-f‖^2)/s} := by
    ext v
    simp only [p.costs_iff hs,sublevel_iff p.hx,mem_inter_iff,mem_iInter,mem_ofPred_eq,
      SetLike.mem_coe]
  rw [e]
  exact (allowed_closed p.pos p.j).inter (isClosed_iInter fun n =>
    isClosed_le (test_continuous p.pos p.hm p.x p.u n) (by fun_prop))

theorem costs_compact (hs : 0 < s) (f : Hilbert N) (r : ℝ) :
    IsCompact (p.costs s f r) := by
  apply (compact_energy p.pos p.hm p.j p.hx p.hu (r/s) (Real.sqrt r + ‖f‖)).of_isClosed_subset
    (p.costs_closed hs f r)
  rintro v ⟨w,rfl,k⟩
  unfold cost at k
  have q : ‖w.val-f‖^2 ≤ r := (le_add_of_nonneg_left
    (mul_nonneg hs.le (nonnegative p.pos p.hm p.hx p.hu w))).trans k
  refine ⟨⟨w,rfl,(le_div_iff₀' hs).mpr ((le_add_of_nonneg_right (sq_nonneg _)).trans k)⟩,?_⟩
  rw [mem_closedBall,dist_zero_right]
  exact (norm_le_norm_sub_add w.val f).trans (add_le_add_left
    (le_of_sq_le_sq (q.trans_eq (Real.sq_sqrt ((sq_nonneg _).trans q)).symm)
      (Real.sqrt_nonneg _)) _)

def Resolves (s : ℝ) (f : Hilbert N) (w : p.State) :=
  ∀ z, p.cost s f w ≤ p.cost s f z

theorem resolves (hs : 0 < s) (f : Hilbert N) : ∃ w, p.Resolves s f w := by
  let T (w : p.State) := p.costs s f (p.cost s f w)
  have mono (v w : p.State) (e : p.cost s f v ≤ p.cost s f w) : T v ⊆ T w := by
    rintro _ ⟨z,rfl,h⟩
    exact ⟨z,rfl,h.trans e⟩
  have d : Directed (· ⊇ ·) T := by
    intro v w
    rcases le_total (p.cost s f v) (p.cost s f w) with h|h
    · exact ⟨v,Subset.rfl,mono v w h⟩
    · exact ⟨w,mono w v h,Subset.rfl⟩
  have c (v : p.State) : IsCompact (T v) := p.costs_compact hs _ _
  have b (v : p.State) : (T v).Nonempty := ⟨_,v,rfl,le_rfl⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T d b c (fun v => (c v).isClosed)
  obtain ⟨w,rfl,_⟩ := mem_iInter.mp hz 0
  refine ⟨w,fun v => ?_⟩
  obtain ⟨y,e,k⟩ := mem_iInter.mp hz v
  exact (show y = w from Subtype.ext e) ▸ k

end Problem
end KSVacuum.Physical
