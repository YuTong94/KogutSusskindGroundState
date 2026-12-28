import KSVacuum.FiniteShell

/-!
# An unconditional electric floor in product Haar L²

Finite shells exhaust the complement. Only norm convergence of the
projections is needed, since each projection decreases the form.
-/

noncomputable section
open Module Filter Topology
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test
attribute [local instance] complete

variable {N n m : ℕ} {hn : 0 < N}

theorem projected (n : ℕ) (v : States hn .full) :
    (space N n).starProjection v.val = (kept (encode hn n) v).val :=
  Submodule.eq_starProjection_of_mem_orthogonal (retained n v) (discarded n v)

theorem converges (v : Hilbert N) :
    Tendsto (fun n => (space N n).starProjection v) atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨f,hf⟩ := Metric.denseRange_iff.mp (dense_waves N) v ε hε
  obtain ⟨m,hm⟩ := f.property
  refine ⟨m,fun n hn => ?_⟩
  rw [dist_comm,dist_eq_norm,Submodule.starProjection_minimal]
  rw [dist_eq_norm] at hf
  exact lt_of_le_of_lt (ciInf_le (by exact ⟨0,Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩)
    (⟨_,mono hn (of_cut hm)⟩ : space N n)) hf

theorem kept_converges (v : States hn .full) :
    Tendsto (fun n => ‖kept (encode hn n) v‖) atTop (𝓝 ‖v‖) := by
  have h := (converges v.val).norm
  simp only [projected] at h
  exact h

theorem projected_orthogonal {v : States hn .full} (hm : m ≤ n)
    (ho : v.val ∈ (space N m)ᗮ) : (kept (encode hn n) v).val ∈ (space N m)ᗮ := by
  have h := (space N m)ᗮ.sub_mem ho (Submodule.orthogonal_le (mono hm) (discarded n v))
  change v.val - (v.val - _) ∈ _ at h
  rwa [sub_sub_cancel] at h

theorem floor {v : States hn .full} (ho : v.val ∈ (space N m)ᗮ) :
    weight (m+1) * ‖v‖^2 ≤ casimir v := by
  apply le_of_tendsto ((kept_converges v).pow 2 |>.const_mul (weight (m+1)))
  filter_upwards [eventually_ge_atTop m] with n hn
  refine (shell_bound hn (retained n v) (projected_orthogonal hn ho)).trans ?_
  exact le_add_of_nonneg_right (casimir_nonneg _) |>.trans_eq (split n v)

theorem estimate (m : ℕ) (v : States hn .full) :
    weight (m+1) * ‖dropped (encode hn m) v‖^2 ≤ casimir v :=
  (floor (discarded m v)).trans ((le_add_of_nonneg_left (casimir_nonneg _)).trans_eq (split m v))

theorem half_sq (m : ℕ) : ((m:ℝ)/2)^2 ≤ weight (m+1) := by
  unfold weight
  push_cast
  nlinarith [(Nat.cast_nonneg (α := ℝ) m)]

theorem spin_floor (hn : 0 < N) (m : ℕ) : SpinFloor (encode hn m) ((m:ℝ)/2) := by
  intro v
  refine le_trans ?_ (split m v).le
  exact add_le_add_right ((mul_le_mul_of_nonneg_right (half_sq m) (sq_nonneg _)).trans
    (floor (discarded m v))) _

end KSVacuum.Physical.Poly
