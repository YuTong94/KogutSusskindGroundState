import KSVacuum.CoverKernelCompactLocal
import KSVacuum.SpatialTail
import KSVacuum.NeumannTwoBands
import KSVacuum.RootedJetGridGeometric

/-!
# Monotonicity of the logarithmic band costs
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

variable {k : ℕ} {w : Window k} {α A B β ρ z a C d a' C' d' : ℝ}
  {W : Finset (Σ k : ℕ, Window k)}

theorem LocalBand.mono (h : LocalBand w α A B β ρ a C d z)
    (v : 0 < z) (e : z ≤ 1) (p : 0 ≤ C) (A₀ : a ≤ a') (C₀ : C ≤ C') (d₀ : d' ≤ d) :
    LocalBand w α A B β ρ a' C' d' z := by
  intro X Y _ _ c U V P q o H t r G F S W₁ W₂ g f target source i j m room pad
    x hx y hy u hu hx' hy'
  have b := log_nonneg ((one_le_div v).mpr e)
  have z₀ := h (U := U) (V := V) P q o t r g f target source room
    ((mul_le_mul_of_nonneg_right A₀ b).trans pad) x hx y hy u hu hx' hy'
  apply Neumann.weaken z₀
  have l : Scales.tail d z ≤ Scales.tail d' z :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg d₀)
      (Real.rpow_nonneg v.le _))
  exact mul_le_mul (mul_le_mul_of_nonneg_right C₀ V.sites_pos.le)
    (add_le_add le_rfl l) (add_nonneg (by positivity) (exp_pos _).le)
    (mul_nonneg (p.trans C₀) V.sites_pos.le)

def AllBands (W : Finset (Σ k : ℕ, Window k)) (α A B β ρ a C d z : ℝ) : Prop :=
  ∀ w ∈ W, LocalBand w.2 α A B β ρ a C d z

theorem finite_bands (h : ∀ w ∈ W, WindowBands w.2 α A B β) :
    Weak.small fun ρ => ρ ≤ 1 → ∃ a C d, 0 ≤ a ∧ 0 ≤ C ∧ 0 < d ∧
      Weak.small (AllBands W α A B β ρ a C d) := by
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨1/2,by norm_num,by norm_num,fun _ _ _ _ =>
      ⟨0,0,1,le_rfl,le_rfl,zero_lt_one,1/2,by norm_num,by norm_num,?_⟩⟩
    simp only [AllBands,notMem_empty,false_implies,implies_true]
  | @insert w W _ ih =>
    have e := ih (fun j u => h j (mem_insert_of_mem u))
    apply ((h w (mem_insert_self ..)).and e).mono
    intro ρ _ _ r hρ
    obtain ⟨a,C,d,ha,hC,hd,v⟩ := r.1 hρ
    obtain ⟨a',C',d',ha',hC',hd',v'⟩ := r.2 hρ
    refine ⟨max a a',max C C',min d d',ha.trans (le_max_left ..),hC.trans (le_max_left ..),
      lt_min hd hd',(v.and v').mono ?_⟩
    intro z p u k j m
    rcases mem_insert.mp m with rfl | f
    · exact LocalBand.mono (w := j.2) k.1 p u.le hC (le_max_left ..) (le_max_left ..) (min_le_left ..)
    exact LocalBand.mono (w := j.2) (k.2 j f) p u.le hC' (le_max_right ..) (le_max_right ..) (min_le_right ..)

end KSVacuum.Haar.Forest.Rect.Mesh
