import KSVacuum.HessianSpectrum

/-!
# Averages of resolvents commute with the finite spectral calculus
-/

noncomputable section
open Finset Real intervalIntegral
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open _root_.Unitary
variable {s : H.IsHermitian} {f g : ℝ → ℝ}

structure Path (f g : ℝ → ℝ) : Prop where
  left : Continuous f
  right : Continuous g
  positive : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ f t ∧ 0 ≤ g t ∧ 1 ≤ f t + g t

def average (f g : ℝ → ℝ) (x : ℝ) := ∫ t : ℝ in 0..1, (f t * x + g t)⁻¹

theorem Path.continuous (h : Path f g) (ha : 0 < a) :
    ContinuousOn (fun t => (f t * a + g t)⁻¹) (Set.uIcc 0 1) := by
  apply ((h.left.mul continuous_const).add h.right).continuousOn.inv₀
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  obtain ⟨u,v,w⟩ := h.positive t ht
  exact ((margin_pos ha).trans_le (denominator ha u v w)).ne'

theorem Path.entries (h : Path f g) (p : H.PosDef) (i j : I) :
    p.isHermitian.cfc (average f g) i j =
      ∫ t : ℝ in 0..1, (pencil H (f t) (g t))⁻¹ i j := by
  let s := p.isHermitian
  let U := s.eigenvectorUnitary.val
  let F (k : I) (t : ℝ) :=
    U i k * (f t*s.eigenvalues k + g t)⁻¹ * (star U) k j
  have e (k : I) (_ : k ∈ univ) : IntervalIntegrable (F k) MeasureTheory.volume 0 1 :=
    ((continuousOn_const.mul (h.continuous (p.eigenvalues_pos k))).mul
      continuousOn_const).intervalIntegrable
  rw [entry_eval]
  calc
    _ = ∑ k, ∫ t in (0:ℝ)..1, F k t := by
      simp only [F,integral_mul_const,integral_const_mul,average,U]
    _ = ∫ t in (0:ℝ)..1, ∑ k, F k t := (integral_finsetSum e).symm
    _ = _ := by
      apply integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      obtain ⟨u,v,w⟩ := h.positive t ht
      change (∑ k, F k t) = (pencil H (f t) (g t))⁻¹ i j
      rw [inverse_eval p u v w,entry_eval]

theorem Path.bound (h : Path f g) (p : H.PosDef) (l : Localized G α c M H)
    (v : G.Growth V k) (hv : 0 ≤ V) :
    G.Bound (decay α c M/2) (2/margin c * price V (decay α c M) k)
      (p.isHermitian.cfc (average f g)) := by
  have hm := margin_pos l.gap
  apply v.bound hv l.range.1 (by positivity)
  intro i j
  rw [h.entries p,← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le_const
    (C:=2/margin c * exp (-decay α c M * G.d i j)) ?_)
  · simp
  intro t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  obtain ⟨u,y,w⟩ := h.positive t ⟨ht.1.le,ht.2⟩
  rw [Real.norm_eq_abs]
  exact l.uniform_entry u y w i j

end KSVacuum.Hessian
