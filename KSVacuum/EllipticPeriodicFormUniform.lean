import KSVacuum.EllipticPeriodicFormPositive

/-!
# One rate and three costs for both rectangular circulation estimates and all local cells
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

theorem finite_cells {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ A C J : ℝ, 0 < γ ∧ 0 ≤ A ∧ 0 ≤ C ∧ 0 < J ∧
    ∀ {N M : ℕ} [NeZero N] [NeZero M] {c : ℝ} (_ : c ∈ Set.Icc c₀ c₁),
    Bounds identityAxis identityAxis N M N M c γ A C J ∧
    ∀ {m l b n : ℕ} [NeZero m] [NeZero l] (s r : Pattern n) (hb : 0 < b)
      (_ : ∀ i : ℤ, s.p (i+b*m) = s.p i + N) (_ : ∀ i : ℤ, r.p (i+b*l) = r.p i + M),
      Bounds (s.axis hb) (r.axis hb) m l N M c γ A C J := by
  have p := h₀.trans_le h₁
  obtain ⟨α,w,v⟩ := common_rate (show 0 < 3/c₀+c₁ by positivity)
  refine ⟨_,_,_,_,half_pos (quarter_rate w).pos,cost29_nonneg w,
    normCost_nonneg w.positive α,mul_pos (by norm_num : (0:ℝ) < 8192) w.positive,?_⟩
  intro N M _ _ c q
  have hc := h₀.trans_le q.1
  have e := (compact_parameters h₀ q 0).aspect
  refine ⟨bounds (unit_family hc e w v) hc e w,?_⟩
  intro m l b n _ _ s r hb hs hr
  let : NeZero b := ⟨hb.ne'⟩
  exact bounds (pattern_family hc e w v s r hb hs hr) hc e w

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
