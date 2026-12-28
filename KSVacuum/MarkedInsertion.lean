import KSVacuum.InsertionFields

/-!
# The marked spectral product of the Kogut–Susskind heat operator
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Insertion

variable (a : ℕ → ℝ) (B W : Entries)

theorem word_scale (l i j : ℕ) (c : ℝ) :
    word a B (fun x y => c * W x y) l i j = c * word a B W l i j := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    simp only [word,ih,← tsum_mul_left]
    exact tsum_congr fun k => by ring

theorem marked_scale (l : ℕ) (c : ℝ) :
    marked a B (fun x y => c * W x y) l = c * marked a B W l := by
  simp only [marked,word_scale,← tsum_mul_left]
  exact tsum_congr fun k => by ring

end KSVacuum.Insertion

namespace KSVacuum.Physical
open Haar Insertion Scalar
namespace Problem

variable {N m : ℕ} (p : Problem N m) {δ α : ℝ} {l : ℕ}

def weight (δ α : ℝ) := factor p.pos p.hm p.x δ α

def inserted (δ α : ℝ) (l : ℕ) :=
  sample p.level (p.entries (p.weight δ α)) δ l

def markedAt (δ α : ℝ) (l : ℕ) (f : Scalar N) :=
  marked (decay p.level δ) (p.entries (p.weight δ α)) (p.entries (p.weight δ α * f)) l.pred

def meanAt (δ α : ℝ) (l : ℕ) (f : Scalar N) := p.markedAt δ α l f / p.inserted δ α l

theorem entries_scale (c : ℝ) (f : Scalar N) :
    p.entries (c • f) = fun i j => c * p.entries f i j := by
  funext i j
  have e : c • action f (p.vector j).val = (c:ℂ) • action f (p.vector j).val :=
    (Complex.coe_smul _ _).symm
  rw [entries,entries,action_scale,e,inner_smul_right,Complex.re_ofReal_mul]

theorem marked_bracket (δ α : ℝ) (l : ℕ) :
    marked (decay p.level δ) (p.entries (p.weight δ α))
      (bracket p.level (p.entries (p.weight δ α))
        (p.energyEntries (insertionSymbol p.pos p.hm p.x δ α))) l.pred =
      -(α^2*δ^2/8) * p.markedAt δ α l (force p.pos p.hm p.x) := by
  let s := insertionSymbol p.pos p.hm p.x δ α
  have b : s.f^2 = p.weight δ α := factor_square _ _ _ _ _
  have e := p.bracket_entries s
  rw [b,← p.entries_scale,factor_gradient,p.entries_scale] at e
  rw [e,marked_scale]
  rfl

theorem step_of_positive (hd : 0 < δ) (ha : 0 ≤ α) (hl : 0 < l)
    (h : 0 < p.inserted δ α l) (h' : 0 < p.inserted (δ/2) α (2*l)) :
    InsertionStep (l*δ) δ α (p.meanAt δ α l (force p.pos p.hm p.x))
      (Real.log (p.inserted δ α l)) (Real.log (p.inserted (δ/2) α (2*l))) := by
  let s := insertionSymbol p.pos p.hm p.x δ α
  have b : s.f^2 = p.weight δ α := factor_square _ _ _ _ _
  have u : s.f = p.weight (δ/2) α := factor_half _ _ _ _ _
  have k := p.symbol_moments s (Real.exp_pos _) (factor_range p.pos p.hm p.hx hd ha)
  apply k.step p.heat hd hl rfl
  · rw [b,Real.exp_log h]; rfl
  · rw [u,Real.exp_log h']; rfl
  · rw [b,p.marked_bracket,Real.exp_log h,meanAt]
    field_simp

end Problem
end KSVacuum.Physical
