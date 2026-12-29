import KSVacuum.MicroTransportAngular

/-!
# Nested complex domains with a volume-independent interior margin
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}

structure Level (k : ℝ) : Prop where
  pos : 0 < k
  top : k < 1

theorem Level.larger (a : Level k) : ∃ l, Level l ∧ k < l :=
  ⟨(k+1)/2,⟨by linarith [a.pos],by linarith [a.top]⟩,by linarith [a.top]⟩

structure Box (r k : ℝ) (x : Input N M) : Prop where
  left : ‖x.1‖ ≤ ‖embedL‖+k
  gap : ‖x.2.1-x.1‖ ≤ k*r/4
  face : ‖x.2.2‖ ≤ k*r^2

theorem Box.admissible (h : Box r k x) (a : Level k) (s : Small r) :
    x ∈ admissibleSet N M r := by
  refine ⟨?_,h.gap.trans_lt ?_,h.face.trans_lt ?_⟩
  · unfold outer
    linarith only [h.left,a.top]
  · linarith only [mul_lt_mul_of_pos_right a.top s.pos]
  simpa using mul_lt_mul_of_pos_right a.top (pow_pos s.pos 2)

theorem Box.mono (h : Box r k x) (s : Small r) (a : k ≤ l) : Box r l x :=
  ⟨h.left.trans (by gcongr),h.gap.trans (by have := s.pos; gcongr),
    h.face.trans (mul_le_mul_of_nonneg_right a (sq_nonneg _))⟩

def margin (r k l : ℝ) := (l-k)*r^2/8

theorem margin_pos (s : Small r) (a : k < l) : 0 < margin r k l := by
  unfold margin
  have := s.pos
  have := sub_pos.mpr a
  positivity

theorem Box.perturb (h : Box r k x) (s : Small r) (a : k < l)
    (b : ‖y‖ ≤ margin r k l) : Box r l (x+y) := by
  have h₁ := (norm_fst_le y).trans b
  have h₂ := (norm_fst_le y.2).trans ((norm_snd_le y).trans b)
  have h₃ := (norm_snd_le y.2).trans ((norm_snd_le y).trans b)
  have e : (l-k)*r^2 ≤ (l-k)*r :=
    mul_le_mul_of_nonneg_left (by nlinarith [s.pos,s.unit]) (sub_nonneg.mpr a.le)
  have f : (l-k)*r ≤ l-k := mul_le_of_le_one_right (sub_nonneg.mpr a.le) s.unit
  unfold margin at h₁ h₂ h₃
  constructor
  · exact (norm_add_le x.1 y.1).trans (by linarith only [h.left,h₁,e,f,a])
  · change ‖(x.2.1 + y.2.1) - (x.1 + y.1)‖ ≤ _
    rw [add_sub_add_comm]
    exact (norm_add_le ..).trans (by linarith only [h.gap,h₁,h₂,e,norm_sub_le y.2.1 y.1])
  exact (norm_add_le x.2.2 y.2.2).trans
    (by linarith only [h.face,h₃,mul_nonneg (sub_nonneg.mpr a.le) (sq_nonneg r)])

end KSVacuum.Physical.MicroEuler.Locality
