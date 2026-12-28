import KSVacuum.ProductSegment

/-!
# An estimate for replacing part of a ring

Retain one bare heat interval at the end to test the operator order,
then use cyclicity to test the remaining product in the pinned basis.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

def segmentTail (hd : 0 < δ) (l : ℕ) :=
  p.approxOp hd l * onReal (p.bare.weight δ p.u)

theorem tail_heat (l : ℕ) : p.segmentTail hd l * p.bare.heatOp hd = p.approxOp hd (l+1) := by
  rw [segmentTail,mul_assoc,approxOp,approxOp,pow_succ]
  rfl

theorem tail_pos (l : ℕ) (hv : 0 ≤ v) : 0 ≤ p.segmentTail hd l v :=
  p.approx_pos hd l (p.kick_pos hd hv)

theorem bare_test (k l : ℕ) :
    (p.bare.heatExpansion hd 0).test (p.approxOp hd k * p.segmentTail hd l) =
      p.bare.inserted δ p.u (k+(l+1)) := by
  have e : (p.approxOp hd k * p.segmentTail hd l) * p.bare.heatOp hd =
      p.approxOp hd (k+(l+1)) := by
    rw [mul_assoc,p.tail_heat,approxOp,approxOp,approxOp,← pow_add]
  apply ((p.bare.heatExpansion hd 0).test_sum _).unique
  apply (p.bare.inserted_series hd p.u (by omega : 0 < k+(l+1))).congr_fun
  intro i
  change (p.bare.heatExpansion hd 0).a i * ⟪p.bare.basisReal i,
    (p.approxOp hd k * p.segmentTail hd l) (p.bare.basisReal i)⟫_ℝ =
      ⟪p.bare.basisReal i,p.approxOp hd (k+(l+1)) (p.bare.basisReal i)⟫_ℝ
  rw [← e,p.bare.heat_decay]
  change _ = ⟪p.bare.basisReal i,(p.approxOp hd k * p.segmentTail hd l)
    (p.bare.heatOp hd (p.bare.basisReal i))⟫_ℝ
  rw [p.bare.heat_mode,map_smul,real_inner_smul_right]

theorem pinned_test (l : ℕ) :
    (p.bare.heatExpansion hd 0).test (p.heatOp ht * p.segmentTail hd l) =
      (p.heatExpansion ht 0).test (p.approxOp hd (l+1)) := by
  rw [← p.tail_heat hd l]
  exact Expansion.test_cycle _ _ _

theorem test_segment {k l : ℕ} (h : t = k*δ) (hl : 0 < l) :
    let a := (p.heatExpansion ht 0).test (p.approxOp hd l)
    let z := p.bare.inserted δ p.u (k+l)
    exp (-t*p.shift) * a ≤ z ∧ exp (-t*p.shift) * z ≤ a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  dsimp only
  rw [← p.bare_test hd,← p.pinned_test ht hd]
  have e := p.bare.test_order hd
  have f (v : RealSpace N) (hv : 0 ≤ v) := p.replace_segment ht hd h (p.tail_pos hd n hv)
  constructor
  · rw [← one_mul ((p.bare.heatExpansion hd 0).test (p.approxOp hd k * _))]
    apply e
    intro v hv
    have b := inner_mono hv (f v hv).1
    rw [real_inner_smul_right] at b
    rw [one_mul]
    exact b
  · rw [← one_mul ((p.bare.heatExpansion hd 0).test (p.heatOp ht * _))]
    apply e
    intro v hv
    have b := inner_mono hv (f v hv).2
    rw [real_inner_smul_right] at b
    rw [one_mul]
    exact b

end Problem
end KSVacuum.Physical
