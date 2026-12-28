import KSVacuum.PWHeatAction

/-!
# Two-sided interacting heat estimates on the full positive cone
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Tensor Poly Filter Topology
variable {N m n : ℕ} {x u : ℝ} (hN : 2 ≤ N) (hm : 1 < m)

def twenty (p : Problem N m) := p.physicalHeat (show (0:ℝ) < 20 by norm_num)

def projectedTest (p : Problem N m) (n : ℕ) (f g : RealSpace N) :=
  (⟪proj N n (includeReal N g),includeReal N ((twenty p).op f)⟫_ℂ).re

def tailError (n : ℕ) (f g : RealSpace N) :=
  ‖proj N n (includeReal N g) - includeReal N g‖ * ‖f‖

theorem tail_limit (f g : RealSpace N) :
    Tendsto (fun n => tailError n f g) atTop (𝓝 0) := by
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp (Poly.converges (includeReal N g))).mul_const ‖f‖
  rw [zero_mul] at h
  exact h

theorem projected_error (p : Problem N m) (n : ℕ) (f g : RealSpace N) :
    |projectedTest p n f g - ⟪(twenty p).op f,g⟫_ℝ| ≤ tailError n f g := by
  have h : ‖(twenty p).op f‖ ≤ ‖f‖ :=
    ((twenty p).op.le_opNorm f).trans
      (mul_le_of_le_one_left (norm_nonneg _) (p.heat_contraction (div_pos (by norm_num) p.hx) (p.nonneg 0)))
  rw [projectedTest,real_inner_comm g,← Complex.ofReal_re ⟪g,_⟫_ℝ,← real_pair,
    ← Complex.sub_re,← inner_sub_left]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((real_norm _).le.trans h) (norm_nonneg _)))

def lower (p : Problem N m) : ℝ := exp (-20*p.height)*(1/2:ℝ)^(2*N^2)
def upper (N : ℕ) : ℝ := 2^(2*N^2)

theorem test_limit (n : ℕ) (f g : RealSpace N) :
    Tendsto (fun j => projectedTest (vanishing hN hm j) n f g)
      atTop (𝓝 (freeTest n f g).re) := (projected_limit hN hm n f g).re

theorem decay_limit :
    Tendsto (fun j => exp (-20*(vanishing hN hm j).height)) atTop (𝓝 1) := by
  simpa only [mul_zero,exp_zero] using ((height_limit hN hm).const_mul (-20)).rexp

theorem projected_bounds (p : Problem N m) (hp : p.j = .full) (n : ℕ)
    {f g : RealSpace N} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    lower p * haarMass f * haarMass g ≤ ⟪(twenty p).op f,g⟫_ℝ + exp (-20*p.height)*tailError n f g ∧
    ⟪(twenty p).op f,g⟫_ℝ ≤ upper N * haarMass f * haarMass g + tailError n f g := by
  let q := vanishing p.hN p.hm
  let a := exp (-20*p.height)
  have h (j : ℕ) :
      a * ⟪(twenty (q j)).op f,g⟫_ℝ ≤ ⟪(twenty p).op f,g⟫_ℝ ∧
      exp (-20*(q j).height) * ⟪(twenty p).op f,g⟫_ℝ ≤ ⟪(twenty (q j)).op f,g⟫_ℝ :=
    p.physical_bounds (q := q j) hp (by norm_num : (0:ℝ) < 20) hf hg
  have k := test_limit p.hN p.hm n f g
  have r := test_bounds n hf hg
  constructor
  · rw [lower,mul_assoc,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (show (1/2:ℝ)^(2*N^2)*(haarMass f*haarMass g) ≤
      (freeTest n f g).re by rw [← mul_assoc]; exact r.1) (exp_pos _).le).trans ?_
    refine le_of_tendsto (k.const_mul a) (Filter.Eventually.of_forall fun j => ?_)
    have t := (abs_sub_le_iff.mp (projected_error (q j) n f g)).1
    change a * projectedTest (q j) n f g ≤ _ + a * _
    linarith only [(h j).1,mul_le_mul_of_nonneg_left t (show 0 ≤ a from (exp_pos _).le)]
  · have e := (decay_limit p.hN p.hm).mul_const ⟪(twenty p).op f,g⟫_ℝ
    rw [one_mul] at e
    refine le_trans ?_ (add_le_add_left r.2 _)
    refine le_of_tendsto_of_tendsto e (k.add_const (tailError n f g))
      (Filter.Eventually.of_forall fun j => ?_)
    exact (h j).2.trans (by
      have b := (abs_sub_le_iff.mp (projected_error (q j) n f g)).2
      change _ ≤ projectedTest (q j) n f g + _
      linarith only [b])

theorem interacting_bounds (p : Problem N m) (hp : p.j = .full)
    {f g : RealSpace N} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ⟪(twenty p).op f,g⟫_ℝ ∈ Set.Icc (lower p * haarMass f * haarMass g) (upper N * haarMass f * haarMass g) := by
  have a := ((tail_limit f g).const_mul (exp (-20*p.height))).const_add ⟪(twenty p).op f,g⟫_ℝ
  have b := (tail_limit f g).const_add (upper N * haarMass f * haarMass g)
  rw [mul_zero,add_zero] at a
  rw [add_zero] at b
  exact ⟨ge_of_tendsto a (Filter.Eventually.of_forall fun n =>
    (projected_bounds p hp n hf hg).1),
    ge_of_tendsto b (Filter.Eventually.of_forall fun n =>
    (projected_bounds p hp n hf hg).2)⟩

end KSVacuum.Physical.PW
