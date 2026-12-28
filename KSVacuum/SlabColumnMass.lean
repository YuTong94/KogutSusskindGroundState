import KSVacuum.SlabRows

/-!
# Sharp column mass bounds for the actual averaging stencils
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}

omit [NeZero N] in
theorem period_lower (h : g.Repeats m N) : k ≤ N := by
  have w := knot_gap g 0 m
  rw [h.knot,add_sub_cancel_left] at w
  have t : k*m ≤ N := by exact_mod_cast w
  exact (Nat.le_mul_of_pos_right _ (NeZero.pos m)).trans t

theorem edge_mass (h : g.Repeats m N) (x : ZMod N) :
    (k:ℝ) * ∑ j : ZMod m, kernel1 g true j x = 1 := by
  have hk := g.large
  let : NeZero k := ⟨by omega⟩
  let u : ZMod N → ℝ := Pi.single x 1
  have hu : ∑ i : ZMod N, cycle u i.val = 1 := by simp [u,cycle,Pi.single_apply]
  change (k:ℝ) * ∑ j : ZMod m, g.L (cycle u) j.val = _
  unfold AxisMap.L
  rw [sum_avg,← avg_scale]
  have v (a : Draw k) : (k:ℝ) * ∑ j : ZMod m,
      (k:ℝ)⁻¹ * segment (cycle u) (g.pos j.val a) (g.pos (j.val+1) a) = 1 := by
    rw [← mul_sum,partition_period (cycle_period u) (fun j => g.pos j a)
      (fun j => (g.ordered j a).le) (by simpa using h.sample 0 a),hu,mul_one,
      mul_inv_cancel₀ (by positivity)]
  simp only [v,avg_const]

variable {b n : ℕ}

theorem nodal_mass (s : Pattern n) (hb : 0 < b)
    (w : ∀ j : ℤ, s.p (j+b*m) = s.p j + N) (x : ZMod N) :
    (↑(b*n):ℝ) * ∑ j : ZMod m, kernel1 (s.axis hb) false j x ≤ 1 := by
  let u : ZMod N → ℝ := Pi.single x 1
  have v := s.contraction hb w (cycle u) (cycle_period _) (by
    intro i; simp [u,cycle,Pi.single_apply]; split <;> norm_num)
  have hu : ∑ i : ZMod N, cycle u i.val = 1 := by simp [u,cycle,Pi.single_apply]
  rw [hu] at v
  exact v

def ColumnMass (g : AxisMap k) (m N : ℕ) [NeZero m] [NeZero N] :=
  ∀ (e : Bool) (x : ZMod N), (k:ℝ) * ∑ j : ZMod m, kernel1 g e j x ≤ 1

theorem pattern_mass (s : Pattern n) (hb : 0 < b)
    (w : ∀ j : ℤ, s.p (j+b*m) = s.p j + N) :
    ColumnMass (s.axis hb) m N := by
  intro e x
  cases e
  · exact nodal_mass s hb w x
  exact (edge_mass (s.repeats hb w) x).le

theorem ColumnMass.plane (a : ColumnMass g m N) (b : ColumnMass f m N) (p q : Bool)
    (x : ZMod N × ZMod N) :
    (k:ℝ) * ∑ j : ZMod m × ZMod m, kernel2 g f p q j x ≤ 1 := by
  have e := a p x.1
  have u := b q x.2
  apply le_trans _ ((mul_le_of_le_one_left
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => kernel1_nonneg ..)) e).trans u)
  rw [Fintype.sum_prod_type]
  simp only [kernel2,← mul_sum,← sum_mul]
  exact le_of_eq (by ring)

theorem ColumnMass.entry (a : ColumnMass g m N) (b : ColumnMass f m N) (p q : Bool)
    (x : ZMod N × ZMod N) (j : ZMod m × ZMod m) :
    (k:ℝ) * kernel2 g f p q j x ≤ 1 :=
  (mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => kernel2 g f p q i x)
    (fun _ _ => kernel2_nonneg ..) (mem_univ j)) (Nat.cast_nonneg _)).trans (a.plane b p q x)

end KSVacuum.Uneven.Slab
