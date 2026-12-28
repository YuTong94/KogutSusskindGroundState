import KSVacuum.Transport

/-!
# The tent quadrature

Take the difference of two independent uniforms on {0,...,d-1} for each
coordinate. The multiplicity calculation below identifies this quadrature
with the tent in §2, including the vanishing weights at the endpoints.
-/
noncomputable section
open scoped Quaternion

namespace KSVacuum

abbrev Draw (d : ℕ) := Fin d × Fin d
abbrev Sample (d : ℕ) := Draw d × Draw d

def shift {d : ℕ} (r : Draw d) : ℤ := (r.1.val : ℤ) - r.2.val
def offset {d : ℕ} (s : Sample d) : Site := (shift s.1, shift s.2)

private def drawEquiv (d : ℕ) (k : ℤ) :
    {r : Draw d // shift r = k} ≃ Fin (d - k.natAbs) where
  toFun r := ⟨min r.val.1.val r.val.2.val, by
    have h := r.property
    unfold shift at h
    omega⟩
  invFun a :=
    ⟨(⟨a.val + k.toNat, by omega⟩, ⟨a.val + (-k).toNat, by omega⟩), by
      unfold shift
      dsimp
      omega⟩
  left_inv r := by
    have h := r.property
    unfold shift at h
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv a := by
    apply Fin.ext
    dsimp
    omega

theorem draw_count (d : ℕ) (k : ℤ) :
    Fintype.card {r : Draw d // shift r = k} = d - k.natAbs :=
  (Fintype.card_congr (drawEquiv d k)).trans (Fintype.card_fin _)

private def sampleEquiv (d : ℕ) (p : Site) :
    {s : Sample d // offset s = p} ≃
      {r : Draw d // shift r = p.1} × {r : Draw d // shift r = p.2} where
  toFun s := (⟨s.val.1, congrArg Prod.fst s.property⟩, ⟨s.val.2, congrArg Prod.snd s.property⟩)
  invFun t := ⟨(t.1.val, t.2.val), Prod.ext t.1.property t.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sample_count (d : ℕ) (p : Site) :
    Fintype.card {s : Sample d // offset s = p} = (d - p.1.natAbs) * (d - p.2.natAbs) := by
  rw [Fintype.card_congr (sampleEquiv d p), Fintype.card_prod, draw_count, draw_count]

def tent (d : ℕ) (k : ℤ) : ℝ := (↑(d - k.natAbs) : ℝ) / d^2

theorem tent_law (d : ℕ) (p : Site) :
    (Fintype.card {s : Sample d // offset s = p} : ℝ) / Fintype.card (Sample d) =
      tent d p.1 * tent d p.2 := by
  simp only [sample_count, Sample, Draw, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, tent, div_mul_div_comm, sq]

theorem offset_support {d : ℕ} (s : Sample d) :
    (offset s).1.natAbs < d ∧ (offset s).2.natAbs < d := by
  simp only [offset, shift]
  omega

section
variable {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]

def avg (f : ι → E) : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i

theorem avg_const [Nonempty ι] (a : E) : avg (fun _ : ι => a) = a := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

theorem avg_add (f g : ι → E) :
    avg (fun i => f i + g i) = avg f + avg g := by
  rw [avg, Finset.sum_add_distrib, smul_add, avg, avg]

end

theorem avg_twist {ι : Type*} [Fintype ι] (g : Frame) (v w : Site) (f : ι → ℍ) :
    avg (fun i => twist g v w (f i)) = twist g v w (avg f) := by
  rw [avg, avg, twist_smul]
  simp only [twist, Finset.mul_sum, Finset.sum_mul]

theorem norm_avg_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ι → E) (B : ℝ)
    (h : ∀ i, ‖f i‖ ≤ B) : ‖avg f‖ ≤ B := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [avg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hc]
  apply (norm_sum_le _ f).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

end KSVacuum
