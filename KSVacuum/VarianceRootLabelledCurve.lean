import KSVacuum.VarianceRootLabelledMorse

/-!
# The logarithmic correction along an invertible segment meeting at the origin
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I A J : Type} [Fintype A] [Fintype J] [DecidableEq J]
    {G : Hessian.Grid I} {c : A → I} {ρ : J → I} {n r s : ℕ}
    {α β B C D L V R : ℝ} {T : (A → ℝ) → (J → ℝ) → ℝ}
variable {H K : (A → ℝ) → Mat J} {x : A → ℝ}

def correctionJetPrice (V D δ B C : ℝ) (s n : ℕ) :=
  linkPrice V D (δ/2) (inversionPrice V D (δ/2) B C s n) (B+B) s n

omit [DecidableEq J] [Fintype J] in
theorem KernelJet.blend_test {t : ℝ} (h : KernelJet G c ρ α n B x ∅ H)
    (d : KernelJet G c ρ α n B x ∅ K) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    KernelJet G c ρ α n B x ∅ (fun y => blend (H y) (K y) t) := by
  have z := (h.scale (1-t)).add (d.scale t)
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1,
    show (1-t)*B+t*B = B by ring] at z
  exact z

theorem curve_smooth_at {t : ℝ}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => H z i j) x)
    (d : ∀ i j, ContDiffAt ℝ ∞ (fun z => K z i j) x)
    (e : (blend (H x) (K x) t).det ≠ 0) (i j : J) :
    ContDiffAt ℝ ∞ (fun z : (A → ℝ) × ℝ => traceCurve (H z.1) (K z.1) z.2 i j) (x,t) := by
  have u (r s : J) : ContDiffAt ℝ ∞ (fun z : (A → ℝ) × ℝ => H z.1 r s) (x,t) :=
    (h r s).comp (x,t) contDiffAt_fst
  have w (r s : J) : ContDiffAt ℝ ∞ (fun z : (A → ℝ) × ℝ => K z.1 r s) (x,t) :=
    (d r s).comp (x,t) contDiffAt_fst
  have v (r s : J) :
      ContDiffAt ℝ ∞ (fun z : (A → ℝ) × ℝ => blend (H z.1) (K z.1) z.2 r s) (x,t) := by
    simp only [blend,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact ((contDiffAt_const.sub contDiffAt_snd).mul (u r s)).add (contDiffAt_snd.mul (w r s))
  simp only [traceCurve,Matrix.mul_apply,Matrix.sub_apply]
  exact ContDiffAt.sum fun r _ =>
    (inverse_entry_smooth (Q := fun z : (A → ℝ) × ℝ => blend (H z.1) (K z.1) z.2) v
      e i r).mul ((w r j).sub (u r j))

variable [Fintype I] (p : 0 < β) (l : β < α)
  (a : Packed G ρ V D s) (b : 0 ≤ B) (v : 0 ≤ C)
include p l a b v

theorem KernelJet.correction (h : KernelJet G c ρ α n B x ∅ H)
    (d : KernelJet G c ρ α n B x ∅ K) (e : K x = H x)
    (r : ∀ i j, |(H x)⁻¹ i j| ≤ C*attenuate G α (ρ i) (ρ j))
    (q : ∀ᶠ y in 𝓝 x, (∀ i j, ContDiffAt ℝ ∞ (fun z => H z i j) y) ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun z => K z i j) y) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, (blend (H y) (K y) t).det ≠ 0)) :
    KernelJet G c ρ β n (correctionJetPrice V D (α-β) B C s n) x ∅
      (fun y => logCorrection (H y) (K y)) := by
  apply KernelJet.integrate (F := fun y => traceCurve (H y) (K y))
  · filter_upwards [q] with y hy
    exact fun t ht => curve_smooth_at hy.1 hy.2.1 (hy.2.2 t ht)
  intro t ht
  let γ := β + (α-β)/2
  have k : β < γ := by unfold γ; linarith
  have m : γ < α := by unfold γ; linarith
  have z : blend (H x) (K x) t = H x := by
    rw [blend,e,← add_smul,sub_add_cancel,one_smul]
  have y := (h.blend_test d ht).inverse (p.trans k) m a b v
    (q.self_of_nhds.2.2 t ht) (by rw [z]; exact r)
  have w := y.product p k a (v.trans (inversion_floor ..)) (add_nonneg b b)
    ((d.sub h).reduce m.le)
  rw [show γ-β = (α-β)/2 by unfold γ; ring,show α-γ = (α-β)/2 by unfold γ; ring,
    Set.empty_union] at w
  exact w

end KSVacuum.Perturbed.Variance.Roots
