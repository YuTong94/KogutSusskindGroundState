import KSVacuum.RootedJetBound
import KSVacuum.RectJetEnvelope

/-!
# Passage to the cover through the untruncated rows of a fixed input tensor
-/

noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {j r : ℕ} {α C B p : ℝ} {x v : Energy.Lattice}
  {L : Slot → Slot → ℝ} {f : Slots r → ℝ}
variable {I : Type} {u : Filter I} {R : I → Slot → Slot → ℝ}
  (a : 0 < α) (h : 0 ≤ C) (b : WithinBudget α x f B)
  (l : ∀ i q, Tendsto (fun n => R n i q) u (𝓝 (L i q)))

def QuadraticGrowth (C : ℝ) (x : Energy.Lattice) (L : Slot → Slot → ℝ) :=
  ∀ i q, |L i q| ≤ C*((slotDistance x i:ℝ)+1)^2

include a h in
theorem QuadraticGrowth.kernel (g : QuadraticGrowth C x L) (J q : Slots r) :
    |Local.kernel L J q| ≤ C^r * Jets.moment (2*r) α * weight α x J := by
  rw [Local.kernel,abs_prod]
  calc
    _ ≤ ∏ _ : Fin r, C*((reach x J:ℝ)+1)^2 := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      apply (g (J i) (q i)).trans
      have z : slotDistance x (J i) ≤ reach x J := Local.radial (slotDistance x) J i
      gcongr
    _ = C^r * ((reach x J:ℝ)+1)^(2*r) := by
      rw [prod_const,card_univ,Fintype.card_fin,mul_pow,← pow_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Jets.power_bound a (2*r) _ (Nat.cast_nonneg _))
        (by positivity)

include a h b l in
theorem slotAction_limit (g : ∀ᶠ n in u, QuadraticGrowth C x (R n)) (q : Slots r) :
    Tendsto (fun n => slotAction (R n) f q) u (𝓝 (slotAction L f q)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n J => f J * Local.kernel (R n) J q)
    (b.1.mul_left (C^r * Jets.moment (2*r) α))
    (fun J => tendsto_const_nhds.mul (tendsto_finsetProd univ fun i _ => l (J i) (q i))) ?_
  filter_upwards [g] with n hn
  intro J
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_left (hn.kernel a h J q) (abs_nonneg _)).trans_eq ?_
  ring

include l in
theorem SlotRows.limit [u.NeBot] (s : ∀ᶠ n in u, SlotRows C α p x v (R n)) :
    SlotRows C α p x v L := by
  constructor
  · intro i t
    exact le_of_tendsto (tendsto_finsetSum t (fun q _ => (l i q).abs))
      (s.mono fun n b => b.plain i t)
  intro i t
  exact le_of_tendsto (tendsto_finsetSum t (fun q _ => (l i q).abs.const_mul _))
    (s.mono fun n b => b.rich i t)

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
