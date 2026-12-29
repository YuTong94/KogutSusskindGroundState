import KSVacuum.CoverKernelFineInterleave
import KSVacuum.EllipticBlockTime

/-!
# Cyclic product of microscopic kernels at every unretained time
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open TimeRing Uneven.Slab.Elliptic.Blocking
open scoped ENNReal Fin.CommRing
variable {Ω G : Type} [MeasurableSpace Ω] [MeasurableSpace G]
  {l k : ℕ} [NeZero l] (F : Ω → Ω → G → ℝ≥0∞)

omit [MeasurableSpace Ω] [MeasurableSpace G] in
theorem micro_line (k : ℕ) (x : ℕ → Ω) (u : ℕ → G) :
    micro F k (x 0) (x (k+1)) ((fun i => (x (i.val+1),u i.val)),u k) =
      ∏ i : Fin (k+1), F (x i.val) (x (i.val+1)) (u i.val) := by
  induction k generalizing x u with
  | zero => simp [micro]
  | succ k ih =>
    rw [micro,Fin.prod_univ_succ]
    exact congrArg (fun r => F (x 0) (x 1) (u 0) * r)
      (ih (fun i => x (i+1)) (fun i => u (i+1)))

variable (p : Paths (Ω × G) (l*(k+1))) (i : Fin l)

theorem pack_plane :
    (pack Ω G l k p).1 i = (p (address (k+1) i 0)).1 := by
  rw [show address (k+1) i 0 = _ from address_fin i (0 : Fin (k+1))]
  rfl

theorem pack_inner :
    (pack Ω G l k p).2 i =
      ((fun s => ((p (address (k+1) i (s.val+1))).1,(p (address (k+1) i s.val)).2)),
        (p (address (k+1) i k)).2) := by
  let b : Paths (Ω × G) (k+1) := fun s => p (finProdFinEquiv (i,s))
  apply Prod.ext
  · funext s
    refine (interval_inner b s).trans ?_
    dsimp only
    rw [show address (k+1) i (s.val+1) = _ from address_fin i s.succ,
      show address (k+1) i s.val = _ from address_fin i s.castSucc]
  rw [show address (k+1) i k = _ from address_fin i (Fin.last k)]
  rfl

theorem micro_cycle :
    extended (micro F k) (pack Ω G l k p) =
      ∏ t : Fin (l*(k+1)), F (p t).1 (p (finRotate _ t)).1 (p t).2 := by
  rw [extended,← (finProdFinEquiv (m := l) (n := k+1)).prod_comp
      (fun t => F (p t).1 (p (finRotate _ t)).1 (p t).2),Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [pack_plane,pack_plane,pack_inner,finRotate_apply,← address_last]
  refine (micro_line F k (fun j => (p (address (k+1) i j)).1)
    (fun j => (p (address (k+1) i j)).2)).trans ?_
  refine prod_congr rfl fun s _ => ?_
  rw [address_next,address_fin,finRotate_apply]

end KSVacuum.Haar.Forest.Rect.Slices
