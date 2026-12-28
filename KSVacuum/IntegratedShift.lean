import KSVacuum.PerturbedInterpolation

/-!
# The integral of an integrable directional derivative is zero
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

def Direction (i : I) (P D : (I → ℝ) → ℝ) :=
  ∀ (x : I → ℝ) (t : ℝ),
    HasDerivAt (fun s : ℝ => P (x + Pi.single i s)) (D (x + Pi.single i t)) t

variable {P D : (I → ℝ) → ℝ}

theorem Direction.vanish (h : Direction i P D) (c : Continuous D)
    (p : Integrable P) (d : Integrable D) : (∫ x, D x) = 0 := by
  let Y (x : I → ℝ) (t : ℝ) := D (x + Pi.single i t)
  have e : Continuous (Function.uncurry Y) :=
    c.comp (continuous_fst.add ((continuous_single (A:=fun _ : I => ℝ) i).comp continuous_snd))
  have b : Integrable (Function.uncurry Y)
      (volume.prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
    apply (integrable_prod_iff' e.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun t => d.comp_add_right (Pi.single i t)),?_⟩
    have u (t : ℝ) : (∫ x, ‖Function.uncurry Y (x,t)‖) = ∫ x, ‖D x‖ :=
      integral_add_right_eq_self (fun x => ‖D x‖) (Pi.single i t)
    simp_rw [u]
    exact integrable_const _
  have f (x : I → ℝ) : (∫ t in Set.Ioc (0:ℝ) 1, Y x t) =
      P (x + Pi.single i (1:ℝ)) - P x := by
    have l : Continuous (Y x) := c.comp (continuous_const.add (continuous_single (A:=fun _ : I => ℝ) i))
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h x t)
        (l.intervalIntegrable 0 1),Pi.single_zero,add_zero]
  have g (t : ℝ) : (∫ x, Y x t) = ∫ x, D x := integral_add_right_eq_self D (Pi.single i t)
  have a := integral_integral_swap (f:=Y) b
  simp_rw [f,g] at a
  rw [integral_sub (p.comp_add_right _) p,integral_add_right_eq_self,sub_self,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const,
    sub_zero,one_smul] at a
  exact a.symm

end KSVacuum.Perturbed
