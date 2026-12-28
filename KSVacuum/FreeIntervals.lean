import KSVacuum.FreeComposition

/-!
# Composition of a microscopic free mesh between sampled pins
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator.Mesh
open Hodge LinearMap
open scoped InnerProductSpace

variable {N M m : ℕ} (hn : 0 < N) (r : Plan N M)
  {δ α x y : ℝ}

open Haar MeasureTheory
variable {t : ℝ} {n : ℕ}

theorem free_meas {Ω : Type*} [MeasurableSpace Ω] {x y : Ω → Vector N}
    (hx : Measurable x) (hy : Measurable y) (hd : 0 < δ) :
    Measurable fun z => transfer hn r δ 0 (x z) (y z) := by
  simp_rw [← product_free hn r hd]
  apply Finset.measurable_fun_prod
  intro i _
  have a := (measurable_pi_apply i).comp hx
  have b := (measurable_pi_apply i).comp hy
  simp only [Function.comp_def] at a b
  simp only [oscillator]
  split <;> simp only [particle,Mehler.kernel,Mehler.cost] <;> fun_prop

theorem string_pos (hd : 0 < δ) (x y : Vector N) (z : Fin n → Vector N) :
    0 < string hn r δ 0 x y z := by
  induction n generalizing x with
  | zero => exact free_positive hn r hd x y
  | succ n ih => exact mul_pos (free_positive hn r hd _ _) (ih _ _)

theorem string_meas {Ω : Type*} [MeasurableSpace Ω] {x y : Ω → Vector N}
    {z : Ω → Fin n → Vector N} (hx : Measurable x) (hy : Measurable y)
    (hz : Measurable z) (hd : 0 < δ) :
    Measurable fun a => string hn r δ 0 (x a) (y a) (z a) := by
  induction n generalizing x with
  | zero => exact free_meas hn r hx hy hd
  | succ n ih =>
    have a := (measurable_pi_apply 0).comp hz
    have b : Measurable fun u => Fin.tail (z u) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hz
    exact (free_meas hn r hx a hd).mul (ih a b)

theorem free_interval (hd : 0 < δ) (x y : Vector N) (n : ℕ) :
    Integrable (fun z : Fin n → Vector N => string hn r δ 0 x y z) ∧
      (∫ z : Fin n → Vector N, string hn r δ 0 x y z) = transfer hn r ((n+1)*δ) 0 x y := by
  induction n generalizing x with
  | zero =>
    have h : (volume : Measure (Fin 0 → Vector N)) Set.univ = 1 := by
      rw [volume_pi,Measure.pi_univ]
      simp
    have : IsProbabilityMeasure (volume : Measure (Fin 0 → Vector N)) := ⟨h⟩
    simp only [string,integral_const,probReal_univ,one_smul,Nat.cast_zero,zero_add,one_mul,and_true]
    exact integrable_const _
  | succ n ih =>
    have hp : 0 < ((n:ℝ)+1)*δ := by positivity
    have k := free_compose hn r hd hp x y
    have j : Integrable (fun z => transfer hn r δ 0 x z *
        transfer hn r ((n+1)*δ) 0 z y) := by
      by_contra h
      rw [integral_undef h] at k
      exact (free_positive hn r (add_pos hd hp) _ _).ne k
    have b (z : Vector N) (v : Fin n → Vector N) :
        string hn r δ 0 x y (Fin.cons z v) =
          transfer hn r δ 0 x z * string hn r δ 0 z y v := by
      simp only [string,Fin.cons_zero,Fin.tail_cons]
    have v (z : Vector N) :
        (∫ u : Fin n → Vector N, string hn r δ 0 x y (Fin.cons z u)) =
          transfer hn r δ 0 x z * transfer hn r ((n+1)*δ) 0 z y := by
      simp only [b,integral_const_mul,(ih z).2]
    have e := Mehler.uncons (F := fun z : Fin (n+1) → Vector N => string hn r δ 0 x y z)
      (string_meas hn r measurable_const measurable_const measurable_id' hd)
      (fun z => (string_pos hn r hd x y z).le)
      (fun z => by simp only [b]; exact (ih z).1.const_mul _)
      (by simp only [v]; exact j)
    refine ⟨e.1, e.2.trans ?_⟩
    simp only [v,k,Nat.cast_succ]
    rw [show δ + ((n:ℝ)+1)*δ = (n+1+1)*δ by ring]

end KSVacuum.Oscillator.Mesh
