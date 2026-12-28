import KSVacuum.MeshKernel

/-!
# The free-mode Gaussian integral before the change of variables

Every free interval is a product of Mehler densities and free-particle
densities. The colour average uses normalized Haar probability.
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

abbrev Vector (N : ℕ) := Index N → ℝ

theorem product_free (hd : 0 < δ) (x y : Vector N) :
    (∏ i, oscillator (freq hn r 0 i) δ (x i) (y i)) = transfer hn r δ 0 x y := by
  simp_rw [free_one hn r hd]
  simp only [prod_mul_distrib,← exp_sum,sum_neg_distrib,sum_sub_distrib,← sum_div,
    sum_add_distrib,transfer,action,term,amplitude,mixed,zero_mul,add_zero]

def string (δ α : ℝ) (x y : Vector N) : {n : ℕ} → (Fin n → Vector N) → ℝ
  | 0, _ => transfer hn r δ α x y
  | _+1, z => transfer hn r δ α x (z 0) * string δ α (z 0) y (Fin.tail z)

def twisted (δ α : ℝ) (g : GroupQ) (z : Fin (n+1) → Vector N) :=
  string hn r δ α (z 0) (induced (basis hn r 0) (Colour.rotation hn g) (z 0)) (Fin.tail z)

def integral (δ α : ℝ) (n : ℕ) :=
  ∫ g, (∫ z : Fin (n.pred+1) → Vector N, twisted hn r δ α g z) ∂probability

theorem change_string (hd : 0 < δ) (ha : 0 ≤ α) (hw : ∀ i, 0 < rate hn r δ α i)
    (x y : Vector N) (z : Fin n → Vector N) :
    let T := mapModes hn r δ α
    (jac hn r δ)^(n+1) * string hn r δ α (T x) (T y) (fun i => T (z i)) =
      Mehler.chain (rate hn r δ α) δ x y z := by
  induction n generalizing x with
  | zero =>
    simp only [string,Mehler.chain,zero_add,pow_one]
    exact transfer_eq hn r hd ha hw x y
  | succ n ih =>
    dsimp only
    rw [string,Mehler.chain,pow_succ',mul_mul_mul_comm,transfer_eq hn r hd ha hw]
    exact congrArg (_ * ·) (ih (z 0) (Fin.tail z))

theorem change_twist (hd : 0 < δ) (ha : 0 ≤ α) (hw : ∀ i, 0 < rate hn r δ α i)
    (g : GroupQ) (z : Fin (n+1) → Vector N) :
    (jac hn r δ)^(n+1) * twisted hn r δ α g (fun i => mapModes hn r δ α (z i)) =
      Mehler.loop (rate hn r δ α) δ (Colour.seam hn r g δ α) z := by
  rw [twisted,← seam_identity]
  exact change_string hn r hd ha hw _ _ (Fin.tail z)

theorem sampled_eq (hd : 0 < δ) (ha : 0 ≤ α) (hw : ∀ i, 0 < rate hn r δ α i) (n : ℕ) :
    sampled hn r δ α n = integral hn r δ α n := by
  apply integral_congr_ae
  filter_upwards [] with g
  rw [circle_volume (jac_pos hn r hd) (det_map hn r hd α) (n.pred+1) (twisted hn r δ α g),
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
    (change_twist hn r hd ha hw g z).symm)

end KSVacuum.Oscillator.Mesh
