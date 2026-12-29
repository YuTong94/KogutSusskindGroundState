import KSVacuum.RegularUpperTailPowers
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Positive geometric means for reflected Cartesian products
-/

noncomputable section
open Real Finset
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Chess
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  {f g : I → ℝ} {A B Z : ℝ}

def mean (f : I → ℝ) := ∏ i, f i ^ (1/(Fintype.card I:ℝ))

theorem mean_nonneg (h : ∀ i, 0 ≤ f i) : 0 ≤ mean f :=
  prod_nonneg fun i _ => rpow_nonneg (h i) _

theorem mean_mono (h : ∀ i, 0 ≤ f i) (k : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  prod_le_prod₀ (fun i _ => rpow_nonneg (h i) _)
    (fun i _ => rpow_le_rpow (h i) (k i) (by positivity))

theorem mean_as_root (h : ∀ i, 0 ≤ f i) :
    mean f = (∏ i, f i) ^ (1/(Fintype.card I:ℝ)) :=
  Real.finsetProd_rpow _ _ (fun i _ => h i) _

theorem mean_scale [Nonempty I] (h : ∀ i, 0 ≤ f i) (p : 0 ≤ Z) :
    mean (fun i => f i / Z) = mean f / Z := by
  rw [mean_as_root (fun i => div_nonneg (h i) p),prod_div_distrib,prod_const,card_univ,
    div_rpow (prod_nonneg fun i _ => h i) (pow_nonneg p _),mean_as_root h,
    ← rpow_natCast_mul p,mul_div_cancel₀ _ (by positivity : (Fintype.card I:ℝ) ≠ 0),
    rpow_one]

theorem mean_pair {F : I → J → ℝ} (p : ∀ i j, 0 ≤ F i j) :
    mean (fun i => mean (F i)) = mean (fun d : I × J => F d.1 d.2) := by
  rw [mean_as_root (fun i => mean_nonneg (p i)),mean_as_root (fun d : I × J => p d.1 d.2)]
  simp_rw [show ∀ i, mean (F i) = (∏ j, F i j) ^ (1/(Fintype.card J:ℝ)) from
    fun i => mean_as_root (p i)]
  have a (i) : 0 ≤ ∏ j, F i j := prod_nonneg fun j _ => p i j
  rw [Real.finsetProd_rpow _ _ (fun i _ => a i),
    ← rpow_mul (prod_nonneg fun i _ => a i),Fintype.prod_prod_type,
    Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,one_mul,mul_comm (Fintype.card J:ℝ)]

theorem mean_triple {F : I → J → H → ℝ} (p : ∀ i j k, 0 ≤ F i j k) :
    mean (fun i => mean (fun j => mean (F i j))) =
      mean (fun d : I × J × H => F d.1 d.2.1 d.2.2) := by
  simp_rw [show ∀ i, mean (fun j => mean (F i j)) =
    mean (fun d : J × H => F i d.1 d.2) from fun i => mean_pair (p i)]
  exact mean_pair (fun i d => p i d.1 d.2)

theorem three_axes {u : I → ℝ} {v : I → J → ℝ} {w : I → J → H → ℝ}
    (x : A ≤ mean u) (y : ∀ i, u i ≤ mean (v i)) (t : ∀ i j, v i j ≤ mean (w i j))
    (a : ∀ i, 0 ≤ u i) (b : ∀ i j, 0 ≤ v i j) (c : ∀ i j k, 0 ≤ w i j k) :
    A ≤ mean (fun d : I × J × H => w d.1 d.2.1 d.2.2) := by
  rw [← mean_triple c]
  exact x.trans (mean_mono a (fun i => (y i).trans (mean_mono (b i) (t i))))

end MicroSlice.Chess

end KSVacuum.Haar.Forest.Rect.Mesh
