import KSVacuum.RectFamilyFlat

/-!
# Linearization of noncommutative plaquette discrepancies
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Folding
variable {k n m l r N M T : ℕ}
variable {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (x : Vert N M T) (i j : Fin 3)

structure Tangent (U : ℝ → Edge N M T → GroupQ) (A : Edge N M T → ℍ) : Prop where
  at_zero : U 0 = 1
  rate : ∀ e, HasDerivAt (fun t => reprQ (U t e)) (A e) 0

def curl (A : Edge N M T → ℍ) :=
  (A (x,i)+A (x+step i,j)) - (A (x,j)+A (x+step j,i))

def difference (V : Edge N M T → GroupQ) :=
  reprQ (V (x,i) * V (x+step i,j)) - reprQ (V (x,j) * V (x+step j,i))

theorem Tangent.pair (h : Tangent U A) (e f : Edge N M T) :
    HasDerivAt (fun t => reprQ (U t e * U t f)) (A e + A f) 0 := by
  have q := (h.rate e).mul (h.rate f)
  simpa only [h.at_zero,Pi.one_apply,map_one,mul_one,one_mul,Pi.mul_def,map_mul] using q

theorem Tangent.face (h : Tangent U A) :
    HasDerivAt (fun t => difference x i j (U t)) (curl x i j A) 0 :=
  (h.pair _ _).sub (h.pair _ _)

theorem Tangent.limit (h : Tangent U A) :
    Tendsto (fun t => (t:ℝ)⁻¹^2 * (Folding.face (U t) x i j)^2) (𝓝[≠] 0)
      (𝓝 (‖curl x i j A‖^2)) := by
  have p : difference x i j (U 0) = 0 := by rw [h.at_zero]; simp [difference]
  have q := ((h.face x i j).tendsto_slope_zero.norm.pow 2)
  simp only [p,zero_add,sub_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at q
  simpa only [Folding.face,dist_repr,difference] using q

end KSVacuum.Haar.Forest.Rect.Linearized
