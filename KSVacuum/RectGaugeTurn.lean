import KSVacuum.RectTreeSmooth
import KSVacuum.ExponentialDensityRadial

/-!
# The adjoint action on the three real half-angle coordinates
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas ExponentialDensity Finset
variable (h : GroupQ) (x y : Color) (i : Fin 3)

theorem adj_real (q : ℍ) : (adj h q).re = q.re := by
  have t (a b : ℍ) : (a*b).re = (b*a).re := by
    rw [Quaternion.re_mul,Quaternion.re_mul]
    ring
  rw [adj,t,← mul_assoc,inv_mul_cancel₀ (unit_ne _),one_mul]

theorem from_imaginary (q : ℍ) (e : q.re = 0) :
    embed (fun i => tangentCoord i q) = q := by
  rw [embed_apply]
  ext <;> simp [Fin.sum_univ_three,tangentCoord,gen,axisQ,Quaternion.inner_def,e] <;> ring

theorem embed_injective : Function.Injective embed := by
  intro x y e
  funext i
  rw [← embed_coord x i,e,embed_coord]

def turn (h : GroupQ) : Color →L[ℝ] Color :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
    toFun := fun x i => tangentCoord i (adj h (embed x))
    map_add' := by
      intro a b
      funext i
      simp only [map_add,adj,mul_add,add_mul,tangentCoord,inner_add_right,Pi.add_apply]
    map_smul' := by
      intro r a
      funext i
      simp only [map_smul,adj,mul_smul_comm,smul_mul_assoc,tangentCoord,real_inner_smul_right,
        Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }

theorem turn_embed : embed (turn h x) = adj h (embed x) :=
  from_imaginary _ (by rw [adj_real,embed_re])

theorem turn_mass : ∑ i, (turn h x i)^2 = ∑ i, (x i)^2 := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three,half_square,half_square,half,half,turn_embed,adj_norm]

theorem turn_rotate : rotate (turn h x) = h * rotate x * h⁻¹ := by
  apply Subtype.ext
  change (rotate (turn h x) : ℍ) = reprQ (h * rotate x * h⁻¹)
  rw [TreeChart.adjoint]
  change _ = adj h (rotate x : ℍ)
  rw [rotate_explicit,rotate_explicit,c,s,c,s,half,half,turn_embed,adj_norm]
  simp only [adj,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,
    mul_inv_cancel₀ (unit_ne _)]

end KSVacuum.Haar.Forest.Rect.Mesh
