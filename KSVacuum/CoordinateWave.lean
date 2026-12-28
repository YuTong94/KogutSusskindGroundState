import KSVacuum.ColorIdentity
import KSVacuum.GeneratorCalculus

/-!
# Differentiating a real linear coordinate of a link

The formula is in the uniform norm and hence also in L².
-/

noncomputable section
open Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical
open Haar
namespace Test

variable {N : ℕ} {hn : 0 < N} {i : Generator N} {f : Functions N}

def coord (e : Edge N) (a : ℍ) : Functions N where
  toFun U := (⟪a,reprQ (U e)⟫_ℝ : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    (continuous_const.inner (continuous_subtypeVal.comp (continuous_apply e)))

theorem coord_eval (e : Edge N) (a : ℍ) (U : Config N) :
    coord e a U = (⟪a,reprQ (U e)⟫_ℝ:ℂ) := rfl

theorem coord_neg (e : Edge N) (a : ℍ) : coord e (-a) = -coord e a := by
  ext1 U
  simp [coord_eval]

theorem translate_coord {e : Edge N} (h : edgeOf i = e) (hn : 0 < N) (a : ℍ) (t : ℝ) :
    translate hn i (coord e a) t =
      cos (t/2) • coord e a + sin (t/2) • coord e (turn i.2.2 a) := by
  ext1 U
  change (⟪a,reprQ (shift hn i t U e)⟫_ℝ:ℂ) = _
  rw [link_active hn i e h]
  have hw : reprQ (shift hn i π U e) = color i.2.2 * reprQ (U e) := by
    subst e
    simp [shift,rotate_active,axis_color]
  rw [hw,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    inner_left a _ (color _)]
  simp [coord_eval,turn,Complex.real_smul]

theorem coord_derivative (hn : 0 < N) (i : Generator N) (e : Edge N) (a : ℍ) :
    HasDerivAt (translate hn i (coord e a))
      (if edgeOf i = e then (1/2:ℝ) • coord e (turn i.2.2 a) else 0) 0 := by
  split
  next h =>
    have hd : HasDerivAt (fun t : ℝ => t/2) (1/2) 0 := (hasDerivAt_id' _).div_const _
    rw [funext (translate_coord h hn a)]
    convert (hd.cos.smul_const (coord e a)).add
      (hd.sin.smul_const (coord e (turn i.2.2 a))) using 1
    ext1 U
    simp
  next h =>
    have k : translate hn i (coord e a) = fun _ => coord e a := by
      ext1 t
      ext1 U
      change (⟪a,reprQ (shift hn i t U e)⟫_ℝ:ℂ) = _
      rw [link_inactive hn i e h]
      rfl
    rw [k]
    exact hasDerivAt_const _ _

theorem D_coord (hn : 0 < N) (i : Generator N) (e : Edge N) (a : ℍ) :
    D hn i (coord e a) =
      if edgeOf i = e then (1/2:ℝ) • coord e (turn i.2.2 a) else 0 :=
  (coord_derivative hn i e a).deriv

theorem D_smul (c : ℝ) (h : Reg hn i f) :
    D hn i (c • f) = c • D hn i f :=
  deriv_const_smul c h

theorem coord_smooth (hn : 0 < N) (e : Edge N) (a : ℍ) : Smooth hn (coord e a) := by
  refine ⟨fun i => (coord_derivative hn i e a).differentiableAt,?_⟩
  intro i
  rw [D_coord]
  split
  · have k : translate hn i ((1/2:ℝ) • coord e (turn i.2.2 a)) =
        (1/2:ℝ) • translate hn i (coord e (turn i.2.2 a)) := rfl
    unfold Reg
    rw [k]
    exact (coord_derivative hn i e (turn i.2.2 a)).differentiableAt.const_smul (1/2:ℝ)
  · simp [Reg]

theorem D_sq_coord (hn : 0 < N) (i : Generator N) (e : Edge N) (a : ℍ) :
    D hn i (D hn i (coord e a)) =
      if edgeOf i = e then (-1/4:ℝ) • coord e a else 0 := by
  rw [D_coord]
  split
  next h =>
    rw [D_smul _ ((coord_smooth hn e _).first i),D_coord,ite_eq_left h,turn_twice,coord_neg,
      smul_smul,smul_neg,← neg_smul]
    ext1 U
    norm_num
  next => simp [D]

end Test
end KSVacuum.Physical
