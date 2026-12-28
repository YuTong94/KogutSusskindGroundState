import KSVacuum.PlaneGradient

/-!
# Complexifying the two real spatial maps for arbitrary time frequency
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

abbrev CPlane (N : ℕ) := ZMod N → ZMod N → ℂ

def realPart (u : CPlane N) : Plane N := fun i j => (u i j).re
def imaginary (u : CPlane N) : Plane N := fun i j => (u i j).im

theorem real_smul (a : ℂ) (u : CPlane N) :
    realPart (a • u) = a.re • realPart u - a.im • imaginary u := by
  ext
  simp [realPart,imaginary,Complex.mul_re]

theorem imaginary_smul (a : ℂ) (u : CPlane N) :
    imaginary (a • u) = a.re • imaginary u + a.im • realPart u := by
  ext
  simp [realPart,imaginary,Complex.mul_im]

def complexify (P : Plane N →ₗ[ℝ] Plane m) : CPlane N →ₗ[ℂ] CPlane m where
  toFun u i j := ⟨P (realPart u) i j,P (imaginary u) i j⟩
  map_add' u v := by
    change (fun i j => Complex.mk (P (realPart u + realPart v) i j)
      (P (imaginary u + imaginary v) i j)) = _
    rw [map_add,map_add]
    rfl
  map_smul' a u := by
    rw [real_smul,imaginary_smul,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
    rfl

@[simp] theorem re_complexify (P : Plane N →ₗ[ℝ] Plane m) (u : CPlane N) :
    realPart (complexify P u) = P (realPart u) := rfl

@[simp] theorem im_complexify (P : Plane N →ₗ[ℝ] Plane m) (u : CPlane N) :
    imaginary (complexify P u) = P (imaginary u) := rfl

theorem parts {u v : CPlane N} (a : realPart u = realPart v)
    (b : imaginary u = imaginary v) : u = v := by
  funext i j
  exact Complex.ext (congrFun (congrFun a i) j) (congrFun (congrFun b i) j)

def cdx (k : ℕ) (u : CPlane N) : CPlane N := fun i j => k * (u (i+1) j - u i j)
def cdy (k : ℕ) (u : CPlane N) : CPlane N := fun i j => k * (u i (j+1) - u i j)

@[simp] theorem re_cdx (k : ℕ) (u : CPlane N) : realPart (cdx k u) = dx k (realPart u) := by
  ext; simp [realPart,cdx,dx,diff]
@[simp] theorem re_cdy (k : ℕ) (u : CPlane N) : realPart (cdy k u) = dy k (realPart u) := by
  ext; simp [realPart,cdy,dy,diff]
@[simp] theorem im_cdx (k : ℕ) (u : CPlane N) : imaginary (cdx k u) = dx k (imaginary u) := by
  ext; simp [imaginary,cdx,dx,diff]
@[simp] theorem im_cdy (k : ℕ) (u : CPlane N) : imaginary (cdy k u) = dy k (imaginary u) := by
  ext; simp [imaginary,cdy,dy,diff]

end KSVacuum.Uneven
