import KSVacuum.CoverKernelReflectAcross
import KSVacuum.CoverKernelReflectThread
import KSVacuum.CoverKernelReflectViews

/-!
# Sampling transverse fields commutes with either spatial cut
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M R T : ℕ} (k : ℕ)

def eastAcross (M R T k : ℕ) : Across M R M T where
  layer A e := match e with
    | ((y,t),.x) => A ((y,↑(t.val*k)),.x)
    | ((y,t),.y) => strand (fun r => A ((y,r),.y)) (↑(t.val*k)) k
  frame g v := g (v.1,↑(v.2.val*k))
  layer_meas := by
    apply measurable_pi_iff.mpr
    rintro ⟨⟨y,t⟩,i⟩
    cases i
    · exact measurable_pi_apply _
    exact (strand_measurable k _).comp
      (measurable_pi_iff.mpr fun r => measurable_pi_apply ((y,r),Axis.y))
  frame_meas := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  inv _ := rfl

def northAcross (N R T k : ℕ) : Across R N T N where
  layer A e := match e with
    | ((t,x),.x) => strand (fun r => A ((r,x),.x)) (↑(t.val*k)) k
    | ((t,x),.y) => A ((↑(t.val*k),x),.y)
  frame g v := g (↑(v.1.val*k),v.2)
  layer_meas := by
    apply measurable_pi_iff.mpr
    rintro ⟨⟨t,x⟩,i⟩
    cases i
    · exact (strand_measurable k _).comp
        (measurable_pi_iff.mpr fun r => measurable_pi_apply ((r,x),Axis.x))
    exact measurable_pi_apply _
  frame_meas := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  inv _ := rfl

variable (U : Edge N M R → GroupQ)

theorem east_matches :
    (eastAcross M R T k).Matches (eastView U) (eastView (thin T k U)) := by
  constructor
  · intro x
    funext e
    rcases e with ⟨⟨y,t⟩,i⟩
    cases i
    · exact congrFun (thin_plane k U t) ((x,y),Axis.y)
    exact thin_normal k U t (x,y)
  intro x
  funext v
  exact congrFun (thin_plane k U v.2) ((x,v.1),Axis.x)

theorem north_matches :
    (northAcross N R T k).Matches (northView U) (northView (thin T k U)) := by
  constructor
  · intro y
    funext e
    rcases e with ⟨⟨t,x⟩,i⟩
    cases i
    · exact thin_normal k U t (x,y)
    exact congrFun (thin_plane k U t) ((x,y),Axis.x)
  intro y
  funext v
  exact congrFun (thin_plane k U v.1) ((v.2,y),Axis.y)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
