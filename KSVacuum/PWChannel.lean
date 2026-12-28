import KSVacuum.PWTrace

/-!
# Collecting plaquette factors on each distinct edge, including repeated edges
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor Test Quadrature.Hopf Axis
variable {N n : ℕ} {hn : 0 < N}

def oneTerm : Term := ⟨1,0,0,0,0,0⟩

def coordinate (i : Fin 4) : Term :=
  ⟨1,0,if i = 0 then 1 else 0,if i = 1 then 1 else 0,
    if i = 2 then 1 else 0,if i = 3 then 1 else 0⟩

theorem coord_val (i : Fin 4) (q : GroupQ) : (coordinate i).val q = component i q := by
  fin_cases i <;> simp [coordinate,Term.val,component,frame4,Quaternion.inner_def,a,b,c,d]

theorem one_val (q : GroupQ) : oneTerm.val q = 1 := by simp [oneTerm,Term.val]

def pick (l e : Edge N) (i : Fin 4) := if l = e then coordinate i else oneTerm

theorem pick_small (l e : Edge N) (i : Fin 4) : (pick l e i).Small 1 := by
  unfold pick
  split
  · fin_cases i <;> decide
  · decide

theorem pick_prod (l : Edge N) (i : Fin 4) (U : Config N) :
    ∏ e, (pick l e i).val (U e) = (component i (U l):ℂ) := by
  rw [prod_eq_single_of_mem l (mem_univ _) (fun e _ he => by
    rw [pick,ite_eq_right (Ne.symm he),one_val])]
  rw [pick,ite_eq_left rfl,coord_val]

def wordLinks (hn : 0 < N) (v : Sites N) : Four (Edge N) :=
  let z := liftSite v
  ((lattice hn z,x),(lattice hn (move z x 1),y),
    (lattice hn z,y),(lattice hn (move z y 1),x))

def channelTerm (l : Four (Edge N)) (i : Channel) (e : Edge N) : Term :=
  (((pick l.1 e i.1).times (pick l.2.1 e i.2.1)).times
    (pick l.2.2.1 e i.2.2.1)).times (pick l.2.2.2 e i.2.2.2)

theorem channel_small (l : Four (Edge N)) (i : Channel) (e : Edge N) :
    (channelTerm l i e).Small 4 :=
  (((pick_small _ _ _).times (pick_small _ _ _)).times (pick_small _ _ _)).times (pick_small _ _ _)

theorem channel_prod (l : Four (Edge N)) (i : Channel) (U : Config N) :
    ∏ e, (channelTerm l i e).val (U e) =
      (onFour (U l.1) (U l.2.1) (U l.2.2.1) (U l.2.2.2) i:ℂ) := by
  simp only [channelTerm,Term.times_val,prod_mul_distrib,pick_prod,onFour,Complex.ofReal_mul]

theorem channel_out (v : Sites N) (i : Channel) {e : Edge N} (h : e ∉ sides hn v) :
    channelTerm (wordLinks hn v) i e = oneTerm := by
  simp only [sides,mem_insert,mem_singleton,not_or] at h
  obtain ⟨a,b,c,d⟩ := h
  simp only [wordLinks,channelTerm,pick,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,↓reduceIte]
  rfl

end KSVacuum.Physical.PW
