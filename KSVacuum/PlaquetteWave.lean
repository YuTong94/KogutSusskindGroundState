import KSVacuum.LinkSpin

/-!
# A nonzero gauge-invariant trial on one elementary plaquette
-/

noncomputable section
open Real MeasureTheory
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Axis

variable {N : ℕ} (hn : 0 < N)

def south : Edge N := (lattice hn 0,x)
def east : Edge N := (lattice hn (move 0 x 1),y)
def west : Edge N := (lattice hn 0,y)
def north : Edge N := (lattice hn (move 0 y 1),x)

def boundary : Finset (Edge N) := {south hn,east hn,west hn,north hn}

theorem right_ne (h : 2 ≤ N) : lattice hn 0 ≠ lattice hn (move 0 x 1) := by
  intro e
  have he := congrArg (fun p : Sites N => ((p.1.val):ℤ)) e
  simp [lattice,move,residue_cast,Int.emod_eq_of_lt (by norm_num : (0:ℤ) ≤ 1)
    (by omega : (1:ℤ) < N)] at he

theorem top_ne (h : 2 ≤ N) : lattice hn 0 ≠ lattice hn (move 0 y 1) := by
  intro e
  have he := congrArg (fun p : Sites N => ((p.2.val):ℤ)) e
  simp [lattice,move,residue_cast,Int.emod_eq_of_lt (by norm_num : (0:ℤ) ≤ 1)
    (by omega : (1:ℤ) < N)] at he

theorem boundary_card (h : 2 ≤ N) : (boundary hn).card = 4 := by
  simp [boundary,south,east,west,north,right_ne hn h,(right_ne hn h).symm,top_ne hn h]

theorem plaquette_word (U : Config N) :
    plaquette (field hn U) 0 = (reprQ (U (south hn))*reprQ (U (east hn))) *
      star (reprQ (U (west hn))*reprQ (U (north hn))) := rfl

def face : C(Config N,ℂ) where
  toFun U := ((plaquette (field hn U) 0).re:ℂ)
  continuous_toFun := by
    have e (i : Edge N) : Continuous fun U : Config N => reprQ (U i) :=
      continuous_subtypeVal.comp (continuous_apply i)
    exact Complex.continuous_ofReal.comp (Quaternion.continuous_re.comp
      (((e (south hn)).mul (e (east hn))).mul (((e (west hn)).mul (e (north hn))).star)))

theorem face_identity : face hn 1 = 1 := by
  change ((plaquette (field hn 1) 0).re:ℂ) = 1
  simp [plaquette_word]

theorem face_nonzero : wave N (face hn) ≠ 0 := by
  intro h
  have e := wave_injective N (h.trans (wave N).map_zero.symm)
  have k := DFunLike.congr_fun e 1
  rw [face_identity] at k
  exact one_ne_zero k

theorem face_fixed : wave N (face hn) ∈ invariant hn := by
  apply wave_fixed
  intro g U
  have k := trace_distance (plaquette_unitary (unitary hn (transform hn g U)) 0)
  have e := trace_distance (plaquette_unitary (unitary hn U) 0)
  rw [transform_field,plaquette_gauge (isFrame hn g),twist_dist_one (isFrame hn g)] at k
  change ((plaquette (field hn (transform hn g U)) 0).re:ℂ) = ((plaquette (field hn U) 0).re:ℂ)
  rw [transform_field,plaquette_gauge (isFrame hn g)]
  apply congrArg Complex.ofReal
  unfold fundTrace at k e
  linarith

theorem face_stationary (i : Generator N) (h : edgeOf i ∉ boundary hn) :
    orbit hn i (wave N (face hn)) = fun _ => wave N (face hn) := by
  apply orbit_stationary
  intro t U
  have e (j : Edge N) (hj : j ∈ boundary hn) :
      reprQ (shift hn i t U j) = reprQ (U j) :=
    link_inactive hn i j (fun he => h (he.symm ▸ hj)) t U
  change ((plaquette (field hn (shift hn i t U)) 0).re:ℂ) = ((plaquette (field hn U) 0).re:ℂ)
  rw [plaquette_word,plaquette_word,e _ (by simp [boundary]),e _ (by simp [boundary]),
    e _ (by simp [boundary]),e _ (by simp [boundary])]

end KSVacuum.Physical
