import KSVacuum.CoverKernelFineLayout

/-!
# Reading the complete terminal bond array after coarsening
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical
variable {N T n l L M : ℕ} [NeZero N] [NeZero T]

def report (u : N = n) (w : T = l) :
    (Rect.Edge N N T → GroupQ) ≃ᵐ Terminal n l := by
  subst n l
  exact (latticeBonds N T).symm

theorem report_law (u : N = n) (w : T = l) :
    MeasurePreserving (report u w) (product probability (Rect.Edge N N T))
      (product probability (Bond n l)) := by
  subst n l
  exact latticeBonds_law.symm (latticeBonds N T)

theorem report_spatial (u : N = n) (w : T = l) (p : 0 < n)
    (U : Rect.Edge N N T → GroupQ) (t : Fin l) :
    Terminal.spatial p (report u w U) t = read U t.val := by
  subst n l
  exact spatial_bonds p U t

theorem report_box (u : N = n) (w : T = l) (x : ℝ)
    (U : Rect.Edge N N T → GroupQ) :
    report u w U ∈ box (Bond n l) x ↔ U ∈ box (Rect.Edge N N T) x := by
  subst n l
  have p (i : Rect.Edge N N T) : report rfl rfl U (bonds N T i) = U i :=
    congrFun ((latticeBonds N T).apply_symm_apply U) i
  constructor
  · intro h i _
    rw [← p i]
    exact h (bonds N T i) (Set.mem_univ _)
  intro h i _
  obtain ⟨j,rfl⟩ := (bonds N T).surjective i
  rw [p]
  exact h j (Set.mem_univ _)

def gauges (U : Terminal n l) : Paths (Gauge n) l := fun t v => U (t,v,none)

theorem gauges_measurable : Measurable (gauges (n := n) (l := l)) := by
  unfold gauges
  fun_prop

omit [NeZero N] [NeZero T] in
theorem last_of_planes (hn : 0 < N) (p : Plan N M) (Z : Paths (Config N) l)
    (U : Terminal L l) (hL : 0 < L)
    (s : ∀ t, Terminal.spatial hL U t = p.atSize (field hn (Z t)) L) :
    Terminal.last hn p Z (gauges U) = U := by
  funext e
  rcases e with ⟨i,v,_|a⟩
  · rfl
  apply Subtype.ext
  have h := congrFun (congrFun (s i) (liftSite v)) a
  rw [Terminal.spatial,field,lattice_at] at h
  exact h.symm

end KSVacuum.Haar.Forest.Rect.Slices
