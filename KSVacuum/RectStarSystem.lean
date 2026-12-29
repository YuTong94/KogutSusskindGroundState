import KSVacuum.RectStarTangent

/-!
# One analytic six-link system per pitch, with all remaining paths as parameters
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

open Atlas QuotientVolume.Star
variable {k : ℕ}

abbrev Angles := Fin 3 → Six
abbrev Coeff (k : ℕ) := Fin 6 → Sample k → Q

def column (j : Fin 6) : Angles →L[ℝ] Color :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Six) i)

theorem column_apply (Y : Angles) (j : Fin 6) (i : Fin 3) : column j Y i = Y i j := rfl

variable (C : Coeff k) (Y : Angles) (j : Fin 6) (z : Sample k)

def input := chosen (ports j) z
def contribution := exp (embed (column (input j z) Y)) * C j z
def mean := avg (contribution C Y j)
def equation : Angles := fun i j => localLog (mean C Y j) i

theorem mean_flat (hk : 0 < k) : mean (1 : Coeff k) 0 j = 1 := by
  have : NeZero k := ⟨hk.ne'⟩
  unfold mean contribution
  simp only [map_zero,exp_zero,Pi.one_apply,mul_one,avg_const]

theorem zero_flat (hk : 0 < k) : equation (1 : Coeff k) 0 = 0 := by
  funext i j
  simp [equation,mean_flat j hk]

theorem contribution_smooth : ContDiff ℝ ω
    (fun x : Coeff k × Angles => contribution x.1 x.2 j z) := by
  have e : ContDiff ℝ ω (exp : Q → Q) :=
    contDiff_iff_contDiffAt.mpr fun _ => (exp_analytic _).contDiffAt
  have h : ContDiff ℝ ω (fun x : Coeff k × Angles => x.1 j z) := by fun_prop
  exact (e.comp (embed.contDiff.comp ((column (input j z)).contDiff.comp contDiff_snd))).mul h

theorem mean_smooth : ContDiff ℝ ω (fun x : Coeff k × Angles => mean x.1 x.2 j) := by
  have h := ContDiff.sum (s := Finset.univ) (𝕜 := ℝ)
    (f := fun (z : Sample k) (x : Coeff k × Angles) => contribution x.1 x.2 j z)
    (fun z _ => contribution_smooth j z)
  exact (contDiff_const (c := (Fintype.card (Sample k):ℝ)⁻¹)).smul h

theorem system_smooth (hk : 0 < k) :
    ContDiffAt ℝ ω (Function.uncurry (equation (k := k))) (1,0) := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have a : ContDiffAt ℝ ω localLog (mean (1 : Coeff k) 0 j) := by
    rw [mean_flat j hk]
    exact log_smooth
  have e := a.comp (f := fun x : Coeff k × Angles => mean x.1 x.2 j) (1,0)
    (mean_smooth j).contDiffAt
  exact contDiffAt_pi.mp e i

end KSVacuum.Haar.Forest.Rect.StarBlock
