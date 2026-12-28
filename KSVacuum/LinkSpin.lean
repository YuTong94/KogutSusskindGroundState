import KSVacuum.HalfSpin

/-!
# Spin-1/2 rotation law for each link
-/

noncomputable section
open Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar

variable {N : ℕ} (hn : 0 < N)

def edgeOf (i : Generator N) : Edge N := (i.2.1,i.1)

def axisOf (i : Generator N) : ℍ :=
  angularField hn (Pi.single i 1) (liftSite (edgeOf i).1) (edgeOf i).2

theorem axis_norm (i : Generator N) : ‖axisOf hn i‖ = 1 := by
  obtain ⟨a,v,k⟩ := i
  have h : ‖axisOf hn (a,v,k)‖^2 = 1 := by
    rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
    fin_cases k <;> simp [axisOf,angularField,edgeOf,liftSite,residue_nat]
  nlinarith [norm_nonneg (axisOf hn (a,v,k))]

theorem rotate_active (i : Generator N) (t : ℝ) :
    reprQ (rotation hn i t (edgeOf i)) =
      cos (t/2) • (1:ℍ) + sin (t/2) • axisOf hn i :=
  exp_half (a := axisOf hn i) rfl (axis_norm hn i) t

theorem rotate_inactive (i : Generator N) (e : Edge N) (h : edgeOf i ≠ e) (t : ℝ) :
    reprQ (rotation hn i t e) = 1 := by
  have k (c : Fin 3) : (e.2,e.1,c) ≠ i := by
    intro he
    apply h
    rw [← he]
    rfl
  have a : angularField hn (Pi.single i 1) (liftSite e.1) e.2 = 0 := by
    ext <;> simp [angularField,liftSite,residue_nat,Pi.single_eq_of_ne (k _)]
  change expLinks (angularField hn (Pi.single i 1)) t (liftSite e.1) e.2 = 1
  simp [expLinks,a]

theorem link_active (i : Generator N) (e : Edge N) (h : edgeOf i = e) (t : ℝ) (U : Config N) :
    reprQ (shift hn i t U e) =
      cos (t/2) • reprQ (U e) + sin (t/2) • reprQ (shift hn i π U e) := by
  subst e
  simp only [shift,Pi.mul_apply,map_mul,rotate_active,Real.cos_pi_div_two,
    Real.sin_pi_div_two,zero_smul,one_smul,zero_add,add_mul,smul_mul_assoc,one_mul]

theorem link_inactive (i : Generator N) (e : Edge N) (h : edgeOf i ≠ e) (t : ℝ) (U : Config N) :
    reprQ (shift hn i t U e) = reprQ (U e) := by
  rw [shift,Pi.mul_apply,map_mul,rotate_inactive hn i e h,one_mul]

theorem edge_count (s : Finset (Edge N)) :
    (Finset.univ.filter fun i => edgeOf i ∈ s).card = s.card*3 := by
  let equiv : Generator N ≃ Edge N × Fin 3 :=
    ⟨fun i => (edgeOf i,i.2.2),fun p => (p.1.2,p.1.1,p.2),fun _ => rfl,fun _ => rfl⟩
  have h : (Finset.univ.filter fun i => edgeOf i ∈ s).map equiv.toEmbedding =
      s ×ˢ (Finset.univ : Finset (Fin 3)) := by
    ext p
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
      Equiv.toEmbedding_apply,Finset.mem_product,and_true]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · exact fun hp => ⟨equiv.symm p,hp,equiv.apply_symm_apply p⟩
  simpa using congrArg Finset.card h

end KSVacuum.Physical
