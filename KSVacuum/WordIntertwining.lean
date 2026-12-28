import KSVacuum.WordSymmetry

/-!
# Intertwining on each word

The discrepancy is a combination of shorter words. Pairing with the
images of those words, symmetry transfers the Casimir to the side
where the induction hypothesis applies.
-/

noncomputable section
open Module Finset
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Poly.PreservesWords
open Haar Test

variable {N : ℕ} {U : Hilbert N →ₗᵢ[ℂ] Hilbert N} (a : PreservesWords U) (hn : 0 < N)
include a

theorem discrepancy {v w : Word N} (d : degree w = degree v)
    (e : U (wave N (word v)) = wave N (word w)) :
    wave N (laplace hn (word w)) - U (wave N (laplace hn (word v))) ∈ short N v.length := by
  have l : w.length = v.length := by rw [length_eq,d,← length_eq]
  have h : value w = value v := by unfold value; rw [d]
  have f := lower_short hn w
  have g := a.short_map (lower_short hn v)
  rw [l,h] at f
  rw [map_sub,map_smul,e] at g
  simpa only [sub_sub_sub_cancel_right] using (short N v.length).sub_mem f g

theorem intertwine (v w : Word N) (d : degree w = degree v)
    (e : U (wave N (word v)) = wave N (word w)) :
    U (wave N (laplace hn (word v))) = wave N (laplace hn (word w)) := by
  induction v using WellFounded.induction (measure (fun u : Word N => u.length)).wf
      generalizing w with
  | h v ih =>
    let z := wave N (laplace hn (word w)) - U (wave N (laplace hn (word v)))
    have r : ∀ p ∈ short N v.length, ⟪U p,z⟫_ℂ = 0 := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u,h,rfl⟩ := hy
        obtain ⟨u',d',e'⟩ := a.image u
        have k := ih u h u' d' e'
        unfold z
        rw [inner_sub_right,U.inner_map_map,e',word_symmetry,← k,← e,U.inner_map_map,
          word_symmetry,sub_self]
      | zero => rw [map_zero,inner_zero_left]
      | add x y _ _ hx hy => rw [map_add,inner_add_left,hx,hy,add_zero]
      | smul c y _ hy => rw [map_smul,inner_smul_left,hy,mul_zero]
    obtain ⟨p,hp,k⟩ := a.onto (a.discrepancy hn d e)
    have h := r p hp
    rw [k] at h
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h)).symm

theorem electric_word (v v' : States hn .full) (e : U v.val = v'.val)
    (w w' : Word N) (d : degree w' = degree w) (l : U (wave N (word w)) = wave N (word w')) :
    electric v' (basisWord hn w') = electric v (basisWord hn w) := by
  rw [word_pair,word_pair,← a.intertwine hn w w' d l,← e,U.inner_map_map]

theorem electric_band {n : ℕ} {v v' u u' : States hn .full} (e : U v.val = v'.val)
    (h : u.val ∈ space N n) (k : U u.val = u'.val) : electric v' u' = electric v u := by
  obtain ⟨f,hf,he⟩ := h
  change wave N f = _ at he
  induction hf using Submodule.span_induction generalizing u u' with
  | mem y hy =>
    obtain ⟨w,_,rfl⟩ := hy
    obtain ⟨w',d,l⟩ := a.image w
    have e₁ : u = basisWord hn w := Subtype.ext he.symm
    have e₂ : u' = basisWord hn w' := Subtype.ext (k.symm.trans ((congrArg U he.symm).trans l))
    rw [e₁,e₂]
    exact a.electric_word hn v v' e w w' d l
  | zero =>
    have h₁ : u = 0 := Subtype.ext (he.symm.trans (map_zero _))
    have h₂ : u' = 0 := by apply Subtype.ext; rw [← k,h₁,Submodule.coe_zero,map_zero]
    rw [h₁,h₂,electric_zero,electric_zero]
  | add f g hf hg ih ih' =>
    let z := encode hn n ⟨_,of_cut hf⟩
    let z' := encode hn n ⟨_,a.stable (of_cut hf)⟩
    let y := encode hn n ⟨_,of_cut hg⟩
    let y' := encode hn n ⟨_,a.stable (of_cut hg)⟩
    have r : u = z+y := Subtype.ext (he.symm.trans (map_add _ _ _))
    have s : u' = z'+y' := by apply Subtype.ext; rw [← k,r,Submodule.coe_add,map_add]; rfl
    rw [r,s,electric_add,electric_add,ih (u := z) (u' := z') rfl rfl,
      ih' (u := y) (u' := y') rfl rfl]
  | smul c f hf ih =>
    let z := encode hn n ⟨_,of_cut hf⟩
    let z' := encode hn n ⟨_,a.stable (of_cut hf)⟩
    have r : u = c • z := Subtype.ext (he.symm.trans (map_smul _ _ _))
    have s : u' = c • z' := by
      apply Subtype.ext
      rw [← k,r,Submodule.coe_smul_of_tower,map_smul]
      rfl
    rw [r,s,electric_smul,electric_smul,ih (u := z) (u' := z') rfl rfl]

end KSVacuum.Physical.Poly.PreservesWords
