import ProximityPrize.SubmissionLower.TarTape90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX L seedEmbedding atX liftPoly)
open K1_14_2_4
variable {n : ℕ} {u : Type*} [Fintype u] {v:u→Fin n→L} {e m g : ℕ}

theorem pivot [Nonempty u] (h:Fintype.card u<2^192) 
    (d r:ℕ) (hm:2*r*(g+1)<m)
    (F:Fin (g+1)→u→ L[X]) (hf:∀k j,(fun a=>(F k a).coeff j)∈tspace v 1) :
    ∃ (e:ℕ) (w:Fin m→tspace v e), e<192 ∧ w≠0 ∧
      ∀k a j, d≤j→ j<d+r → (tape w a * F k a).coeff j=0 := by
  obtain ⟨e,he,hgr⟩:=tspace_growth v h
  let D := LinearMap.pi (fun i:Fin (g+1)×Fin r =>
    tapeMap (e:=e) (m:=m) (F i.1) (hf i.1) (d+i.2.val))
  have pos : 0 < finrank L (tspace v e) := by
    have em : (1:u→L) ∈ tspace v e := tspace_mem.mpr ⟨1,by simp,fun _ =>map_one _⟩
    letI : Nontrivial (tspace v e) := ⟨⟨⟨1,em⟩,0,fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hn : ¬Function.Injective D := by
    intro hi
    have hi' := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hi'
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,
      smul_eq_mul] at hi'
    have h' := (hi'.trans (Nat.mul_le_mul_left ((g+1)*r) hgr))
    nlinarith only [h', Nat.mul_lt_mul_of_pos_right hm pos]
  have hk : LinearMap.ker D≠⊥ := mt (LinearMap.ker_eq_bot.mp) hn
  obtain ⟨w,hw,wn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨e,w,he,wn,?_⟩
  intro k a j j0 j1
  let i:Fin (g+1)×Fin r := (k,⟨j-d,by omega⟩)
  have heq := congrFun (congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hw) i)) a
  change (tape w a*F k a).coeff (d+(j-d))=0 at heq
  rwa [Nat.add_sub_of_le j0] at heq

end Band78A1.Chart90
end

