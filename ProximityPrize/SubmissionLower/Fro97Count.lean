import ProximityPrize.SubmissionLower.Fro95Chart
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Fro97
open Finset
noncomputable section

def slope (n:ℕ) : Finset (Σ _:ℕ,ℕ):=
  (range n).sigma fun a=>range (n-a)

def tri (n:ℕ):=n*(n+1)/2

theorem slopem (n a b:ℕ) : (⟨a,b⟩:Σ _:ℕ,ℕ)∈slope n ↔ a+b<n:=by
  simp only [slope,mem_sigma,mem_range]
  omega

theorem slope_card (n:ℕ) : (slope n).card=tri n:=by
  simp only [slope,card_sigma,card_range]
  have h:2*(∑ i∈range n,(n-i))=n*(n+1):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      rw [mul_add,ih]
      ring
  unfold tri
  omega

def square (t:ℕ):Finset (Σ _:ℕ,ℕ):=
  (range t).sigma fun _=>range t

def tip (t n:ℕ):Finset (Σ _:ℕ,ℕ):=
  (square t).filter fun z=>n≤z.1+z.2

def tipCard (t n:ℕ):ℕ:=
  if n≤t then t*t-tri n else tri (2*t-1-n)

theorem tip_mem (t n a b:ℕ) :
    (⟨a,b⟩:Σ _:ℕ,ℕ)∈tip t n ↔ a<t ∧ b<t ∧ n≤a+b:=by
  simp only [tip,mem_filter,square,mem_sigma,mem_range,and_assoc]

theorem tip_card (t n:ℕ) : (tip t n).card≤tipCard t n:=by
  unfold tipCard
  split
  next h=>
    have h1:tip t n=square t \ slope n:=by
      ext ⟨a,b⟩
      rw [tip_mem,mem_sdiff,slopem]
      simp only [square,mem_sigma,mem_range]
      omega
    have h2:slope n⊆square t:=by
      rintro ⟨a,b⟩ ha
      rw [slopem] at ha
      simp only [square,mem_sigma,mem_range]
      omega
    rw [h1,card_sdiff_of_subset h2,slope_card]
    simp [square]
  next h=>
    rw [←slope_card]
    apply card_le_card_of_injOn (fun z=>(⟨t-1-z.1,t-1-z.2⟩:Σ _:ℕ,ℕ))
    · rintro ⟨a,b⟩ ha
      have hh:=(tip_mem _ _ a b).mp ha
      exact (slopem _ _ _).mpr (by dsimp;omega)
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc hq
      have h1:=(tip_mem _ _ a b).mp ha
      have h2:=(tip_mem _ _ c d).mp hc
      have u:=congrArg (fun z:Σ _:ℕ,ℕ=>z.1) hq
      have v:=congrArg (fun z:Σ _:ℕ,ℕ=>z.2) hq
      dsimp at u v
      rw [show a=c by omega,show b=d by omega]
end
end Fro97



