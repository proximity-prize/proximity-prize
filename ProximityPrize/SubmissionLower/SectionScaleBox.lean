import ProximityPrize.SubmissionLower.JoinBound20
import Mathlib.Tactic.Linarith
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
noncomputable section
namespace baw.baA
open Finset MvPolynomial Module
open scoped Classical
private theorem tTC{z m k x t N:ℕ}
  (hz:z≤x-k*m+t)(ht:k*m≤x)
  (hn:x+t≤N)(hm:N≤672*m):
  (z:ℚ)≤(1-(k:ℚ)/672)*N:=by
 have hi:(z:ℚ)≤ ↑(x-k*m+t):=by exact_mod_cast hz
 rw[Nat.cast_add,Nat.cast_sub ht,Nat.cast_mul] at hi
 have hj:(x:ℚ)+t≤N:=by exact_mod_cast hn
 have hk:(k:ℚ)*N≤k*(672*(m:ℚ)):=by exact_mod_cast Nat.mul_le_mul_left k hm
 linarith only[hi,hj,hk]
variable{σ τ ι κ ν K:Type} [Field K]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{k:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}{g:MvPolynomial σ K}
private theorem tTE{p:MvPolynomial σ K}(hp:p≠0)
  (hg:g≠0){u:(σ →₀ ℕ)→ℕ}(hu:∀a b,u (a+b)=u a+u b):
  wt u (g^k*p)=k*wt u g+wt u p:=by
 rw[←f2E hu hg]
 exact bcA _ hu (pow_ne_zero _ hg) hp
private theorem tTD[Fintype σ](hg:g≠0)
  (hj:wt (fsQ E) g=131)(hi:wt (fsP E) g=43)
  (hv:V≤ba8 E K 88021 28892 A)(k:ℕ):
  aqm V (g^k)≤ba8 E K (88021-k*131) (28892-k*43)
    (fun i=>A i-k*wt (fsT E i) g) ∧
   (k=672→aqm V (g^k)= ⊥):=by
 have step (p:MvPolynomial σ K) (hp:p∈aqm V (g^k)) (hn:p≠0):
   k*131+wt (fsQ E) p≤88021∧k*43+wt (fsP E) p≤28892 ∧
    ∀i,k*wt (fsT E i) g+wt (fsT E i) p≤A i:=by
  have hu:g^k*p∈ba8 E K 88021 28892 A:=hv hp
  rw[ba9] at hu
  simp only[tTE hn hg (bcs E),tTE hn hg (bcr E),
   tTE hn hg (fy8 E _),hj,hi] at hu
  exact hu
 constructor
 · intro p hp
   by_cases hn:p=0
   · rw[hn];exact Submodule.zero_mem _
   obtain⟨hu,hv',hs⟩:=step p hp hn
   refine(ba9 E).mpr ⟨by omega,by omega,fun i=> ?_⟩
   have:=hs i
   omega
 · intro hk
   apply bot_unique
   intro p hp
   rw[Submodule.mem_bot]
   by_contra hn
   have hu:=(step p hp hn).1
   omega
variable[Fintype τ][Fintype κ][Fintype ν][Fintype ι]
theorem Aligned.rpN(h:Aligned E F e j)
  (hlim:∀i,A i+1=3120000∨A i+1=276800)
  (hg:g≠0)(hj:wt (fsQ E) g=131)(hi:wt (fsP E) g=43)
  (hs:∀i,wt (fsT E (j (.inl i))) g =
   if A (j (.inl i))+1=3120000 then 4643 else 412)
  (hv:V≤ba8 E K 88021 28892 A)(hk:k≤672):
  aqm V (g^k)≤ba8 E K 88021 28892 A ∧
  (k=672→aqm V (g^k)= ⊥) ∧
  ∀f∈enlarge (fyZ (Param K ν) (dIt e K) (aqm V (g^k))),
   (wt (fsQ F) f:ℚ)≤(1-(k:ℚ)/672)*88024 ∧
   (wt (fsP F) f:ℚ)≤(1-(k:ℚ)/672)*28896 ∧
   ∀i,(wt (fsT F i) f:ℚ)≤(1-(k:ℚ)/672)*((adu j A i:ℚ)+1):=by
 letI:=Fintype.ofEquiv (τ ⊕ ν) e
 obtain⟨hv',hz⟩:=tTD hg hj hi hv k
 refine⟨hv'.trans (hJf E (Nat.sub_le _ _) (Nat.sub_le _ _)
  (fun _=>Nat.sub_le _ _)),hz, ?_⟩
 intro f hf
 by_cases he:k=672
 · rw[hz he] at hf
   have hb:enlarge (⊥ : Submodule (Param K ν) (MvPolynomial τ (Param K ν)))≤ ⊥ := by
    apply fyN
    intro p hp u hu
    rw[Submodule.mem_bot] at hp
    simp[hp]
   simp[fyZ] at hf
   have hf0:=hb hf
   rw[Submodule.mem_bot] at hf0
   norm_num[hf0,he,wt]
 let B:=fun i=>A i-k*wt (fsT E i) g
 have hb:enlarge (fyZ (Param K ν) (dIt e K) (aqm V (g^k))) ≤
   ba8 F (Param K ν) (88021-k*131+3) (28892-k*43+3)
    (fun i=>adu j B i+1):=
  fyB F (h.fto hv') le_rfl le_rfl (fun _=>le_rfl)
 obtain⟨hj',hi',hs'⟩:=(ba9 F).mp (hb hf)
 refine⟨?_,?_,fun i=> ?_⟩
 · simpa only[Nat.cast_ofNat] using
    tTC (N:=88024) hj' (by omega) (by decide) (by decide)
 · simpa only[Nat.cast_ofNat] using
    tTC (N:=28896) hi' (by omega) (by decide) (by decide)
 · have h₀:=hs' i
   unfold adu B at h₀
   rw[hs] at h₀
   have h₁:=hlim (j (.inl i))
   have h₂:=tTC (N:=A (j (.inl i))+1) h₀
    (by split<;>omega) le_rfl (by split<;>omega)
   simpa only[Nat.cast_add,Nat.cast_one,adu] using h₂
end baw.baA
end
