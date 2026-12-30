import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertContradiction51
import ProximityPrize.SubmissionBinaryLower.FlexLowSingle60
set_option Elab.async false
set_option linter.all false
section UnitFlexOutside60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1050000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube ugW
local notation "AAz("x","P")" => rootMultiplicity x (μ P)
open uhr
variable {s:Ra D} {r U:K[X]}
namespace Br6
variable {f:Yx s} (m:Br6 f T r U)
section
end
end Br6
namespace AmD
variable {b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
theorem M8G:
  (∑x∈(AB9 t.W).filter (fun x=>token D x=1),t.uk6 x)=
  ∑i∈ugY D,t.uk6 (some (jJ i)):=by
  rw[Finset.sum_filter,ugi.Eq7 t.inc _ (by simp[token])
   (fun x n=>by simp[token,EGn D n]),←Finset.sum_filter]
  have e:Finset.univ.filter (fun i:I=>token D (some (jJ i))=1)=ugY D:=by
   ext i
   simp only[token,CxF,CqW,ugY,Finset.mem_filter]
   split_ifs<;>simp[*]
  rw[e]
include NL in
theorem SPu (clear:∀j:I,2≤D.k j→T.eval (BinaryIRSProfile.domain j)≠0) (f:Yx s):
  (∑x∈(AB9 t.W).filter (fun x=>token D x=1),t.uk6 x)≤
  BF7 t.PI.e*((AYU D).card:ℝ)+Yx.Ams t.PI.e*(((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   -11*D.n3)+(if t.PI.e=14 then 182/5 else 37)*D.n3:=by
  rw[t.M8G]
  have b:=Finset.sum_le_sum (s:=ugY D) fun i hi=>t.JtW NL clear f i (Finset.mem_filter.mp hi).2
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,HTd,←Nat.cast_sum] at b
  have p:=LKC (ugY D) (AYU D)
  exact b.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p (u80 t.PI.high)) le_rfl) le_rfl)
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
/--Count only the common GVa part RA for by the leading coefficient.
The cost is zero in both neighboring degrees. -/
def urT (e:ℕ) (B:Nd L):ℝ:=
 if e=14 then ((B.coeff 14).rootMultiplicity 0:ℝ)/(500/2199) else 0
theorem GBD (e:ℕ) (B:Nd L):0≤urT e B:=by
 unfold urT
 split<;>positivity
namespace Bx0
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
theorem S7f [Infinite L] (y:L) (hd:h.natDegree=4):
  ∃w,ABt h 4 P Q (fun i=>if (P i).eval 0=y*(Q i).eval 0 then 1 else 0) w:=by
  let f:=fun a:L=>C y+C a*X
  have inj:Function.Injective f:=by
   intro a b e
   change C y+C a*X=C y+C b*X at e
   exact C_injective (mul_right_cancel₀ X_ne_zero (add_left_cancel e))
  have nh:h≠0:=by intro e;simp[e] at hd
  have ex:∃a:L,h.eval (f a)≠0:=by
   by_contra! ng
   apply Set.infinite_range_of_injective inj
   exact h.roots.finite_toSet.subset (by rintro _ ⟨a,rfl⟩;exact (mem_roots nh).mpr (ng a))
  obtain ⟨a,ne⟩:=ex
  have hn:form h 4 (f a) 1≠0:=by rwa[Dm3 _ _ _ hd.le]
  exact ⟨_,Or.inr ⟨f a,hn,le_rfl,fun i=>by simp[f]⟩⟩
theorem SVm [Fintype I] [Infinite L] {z:ℝ} (pos:0<Fintype.card I)
  (ee:e=13∨e=14) (y:L) (tt:t=0) (pv:0<v) (ze:z=ueJ e) (lo:13≤e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0<v→B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v)∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=AzB a (fun _=>0) v
  let AwU:=fun i=>if (P i).eval 0=y*(Q i).eval 0 then (1:ℕ) else 0
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +(if e=13 then 144/5 else (43:ℝ))/n*(∑i,(AwU i:ℝ))≤(if e=13 then 69/4 else if e=14 then 81/5 else 27)*(c:ℝ)+19*t+urT e B:=by
  subst t z
  intro n a M AwU
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  let V:=3*c+2*v
  have vf:0<V:=by unfold V;omega
  have K2:=vp pv
  have rn0:resultant h B 4 e≠0:=by
   rw[resultant_C_mul_left] at rn
   exact right_ne_zero_of_mul rn
  have re:Bjt h B e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,bd,rn0,Or.inl hn,fun _=>⟨rfl,K2⟩,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   intro i
   have g:=raw i
   rw[mul_zero,pow_zero,one_mul] at g
   rw[show 3*b i+V=3*a i+2*v by rw[eq];unfold V;omega]
   exact g
  have Kw (i:I):3*b i+V+0*0≤M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have data:AqX h B 4 e P Q b (BQo b (fun _=>0) V 0) M:=by
   simpa only [pow_zero,C_1,one_mul] using re.inputs Kw
  have hs:BkL h B 4 e P Q b (BQo b (fun _=>0) V 0):=by
   intro i
   refine ⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*b j+BQo b (fun _=>0) V 0 j=3*b j+V by unfold BQo;omega]
   exact re.raw j
  have hh:h.natDegree=4:=by
   rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero))
    (show h≠0 by intro e;rw[e,Polynomial.map_zero] at hn;contradiction),natDegree_C,zero_add] at hd
   exact hd
  obtain ⟨w,tr⟩:=S7f (P:=P) (Q:=Q) y hh
  have AYf (i:I):AwU i≤1:=by unfold AwU;split<;>decide
  have SP (i:I):AwU i≤M i:=by have:=Kw i;have:=AYf i;omega
  obtain ⟨R,T,H,U,rp,_,_,_,hr,_,_,uo,vol,bd'⟩:=data.HCq (fun i=>by have:=Kw i;omega)
    SP tr (c:=0) (V:=V) (fun i=>by simp[BQo]) ⟨K2,hs⟩ (if e=13 then 69/100 else 33/40) (by split<;>norm_num)
  have np:0<n:=by unfold n;exact_mod_cast pos
  have q:=bd' (ueJ e/n) ((if e=13 then 41/50 else 43/50)*V)
  rw [show ueJ e/n*(Fintype.card I:ℝ)=ueJ e from div_mul_cancel₀ _ np.ne'] at q
  have cost:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
      rootMultiplicity 0 (resultant h B 4 e)+c*e:=by
   rw[resultant_C_mul_left,←pow_mul,mul_comm]
   simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=c*e) rn0
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  rw [cost,te,mul_add,←mul_assoc (6*_) n,mul_assoc 6 _ n,div_mul_cancel₀ _ np.ne']
  have vp0:0≤(V:ℝ):=Nat.cast_nonneg _
  have ve:(V:ℝ)=3*c+2*(v:ℝ):=by unfold V;push_cast;rfl
  have K3:=GBD e B
  have vg:(1:ℝ)≤v:=by exact_mod_cast pv
  have r2:=mul_le_mul_of_nonneg_right (show (2:ℝ)≤V by linarith only[ve,vg,Nat.cast_nonneg (α:=ℝ) c]) rp
  have mass:(∑i,(AwU i:ℝ))≤n:=by
   simpa [n] using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>show (AwU i:ℝ)≤1 by exact_mod_cast AYf i)
  have hm:1/n*(∑i,(AwU i:ℝ))≤1:=by field_simp;exact mass
  have h0:0≤1/n*(∑i,(AwU i:ℝ)):=by positivity
  have nd (x:ℝ):x/n=x*(1/n):=by ring
  rcases ee with rfl|rfl<;>norm_num[uhc,ueJ] at vol q ⊢<;>
   (first | rw[nd (176/25)] at q ⊢ | rw[nd (87/10)] at q ⊢)<;>
   (first | rw[nd (144/5)] | rw[nd 43])<;>
   linarith only[q,ve,mul_le_mul_of_nonneg_left vol vp0,mul_nonneg vp0 rp,
    Nat.cast_nonneg (α:=ℝ) c,vg,K3,hr,rp,r2,mul_le_mul_of_nonneg_left uo vp0,hm,h0]
theorem M09 [Fintype I] [Infinite L] {z:ℝ} (pos:0<Fintype.card I)
  (ee:e=13∨e=14) (tt:t=0) (pv:0<v) (ze:z=ueJ e) (lo:13≤e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0<v→B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v)∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=AzB a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +(if e=13 then 29/2 else if e=14∧t=0 then 12 else 0)*(v:ℝ)≤(if e=13 then 19 else if e=14 then 68/5 else 27)*(c:ℝ)+19*t+urT e B:=by
  subst t z
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  let V:=3*c+2*v
  have vf:0<V:=by unfold V;omega
  have K2:=vp pv
  have rn0:resultant h B 4 e≠0:=by
   rw[resultant_C_mul_left] at rn
   exact right_ne_zero_of_mul rn
  have re:Bjt h B e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,bd,rn0,Or.inl hn,fun _=>⟨rfl,K2⟩,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   intro i
   have g:=raw i
   rw[mul_zero,pow_zero,one_mul] at g
   rw[show 3*b i+V=3*a i+2*v by rw[eq];unfold V;omega]
   exact g
  have Kw (i:I):3*b i+V+0*0≤M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have data:AqX h B 4 e P Q b (BQo b (fun _=>0) V 0) M:=by
   simpa only [pow_zero,C_1,one_mul] using re.inputs Kw
  have hs:BkL h B 4 e P Q b (BQo b (fun _=>0) V 0):=by
   intro i
   refine ⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*b j+BQo b (fun _=>0) V 0 j=3*b j+V by unfold BQo;omega]
   exact re.raw j
  obtain ⟨R,T,H,U,rp,_,_,_,_,_,_,_,vol,bd'⟩:=data.HCq (fun i=>by have:=Kw i;omega)
    (fun i=>Nat.zero_le _) re.AUK (c:=0) (V:=V) (fun _=>rfl) ⟨K2,hs⟩ 0 (by norm_num)
  have np:0<n:=by unfold n;exact_mod_cast pos
  have q:=bd' (ueJ e/n) ((if e=13 then 7/13 else 5/8)*V)
  rw [show ueJ e/n*(Fintype.card I:ℝ)=ueJ e from div_mul_cancel₀ _ np.ne'] at q
  have cost:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
      rootMultiplicity 0 (resultant h B 4 e)+c*e:=by
   rw[resultant_C_mul_left,←pow_mul,mul_comm]
   simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=c*e) rn0
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  rw [cost,te,mul_add,←mul_assoc (6*_) n,mul_assoc 6 _ n,div_mul_cancel₀ _ np.ne']
  have vp0:0≤(V:ℝ):=Nat.cast_nonneg _
  have ve:(V:ℝ)=3*c+2*(v:ℝ):=by unfold V;push_cast;rfl
  have K3:=GBD e B
  rcases ee with rfl|rfl<;>norm_num[uhc,ueJ] at vol q ⊢<;>
   linarith only[q,ve,mul_le_mul_of_nonneg_left vol vp0,mul_nonneg vp0 rp,
     Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) v,K3]
theorem Rjd [Fintype I] [Infinite L] {z:ℝ} (pos:0<Fintype.card I)
  (top:e=14→B.coeff 14≠0) (ze:z=ueJ e) (lo:13≤e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0<v→B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v)∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=AzB a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +(if e=13 then (if t=0 then 29/2 else 8) else if e=14∧t=0 then 12 else 0)*(v:ℝ)≤(if e=13 then 19 else if e=14 then 68/5 else 27)*(c:ℝ)+19*t+urT e B:=by
  have KX (he:e=14) (r:ℕ) (div:C (X^r)∣B):(r:ℝ)≤(500/2199)*urT e B:=by
   have mul:r≤(B.coeff 14).rootMultiplicity 0:=by
    apply (le_rootMultiplicity_iff (a:=0) (top he)).mpr
    obtain ⟨qz,hz⟩:=div
    rw[hz,coeff_C_mul,C_0,sub_zero]
    exact dvd_mul_right _ _
   rw[urT,if_pos he,mul_div_cancel₀ _ (by norm_num)]
   exact_mod_cast mul
  have ab:=(Mt1 pos (GBD e B) (.inl ⟨.inr (.inl ⟨ze,rfl,KX⟩),rfl⟩) lo hi hd bd rn hn vp qn pq fn raw)
  by_cases m:e=13
  ·by_cases tt:t=0
   ·rcases Nat.eq_zero_or_pos v with ev|ev
    ·norm_num [m,ev,tt] at ab ⊢;exact ab
    simpa only [if_pos tt] using M09 pos (.inl m) tt ev ze lo hi hd bd rn hn vp qn pq fn raw
   norm_num [m,tt] at ab ⊢;linarith only [ab,Nat.cast_nonneg (α:=ℝ) t]
  by_cases eq:e=14
  ·by_cases tt:t=0
   ·rcases Nat.eq_zero_or_pos v with ev|ev
    ·norm_num [eq,ev,tt] at ab ⊢;exact ab
    simpa only [if_pos tt] using M09 pos (.inr eq) tt ev ze lo hi hd bd rn hn vp qn pq fn raw
   norm_num [eq,tt] at ab ⊢;exact ab
  simp only[m,eq,if_false,false_and] at ab ⊢;exact ab
end
end Bx0
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem Sd8 [Fintype I] [Infinite L] {z:ℝ}
  (pos:0<Fintype.card I) (ze:z=ueJ e)
  (top:e=14→B.coeff 14≠0) (lo:13≤e) (hi:e≤15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*AhP w H 4 h P Q x i+2*Ayc w G g x)∣
   X^(2*A51 T x)*form (AHN w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→I→ℕ) (pe:p x=fun _=>0)
  (y:L) (ee:e=13∨e=14) (tt:A51 T x=0) (pv:0<Ayc w G g x):
  ∃c:ℕ,(C (X^c):L[X][X])∣AHN w H h x∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(AhP w H 4 h P Q x i:ℝ))+uhc e*Ayc w G g x-
   CW7 w H J e h B x-3*(z/n)^2*(∑i,∑j,BXL w G H g h P Q p x i j)
    +(if e=13 then 144/5 else (43:ℝ))/n*(∑i,((if ((up w P Q x i).eval 0=y*(dn Q x i).eval 0) then 1 else 0:ℕ):ℝ))≤(if e=13 then 69/4 else if e=14 then 81/5 else 27)*(c:ℝ)+19*A51 T x+urT e (AHN w J B x):=by
  have n:=CWb f.Dnw.gn w H x
  obtain ⟨c,u,v,pr⟩:=CQ8 n.1
  have bd:(AHN w J B x).natDegree≤e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.Auc.bd
    exact natDegree_map_le.trans f.Auc.bd
   exact (CWb bn w J x).2.trans_le f.Auc.bd
  have hd:=n.2.trans f.hd
  have rn:=f.EqJ x
  have fn (i:I):form (AHN w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,B87 4 f.hc (f.Auc.pd i)]
   exact BYy (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold AhP at raw
  rw[v] at fn raw
  unfold BXL AhP CW7
  rw[pe,v]
  have K4:e=14→(AHN w J B x).coeff 14≠0:=by
   intro eq
   rw[DPP]
   exact BYy (top eq) _ _
  have KX:=Bx0.SVm (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=AHN w J B x) (v:=Ayc w G g x) (t:=A51 T x) pos ee y tt pv ze lo hi hd bd rn pr (f.EXl x)
   (fun i=>BYy (f.Auc.qn i) _ _) (f.Auc.DPI x) fn raw
  exact KX
theorem S7v [Fintype I] [Infinite L] {z:ℝ}
  (pos:0<Fintype.card I) (ze:z=ueJ e)
  (top:e=14→B.coeff 14≠0) (lo:13≤e) (hi:e≤15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*AhP w H 4 h P Q x i+2*Ayc w G g x)∣
   X^(2*A51 T x)*form (AHN w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→I→ℕ) (pe:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣AHN w H h x∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(AhP w H 4 h P Q x i:ℝ))+uhc e*Ayc w G g x-
   CW7 w H J e h B x-3*(z/n)^2*(∑i,∑j,BXL w G H g h P Q p x i j)
    +(if e=13 then (if A51 T x=0 then 29/2 else 8) else if e=14∧A51 T x=0 then 12 else 0)*(Ayc w G g x:ℝ)≤(if e=13 then 19 else if e=14 then 68/5 else 27)*(c:ℝ)+19*A51 T x+urT e (AHN w J B x):=by
  have n:=CWb f.Dnw.gn w H x
  obtain ⟨c,u,v,pr⟩:=CQ8 n.1
  have bd:(AHN w J B x).natDegree≤e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.Auc.bd
    exact natDegree_map_le.trans f.Auc.bd
   exact (CWb bn w J x).2.trans_le f.Auc.bd
  have hd:=n.2.trans f.hd
  have rn:=f.EqJ x
  have fn (i:I):form (AHN w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,B87 4 f.hc (f.Auc.pd i)]
   exact BYy (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold AhP at raw
  rw[v] at fn raw
  unfold BXL AhP CW7
  rw[pe,v]
  have K4:e=14→(AHN w J B x).coeff 14≠0:=by
   intro eq
   rw[DPP]
   exact BYy (top eq) _ _
  have KX:=Bx0.Rjd (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=AHN w J B x) (v:=Ayc w G g x) (t:=A51 T x) pos K4 ze lo hi hd bd rn pr (f.EXl x)
   (fun i=>BYy (f.Auc.qn i) _ _) (f.Auc.DPI x) fn raw
  exact KX
end Frame
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
def BMM (x:Option L):ℝ:=
 t.uk6 x-urT t.PI.e (AHN W₀ t.PI.J A x)
theorem u7b (x:Option L):t.BMM x≤t.uk6 x:=
 sub_le_self _ (GBD _ _)
theorem FKo (he:t.PI.e=13) (x:Option L):t.BMM x=t.uk6 x:=by
 simp [BMM,urT,show t.PI.e≠14 by omega]
theorem Eaf (he:t.PI.e=14):A.coeff 14≠0:=by
 have d:=t.PI.LJi he
 have n:A≠0:=by intro z;rw[z,natDegree_zero] at d;omega
 simpa only [d] using (show A.coeff A.natDegree≠0 from leadingCoeff_ne_zero.mpr n)
theorem JtS (AVr:ℝ) (bound:(∑x∈AB9 t.W,t.BMM x)≤AVr):
 (∑x∈AB9 t.W,t.uk6 x)≤AVr+(if t.PI.e=14 then ((t.PI.J:ℝ)-14*(W₀:ℕ))/(500/2199) else 0):=by
 simp only [BMM,Finset.sum_sub_distrib] at bound
 refine (sub_le_iff_le_add.mp bound).trans (add_le_add_right ?_ _)
 by_cases eq:t.PI.e=14
 ·have nz:=t.Eaf eq
  have c:=t.PI.bc 14 nz
  have u:(A.coeff 14).natDegree≤t.PI.J-14*W₀:=by omega
  have m:=HT9 t.W nz u
  simp only [urT,if_pos eq,DPP,←Finset.sum_div,←Nat.cast_sum]
  rw[←show ((t.PI.J-14*W₀:ℕ):ℝ)=(t.PI.J:ℝ)-14*(W₀:ℕ) by
      rw[Nat.cast_sub (show 14*W₀≤t.PI.J by omega)];push_cast;rfl]
  exact div_le_div_of_nonneg_right (by exact_mod_cast m) (by norm_num)
 simp only [urT,if_neg eq,Finset.sum_const_zero,le_refl]
include NL in
theorem Rfo (x:Option L) (hx:¬token D x=1)
  (zero:∀y,x=some y→A7O D T y=0):
  ∃c:ℕ,(C (X^c):Nd L)∣AHN W₀ H₀ h₀ x∧t.BMM x+(if t.PI.e=13 then (if A51 (μ T) x=0 then 29/2 else 8) else if t.PI.e=14∧A51 (μ T) x=0 then 12 else 0)*(Ayc W₀ t.PI.G a x:ℝ)≤(if t.PI.e=13 then 19 else if t.PI.e=14 then 68/5 else 27)*(c:ℝ)+19*A51 (μ T) x:=by
  have tx:token D x=0:=by have:=FmE D x;omega
  let p:=Axz t.P t.Q (target D) (A7O D T)
  have px:p x=fun _=>0:=by
   funext i
   cases x with
   | none=>rfl
   | some y=>simp only[p,Axz,zero y rfl,ite_self]
  have n:0<Fintype.card (↥t.ABT):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,MO⟩:=t.frame.S7v n rfl t.Eaf t.PI.low t.PI.high x (μ T) (t.raw NL x) p px
  refine ⟨c,div,?_⟩
  unfold BMM
  rw [sub_add_eq_add_sub]
  apply sub_le_iff_le_add.mpr
  unfold uk6
  simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[BXL,px] at MO
  exact MO
include NL in
theorem HDO (x:Option L) (hx:¬token D x=1)
  (zero:∀y,x=some y→A7O D T y=0):
  ∃c:ℕ,(C (X^c):Nd L)∣AHN W₀ H₀ h₀ x∧t.BMM x≤(if t.PI.e=13 then 19 else if t.PI.e=14 then 68/5 else 27)*(c:ℝ)+19*A51 (μ T) x:=by
  obtain ⟨c,dv,b⟩:=t.Rfo NL x hx zero
  refine ⟨c,dv,le_trans (le_add_of_nonneg_right (by split_ifs<;>positivity)) (b.trans ?_)⟩
  exact add_le_add (mul_le_mul_of_nonneg_right (by split_ifs<;>norm_num) (Nat.cast_nonneg c)) le_rfl
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexOutside60

section UnitFlexFinite60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr vP.AAA.Reduced.uez
variable {s:Ra D} {r U:K[X]}
local notation "AAz("x","P")" => rootMultiplicity x (μ P)
open Yx (Ams)
set_option maxHeartbeats 2000000
include NL in
theorem MyC
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (c:ℝ) (hc:c=0∨c=1∧(μ (D.gj 2)).eval x=0∧t.PI.e=13∧μ (D.gj 2)∣A.coeff 13∧∃j:I,jJ j=x∧D.k j=1∧T.eval (BinaryIRSProfile.domain j)≠0):
  t.BMM (some x)+c≤(if x∈lowSet D then uiI t.PI.e else 0)+
   (40*(AAz(x,U):ℝ)+50*AAz(x,T)+23*AAz(x,r)+Ams t.PI.e*AAz(x,m.q)):=by
  by_cases hx':∃j:I,jJ j=x∧D.k j=1∧T.eval (BinaryIRSProfile.domain j)≠0
  ·obtain ⟨j,rfl,hj,cl⟩:=hx'
   have hj':jJ j∈lowSet D:=Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
   rw[if_pos hj']
   obtain ⟨d,div,MO⟩:=t.Jtx NL j hj cl c (hc.imp_right fun h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
   have b:=m.finite t.ct tp aux (jJ j) hx div
   refine (add_le_add_left (t.u7b _) _).trans (MO.trans ?_)
   have b':3*(d:ℝ)≤3*AAz(jJ j,U)+3*AAz(jJ j,T)+AAz(jJ j,m.q):=by exact_mod_cast b
   have h1:0≤(AAz(jJ j,r):ℝ):=by positivity
   have h2:0≤(AAz(jJ j,T):ℝ):=by positivity
   have h3:0≤(AAz(jJ j,U):ℝ):=by positivity
   have h4:0≤(AAz(jJ j,m.q):ℝ):=by positivity
   unfold Ams
   split_ifs<;>linarith only[b',h1,h2,h3,h4,Nat.cast_nonneg (α:=ℝ) d]
  have cz:c=0:=hc.resolve_right (fun k=>hx' k.2.2.2.2)
  rw[cz,add_zero]
  have zero:∀y,some x=some y→A7O D T y=0:=by
   intro y eq
   obtain rfl:=Option.some.inj eq
   by_cases ongrid:∃j:I,jJ j=x
   case neg=>exact u7v D T ongrid
   obtain ⟨j,rfl⟩:=ongrid
   rw[u0n,C6H,if_neg]
   rintro (k|ll)
   ·apply hx
    rw[token,CxF,CqW,if_pos k]
   exact hx' ⟨j,rfl,ll⟩
  obtain ⟨d,div,KX⟩:=t.HDO NL (some x) hx zero
  have b:=m.finite t.ct tp aux x hx div
  have dc:0≤(if x∈lowSet D then uiI t.PI.e else 0):=by
   unfold uiI;split_ifs<;>norm_num
  refine KX.trans (le_trans ?_ (le_add_of_nonneg_left dc))
  change (if t.PI.e=13 then 19 else if t.PI.e=14 then 68/5 else 27)*(d:ℝ)+19*AAz(x,T)≤_
  have b':3*(d:ℝ)≤3*AAz(x,U)+3*AAz(x,T)+AAz(x,m.q):=by exact_mod_cast b
  unfold Ams
  split_ifs<;>linarith only[b',Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) (AAz(x,U)),
    Nat.cast_nonneg (α:=ℝ) (AAz(x,r)),Nat.cast_nonneg (α:=ℝ) (AAz(x,T))]
theorem M8T:
  (∑x∈(AB9 t.W).filter (fun x=>¬token D x=1),t.uk6 x)=
  t.uk6 none+∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.uk6 (some x):=by
  rw[Finset.sum_filter,AB9,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→Option L) from fun _ _ h=>Option.some.inj h).injOn,
   Finset.sum_filter,if_pos (show ¬token D none=1 by rw[token];omega)]

theorem M8U:
  (∑x∈(AB9 t.W).filter (fun x=>¬token D x=1),t.BMM x)=
  t.BMM none+∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.BMM (some x):=by
  rw[Finset.sum_filter,AB9,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→Option L) from fun _ _ h=>Option.some.inj h).injOn,
   Finset.sum_filter,if_pos (show ¬token D none=1 by rw[token];omega)]
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexFinite60

section UnitFlexSignal60
section EarlierProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
theorem M4r (z η n w H G q p N A r budget:ℝ)
  (zl:13/2≤z) (zu:z≤46/5) (hl:19/10≤η) (nn:70000000≤n) (wl:0≤w) (K5:0≤H)
  (hu:H≤4587696) (gl:0≤G) (nl:0≤N) (nu:N≤2097152)
  (al:0≤A) (au:A≤1476660) (ru:r≤10664)
  (ql:0≤q) (qu:q≤n*r) (pn:n*A≤p)
  (GqD:6*(z/n)*(n*H+4*q)+6*(z/n)*η*p-
  3*(z/n)^2*(3*(n*H+4*q)+2*n*G+2*p+n*N+(n-1)*(n*w+2*q))≤budget):
  6*z*(H+4*r+η*A)-3*z^2*(w+2*r)≤budget+70+G/100000:=by
 have n0:0<n:=by linarith
 have z0:0≤z:=by linarith
 have s0:0≤z/n:=by positivity
 have sl:z/n≤1/1000:=(div_le_iff₀ n0).mpr (by linarith)
 have KX:=mul_nonneg (mul_nonneg s0
   (show 0≤η-z/n by linarith)) (sub_nonneg.mpr pn)
 have ext:=mul_nonneg (sq_nonneg (z/n)) (show 0≤n*w+2*q by positivity)
 have pq:=mul_nonneg (sq_nonneg (z/n)) (sub_nonneg.mpr qu)
 have rr:0≤r:=nonneg_of_mul_nonneg_right (ql.trans qu) n0
 have qr:=(div_le_iff₀ n0).mpr (show q≤r*n by rwa [mul_comm])
 have aux:6*(z/n)*(n*H+4*q)+6*(z/n)*η*(n*A)-
    3*(z/n)^2*(3*(n*H+4*(n*r))+2*n*G+2*(n*A)+n*N+n*(n*w+2*q))≤budget:=by
  linarith only[GqD,KX,ext,pq]
 have pc:6*z*(H+4*(q/n)+η*A)-3*z^2*(w+2*(q/n))≤
   budget+3*z^2/n*(3*(H+4*r)+2*G+2*A+N):=by
  field_simp at aux ⊢
  linarith only[aux]
 have dc:3*z^2/n≤254/70000000:=(div_le_iff₀ n0).mpr (by
   linarith only[nn,mul_self_le_mul_self z0 zu])
 have dm:=mul_le_mul_of_nonneg_right dc (show 0≤3*(H+4*r)+2*G+2*A+N by positivity)
 have qz:=mul_nonneg (mul_nonneg z0 (show 0≤z-4 by linarith)) (sub_nonneg.mpr qr)
 linarith only[pc,qz,dm,nu,au,hu,ru,gl]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr vP.AAA.Reduced.uez
variable {s:Ra D} {r U:K[X]}
local notation "AAz("x","P")" => rootMultiplicity x (μ P)
open Yx (Ams)
include t in
theorem SCG:
  let z:ℝ:=ueJ t.PI.e
  let n:ℝ:=Fintype.card (↥t.ABT)
  let p:=Axz t.P t.Q (target D) (A7O D T)
  let η:ℝ:=ue3 t.PI.e
  let Cda:=2097152-(D.n0:ℝ)-D.n1
  6*(z/n)*CHP H₀ 4 t.Q+6*(z/n)*η*ByN t.W p+29*Cda-3*(η+3)^2*Cda+
  uhc t.PI.e*(t.PI.G:ℝ)-
  ((t.PI.e:ℝ)*(H₀:ℕ)+4*t.PI.J-4*t.PI.e*(W₀:ℕ))-
  3*(z/n)^2*(3*CHP H₀ 4 t.Q+2*n*t.PI.G+2*ByN t.W p+n*Cda+Dbf W₀ t.Q)≤
   ∑x∈AB9 t.W,t.uk6 x:=by
  intro z n p η Cda
  simp only[uk6,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
   t.LYl,t.GZN,t.HTM]
  apply sub_le_sub
  ·exact sub_le_sub le_rfl t.HUx
  ·exact mul_le_mul_of_nonneg_left t.IED (by positivity)
theorem LXe (ax budget:ℝ) (ax0:0≤ax) (ax1:ax≤1476660)
 (cnt:(Fintype.card (↥t.ABT):ℝ)*ax≤ByN t.W (Axz t.P t.Q (target D) (A7O D T)))
 (width:b+T.natDegree≤10664) (hht:H₀≤4587696)
 (bound:(∑x∈AB9 t.W,t.uk6 x)≤budget):
 let w:ℝ:=W₀
 let ht:ℝ:=H₀
 let z:ℝ:=ueJ t.PI.e
 let η:ℝ:=ue3 t.PI.e
 let r:ℝ:=(b:ℝ)+T.natDegree
 6*z*(ht+4*r+η*ax)-3*z^2*(w+2*r)≤
  budget-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  uhc t.PI.e*t.PI.G+
  ((t.PI.e:ℝ)*ht+4*t.PI.J-4*t.PI.e*w)+70+(t.PI.G:ℝ)/100000:=by
 intro w ht z η r
 have p:=(t.SCG).trans bound
 have ne:70000000≤(Fintype.card (↥t.ABT):ℝ):=by rw[Fintype.card_coe];exact_mod_cast t.n
 have low:0≤2097152-(D.n0:ℝ)-D.n1:=by
  have k:=D.BMA
  norm_num[N] at k
  have nn:(D.n0:ℝ)+D.n1≤2097152:=by exact_mod_cast (by omega:D.n0+D.n1≤2097152)
  linarith
 have up:2097152-(D.n0:ℝ)-D.n1≤2097152:=by linarith
 apply M4r z η (Fintype.card (↥t.ABT)) w ht t.PI.G _
   (ByN t.W (Axz t.P t.Q (target D) (A7O D T))) _ ax r _
   (by unfold z ueJ;split_ifs<;>norm_num) (by unfold z ueJ;split_ifs<;>norm_num)
   (by unfold η ue3;split_ifs<;>norm_num)
   ne (by unfold w;positivity) (by unfold ht;positivity) (by unfold ht;exact_mod_cast hht)
   (by positivity) low up ax0 ax1 (by unfold r;exact_mod_cast width) _ t.LYm cnt
 ·norm_num only [CHP,Dbf,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at p
  unfold w ht z η
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only[p]
 exact Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
def CMJ (D:Mt) (T:K[X]) (ℓ:ℕ):ℝ:=1476660-(ℓ:ℝ)-YX D T
theorem M5G {ℓ:ℕ} {c p q:K[X]} {A B:K[X]}
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q LY)
  (many:1476660≤(uff D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+YX D T):
  CMJ D T ℓ≤∑j:I,((if (μ A).eval (jJ j)=ι (D.y j)*(μ B).eval (jJ j)
      then C6H D T j else 0:ℕ):ℝ):=by
  let J:=uff D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)
  have u:(1476660:ℝ)≤(J.card:ℝ)+ℓ+YX D T:=by exact_mod_cast many
  refine le_trans (b:=(J.card:ℝ)) (by unfold CMJ;linarith only[u]) ?_
  rw[show (J.card:ℝ)=∑i:I,if i∈J then (1:ℝ) else 0 by
    rw[←Finset.sum_filter,show Finset.univ.filter (fun i=>i∈J)=J by ext i;exact
      ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,
      Finset.sum_const,nsmul_eq_mul,mul_one]]
  refine Finset.sum_le_sum fun i _=>?_
  by_cases hi:i∈J
  ·obtain ⟨hf,hk⟩:=Finset.mem_sdiff.mp hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hf
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (usH unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,←mul_assoc,mul_comm (D.y i),mul_assoc] at a
   have eq:(μ A).eval (jJ i)=ι (D.y i)*(μ B).eval (jJ i):=by
      change (A.map ι).eval _=_*(B.map ι).eval _
      rw[jJ,eval_map_apply,eval_map_apply,←map_mul]
      exact congrArg ι (mul_left_cancel₀ (left_ne_zero_of_mul n) a)
   have k:D.k i≠0:=fun h=>hk (Finset.mem_filter.mpr ⟨m,h⟩)
   have gg:2≤D.k i∨D.k i=1∧T.eval (BinaryIRSProfile.domain i)≠0:=by
    by_cases h:2≤D.k i
    ·exact .inl h
    exact .inr ⟨by omega,tn⟩
   rw[ite_eq_left hi,ite_eq_left eq,C6H,ite_eq_left gg];norm_num
  ·rw[ite_eq_right hi];exact Nat.cast_nonneg _
structure CiQ (D:Mt) (T r U:K[X]) (ℓ:ℕ) (P Q:ι'→ L[X]):Prop where
  EH9:∀i,CMJ D T ℓ≤∑j:I,(Axz P Q (target D) (A7O D T) (some (jJ j)) i:ℝ)
  WU:∀i,IsCoprime (μ r) (Q i)
  det:∀i j,μ r∣P i*Q j-Q i*P j
  val:∀i,∃XP M:L[X],IsCoprime (μ r) XP∧IsCoprime (μ r) M∧
   XP^4*Push.form (D.f1.map μ) 4 (P i) (Q i)=(μ r)^4*(μ U)*M
  rc:IsCoprime r LY
  MDS:∀i j,μ T∣P i*Q j-Q i*P j
  IFS:U∣r
  M82:∃G:L[X],G∣μ T∧G∣μ (EuclideanDomain.gcd T (D.gj 0))∧∀i,∃XP M:L[X],IsCoprime (μ T) XP∧IsCoprime (μ T) M∧
   XP^4*Push.form (D.f1.map μ) 4 (P i) (Q i)=(μ T)^4*G*M
  DoY:∀i,μ T∣Q i
namespace AmD
variable {ix b ℓ:ℕ} {r U:K[X]} {a A:Nd L} (t:AmD D T ix b dL a A)
theorem JrD (j:CiQ D T r U ℓ t.P t.Q):
  (Fintype.card (↥t.ABT):ℝ)*CMJ D T ℓ≤ByN t.W (Axz t.P t.Q (target D) (A7O D T)):=by
  rw[ByN,Finset.sum_comm]
  have b (i:↥t.ABT):CMJ D T ℓ≤∑x∈AB9 t.W,(Axz t.P t.Q (target D) (A7O D T) x i:ℝ):=by
   rw[Eq7 t.inc _ (by rw[Axz,Nat.cast_zero]) (fun x n=>by simp[Axz,u7v D T n])]
   exact j.EH9 i
  have m:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b i
  rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
  exact m
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexSignal60
