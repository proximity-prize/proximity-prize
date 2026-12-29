import ProximityPrize.SubmissionBinaryLower.CashHit70
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
noncomputable def uc2 (e:ℕ):ℝ:=if e=13 then 104/5 else if e=14 then 184/5 else 32
theorem uAp2 (e:ℕ):0<uc2 e:=by unfold uc2;split_ifs<;>norm_num
noncomputable def zgA (e:ℕ):ℝ:=if e=14 then 73/50 else uc2 e*3/80
noncomputable def zgA_unit (e:ℕ):ℝ:=if e=13 then 1 else 129/80
open Push
theorem kernel13 (x : ℝ):24*x<=3*7^2*x^2+1:=by
 nlinarith only [sq_nonneg (49*x-4)]
theorem kernel14 (x : ℝ):39*x<=3*(89/10)^2*x^2+129/80:=by
 nlinarith only [sq_nonneg (7921*x-650)]
structure CashTerms (e:ℕ) (u cost:ℝ):Prop where
 pos:0<u
 square:∀x:ℝ,u*x<=3*(ueJ e)^2*x^2+cost
 label:∀n:ℝ,70000000<=n->u/n<=6*(ueJ e/n)*ue3 e-6*(ueJ e/n)^2
private theorem labelRate {e:ℕ} (he:e=13\/e=14) (n:ℝ) (np:70000000<=n):
 uc2_unit e/n<=6*(ueJ e/n)*ue3 e-6*(ueJ e/n)^2:=by
 have nn:0<n:=by linarith only[np]
 rcases he with rfl|rfl<;>norm_num[ueJ,ue3,uc2_unit]<;>field_simp<;>linarith only[np]
theorem CashTerms.unit {e:ℕ} (he:e=13\/e=14):CashTerms e (uc2_unit e) (zgA_unit e):=by
 refine ⟨by unfold uc2_unit;split<;>norm_num,?_,labelRate he⟩
 rcases he with rfl|rfl
 ·exact kernel13
 ·exact kernel14
theorem CashTerms.graph {e:ℕ} (he:e=13\/e=14):CashTerms e (uc2 e) (zgA e):=by
 refine ⟨uAp2 e,?_,?_⟩
 ·intro x
  rcases he with rfl|rfl<;>norm_num[ueJ,uc2,zgA]
  ·nlinarith only[sq_nonneg (735*x-52)]
  ·nlinarith only[sq_nonneg (23763*x-1840)]
 intro n np
 have h:uc2 e<=uc2_unit e:=by rcases he with rfl|rfl<;>norm_num[uc2,uc2_unit]
 exact (div_le_div_of_nonneg_right h (by linarith only[np])).trans (labelRate he n np)
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
private theorem VoP {ι₀:Type} [Fintype ι₀] {P Q:ι₀->L[X]} {w:ℕ} (x:L)
 (y:L) (M f:ι₀->ℕ) (one:∀i,f i=0\/f i=1)
 (at0:∀i,f i=1->M i=0/\(P i).eval x=y*(Q i).eval x):
 let R:=up w P Q (some x)
 let S:=dn Q (some x)
 (∑i,∑j,kernel R S M i j)+(∑i,(f i:ℝ))^2<=∑i,∑j,kernel R S (fun i=>M i+1) i j:=by
 intro R S
 rw[pow_two,Finset.sum_mul]
 simp only [Finset.mul_sum,<-Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>?_
 have rise:kernel R S M i j<=kernel R S (fun i=>M i+1) i j:=by
  unfold kernel;split<;>apply Nat.cast_le.mpr<;>first | exact min_le_min (Nat.le_succ _) (Nat.le_succ _) | exact min_le_min (min_le_min (Nat.le_succ _) (Nat.le_succ _)) le_rfl
 rcases one i with a|a
 ·simpa [a] using rise
 rcases one j with b|b
 ·simpa [b] using rise
 obtain ⟨mi,e⟩:=at0 i a
 obtain ⟨mj,q⟩:=at0 j b
 have eq:(R i*S j-S i*R j).eval 0=0:=by
  simp only [R,S,up,dn,uni,taylor_eval,eval_sub,eval_mul,zero_add,e,q]
  ring
 simp only[a,b,mi,mj,Nat.cast_one,mul_one,kernel]
 split
 ·simp[mi,mj]
 rename_i c
 have p:=(rootMultiplicity_pos c).mpr (show (R i*S j-S i*R j).IsRoot 0 from eq)
 simp[mi,mj,min_eq_left (show 1<=(R i*S j-S i*R j).rootMultiplicity 0 from p)]
private theorem uCBR (N M src dst g z u cost:ℝ)
 (square:∀x:ℝ,u*x<=3*z^2*x^2+cost) (gn:0<=g)
 (paid:src+M^2<=dst\/src<=dst/\u/N*M<=g):
 3*(z/N)^2*src+u/N*M<=3*(z/N)^2*dst+cost+g:=by
 rcases paid with k|⟨k,b⟩
 ·have v:=mul_le_mul_of_nonneg_left k (by positivity:0<=3*(z/N)^2)
  have w:u/N*M<=3*(z/N)^2*M^2+cost:=by
   convert square (M/N) using 1<;>ring
  linarith only[v,w,gn]
 have cp:0<=cost:=by simpa using square 0
 have h:=mul_le_mul_of_nonneg_left k (by positivity:0<=3*(z/N)^2)
 linarith only[h,b,cp]
namespace Survey
variable {ix b ℓ:ℕ} {r U:K[X]} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
local notation "n₀" =>(Fintype.card (Subtype (·∈t.labels)):ℝ)
local notation "p₀" =>(wage t.P t.Q (target D) (wfg D T))
local notation "pZ" =>(wage t.P t.Q (target D) (zcY D))
local notation "kt" =>(wos W₀ t.tier.G H₀ a h₀ t.P t.Q p₀)
include NL in
theorem VXB (x:Option L) (hx:¬token D x=1)
 (zero:∀y,x=some y->wfg D T y=0)
 (ee:t.tier.e=13\/t.tier.e=14) (tt:tord (μ T) x=0) (pv:0<wrp W₀ t.tier.G a x)
 (u:L) (eq:x=some u) (one:zcY D u=1):
 ∃c:ℕ,(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ x/\t.wn1 x+
  (if t.tier.e=13 then 104/5 else (184/5:ℝ))/(Fintype.card (↥t.labels):ℝ)*(∑i,(wage t.P t.Q (target D) (zcY D) x i:ℝ))<=(if t.tier.e=13 then 18 else if t.tier.e=14 then 387/20 else 27)*(c:ℝ)+19*tord (μ T) x:=by
 have tx:token D x=0:=by have:=zGq D x;omega
 let p:=wage t.P t.Q (target D) (wfg D T)
 have px:p x=fun _=>0:=by
  funext i
  cases x with
  | none=>rfl
  | some y=>simp only[p,wage,zero y rfl,ite_self]
 have n:0< Fintype.card (↥t.labels):=by
  rw[Fintype.card_coe]
  exact lt_of_lt_of_le (by decide:0<70000000) t.n
 obtain ⟨c,div,fee⟩:=t.frame.uD0B n rfl t.qrJ t.tier.low t.tier.high x (μ T) (t.raw NL x) p px (target D u) ee tt pv
 refine ⟨c,div,?_⟩
 unfold wn1
 rw [sub_add_eq_add_sub]
 apply sub_le_iff_le_add.mpr
 unfold uk6
 simp only[<-show p=wage t.P t.Q (target D) (wfg D T) from rfl,wos,capW,tx,
  Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
 simp only[metric,px] at fee
 subst x
 simp only[wage,one,Push.up,Push.dn,uni,taylor_eval,zero_add] at fee ⊢;exact fee
include NL in
theorem VXB_unit (x:Option L) (hx:¬token D x=1)
 (zero:∀y,x=some y->wfg D T y=0)
 (ee:t.tier.e=13\/t.tier.e=14) (tt:tord (μ T) x=0) (pv:0<wrp W₀ t.tier.G a x)
 (u:L) (eq:x=some u) (one:zcY D u=1):
 ∃c:ℕ,(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ x/\t.wn1 x+
  uc2_unit t.tier.e/(Fintype.card (↥t.labels):ℝ)*(∑i,(wage t.P t.Q (target D) (zcY D) x i:ℝ))<=(if t.tier.e=13 then 18 else (171/10:ℝ))*(c:ℝ)+19*tord (μ T) x:=by
 have tx:token D x=0:=by have:=zGq D x;omega
 let p:=wage t.P t.Q (target D) (wfg D T)
 have px:p x=fun _=>0:=by
  funext i
  cases x with
  | none=>rfl
  | some y=>simp only[p,wage,zero y rfl,ite_self]
 have n:0< Fintype.card (↥t.labels):=by
  rw[Fintype.card_coe]
  exact lt_of_lt_of_le (by decide:0<70000000) t.n
 obtain ⟨c,div,fee⟩:=t.frame.uD0B_unit n rfl t.qrJ t.tier.low t.tier.high x (μ T) (t.raw NL x) p px (target D u) ee tt pv
 refine ⟨c,div,?_⟩
 unfold wn1
 rw [sub_add_eq_add_sub]
 apply sub_le_iff_le_add.mpr
 unfold uk6
 simp only[<-show p=wage t.P t.Q (target D) (wfg D T) from rfl,wos,capW,tx,
  Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
 simp only[metric,px] at fee
 subst x
 simp only[wage,one,Push.up,Push.dn,uni,taylor_eval,zero_add] at fee ⊢;exact fee
def wi2 (x:Option L) (rate:ℝ:=uc2 t.tier.e):ℝ:=if T=1/\wj9 D x=1 then
 if 0<wrp W₀ t.tier.G a x then rate/n₀*(∑i,(pZ x i:ℝ)) else 0
 else 0
def wi2_unit (x:Option L):ℝ:=t.wi2 x (uc2_unit t.tier.e)
theorem uAzzAt {rate:ℝ} (pos:0<rate) (x:Option L):0<=t.wi2 x rate:=by
 unfold wi2
 split_ifs<;>positivity
theorem uAzz (x:Option L):0<=t.wi2 x:=t.uAzzAt (uAp2 _) x
theorem uAzz_unit (x:Option L):0<=t.wi2_unit x:=
 t.uAzzAt (show 0<uc2_unit t.tier.e by unfold uc2_unit;split<;>norm_num) x
def qya:Prop:=T=1/\∀j:I,D.k j=0->∀i:↥t.labels,
 pZ (some (point j)) i=1->we4 W₀ H₀ 4 h₀ t.P t.Q (some (point j)) i=0
def zgL (ℓ:ℕ) (gift:ℝ):Prop:=gift=0\/
 t.qya/\∃q:ℕ,gift<=8*((ℓ:ℝ)-q)-(D.n0:ℝ)*3/10/\
  ∀i:↥t.labels,(1476740:ℝ)-q<=∑j:I,((p₀ (some (point j)) i:ℝ)+(pZ (some (point j)) i:ℝ))
theorem uDhpAt {rate fee:ℝ} (terms:CashTerms t.tier.e rate fee) (safe:t.qya) (x:Option L):
 3*(ueJ t.tier.e/n₀)^2*(∑i,∑j,kt (token D) x i j)+rate/n₀*(∑i,(pZ x i:ℝ))<=
 3*(ueJ t.tier.e/n₀)^2*(∑i,∑j,kt (fun u=>token D u+wj9 D u) x i j)+fee*(wj9 D x:ℝ)+t.wi2 x rate:=by
 by_cases z:wj9 D x=0
 ·have p (i:↥t.labels):pZ x i=0:=by
   cases x
   ·rfl
   simp only [wj9] at z
   simp[wage,z]
  simp only[wos,p,Nat.cast_zero,Finset.sum_const_zero,mul_zero,zero_mul,zero_div,add_zero,z,wi2,
   Nat.zero_ne_one,and_false,if_false,le_refl]
 have own:∃j:I,x=some (point j)/\D.k j=0:=by
  cases x
  ·exact False.elim (z rfl)
  rename_i x
  by_cases m:∃j,point j=x
  ·obtain ⟨j,rfl⟩:=m
   exact ⟨j,rfl,by by_contra hh;exact z (by simp[wj9,u2K,hh])⟩
  exact False.elim (z (u7T D m))
 obtain ⟨j,rfl,kj⟩:=own
 let x:=some (point j)
 let g:=wrp W₀ t.tier.G a x
 let M:=capW (we4 W₀ H₀ 4 h₀ t.P t.Q x) (p₀ x) g (token D x)
 have one:wj9 D x=1:=by simp[x,wj9,u2K,kj]
 have pair (i:↥t.labels):pZ x i=0\/pZ x i=1:=by
  simp only[x,wage,u2K,kj];split<;>simp
 rw [one,Nat.cast_one,mul_one]
 refine uCBR _ _ _ _ _ _ _ _ terms.square (t.uAzzAt terms.pos x) ?_
 have m:(fun i=>M i+1)=capW (we4 W₀ H₀ 4 h₀ t.P t.Q x) (p₀ x) g (token D x+wj9 D x):=by
  funext i;unfold M capW;rw[one,add_assoc]
 change (∑i,∑k,kernel (up W₀ t.P t.Q x) (dn t.Q x) M i k)+_<=_\/_
 unfold wos;rw[<-m]
 by_cases bg:g=0
 ·left
  apply VoP (point j) (target D (point j)) M (pZ x) pair
  intro i ip
  constructor
  ·have h:=safe.2 j kj i ip
   have v:p₀ x i=0:=by simp[x,wage,u0n,wo8,kj]
   have w:token D x=0:=by simp[x,token,wnw,badge,kj]
   simp only [M,capW,wuw,bg,v,w,x,h,mul_zero,add_zero]
  simp only[x,wage] at ip
  split at ip
  ·assumption
  omega
 right
 have gp:0<wrp W₀ t.tier.G a x:=Nat.pos_of_ne_zero bg
 refine ⟨Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun k _=>?_,?_⟩
 swap
 ·
  rw [wi2,if_pos ⟨safe.1,one⟩,if_pos gp]
 unfold kernel;split<;>apply Nat.cast_le.mpr<;>first | exact min_le_min (Nat.le_succ _) (Nat.le_succ _) | exact min_le_min (min_le_min (Nat.le_succ _) (Nat.le_succ _)) le_rfl
theorem uDhp (he:t.tier.e=13\/t.tier.e=14) (safe:t.qya) (x:Option L):
 3*(ueJ t.tier.e/n₀)^2*(∑i,∑j,kt (token D) x i j)+uc2 t.tier.e/n₀*(∑i,(pZ x i:ℝ))<=
 3*(ueJ t.tier.e/n₀)^2*(∑i,∑j,kt (fun u=>token D u+wj9 D u) x i j)+zgA t.tier.e*(wj9 D x:ℝ)+t.wi2 x:=
 t.uDhpAt (.graph he) safe x
theorem uDhp_unit (he:t.tier.e=13\/t.tier.e=14) (safe:t.qya) (x:Option L):
 3*(ueJ t.tier.e/n₀)^2*(∑i,∑j,kt (token D) x i j)+uc2_unit t.tier.e/n₀*(∑i,(pZ x i:ℝ))<=
 3*(ueJ t.tier.e/n₀)^2*(∑i,∑j,kt (fun u=>token D u+wj9 D u) x i j)+zgA_unit t.tier.e*(wj9 D x:ℝ)+t.wi2_unit x:=
 t.uDhpAt (.unit he) safe x
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
