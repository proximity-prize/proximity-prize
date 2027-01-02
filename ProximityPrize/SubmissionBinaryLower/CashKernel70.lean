import ProximityPrize.SubmissionBinaryLower.CashHit70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
noncomputable def uc2 (e:ℕ):ℝ:=if e=13 then 23 else if e=14 then 1416/25 else 32
lemma hEA(e:ℕ):0<uc2 e:=by unfold uc2;split_ifs<;>norm_num
noncomputable def cQp (e:ℕ):ℝ:=if e=14 then 17/5 else uc2 e*8/160
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK}(N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])}(NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]}{ι':Type}{R S':ι'->L[X]}
private lemma i7X{ι₀:Type} [Fintype ι₀]{P Q:ι₀->L[X]}{w:ℕ}(x:L)
 (y:L)(M f:ι₀->ℕ)(h:∀i,f i=0\/f i=1)
 (g:∀i,f i=1->M i=0/\(P i).eval x=y*(Q i).eval x):
 let R:=up w P Q (some x)
 let S:=dn Q (some x)
 (∑i,∑j,kernel R S M i j)+(∑i,(f i:ℝ))^2<=∑i,∑j,kernel R S (fun i=>M i+1) i j:=by
 intro R S
 rw[pow_two,Finset.sum_mul]
 simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>?_
 have d:kernel R S M i j<=kernel R S (fun i=>M i+1) i j:=by
  unfold kernel;split<;>apply Nat.cast_le.mpr<;>first | exact min_le_min (Nat.le_succ _) (Nat.le_succ _) | exact min_le_min (min_le_min (Nat.le_succ _) (Nat.le_succ _)) le_rfl
 rcases h i with a|a
 ·simpa [a] using d
 rcases h j with b|b
 ·simpa [b] using d
 obtain⟨mi,e⟩:=g i a
 obtain⟨mj,q⟩:=g j b
 have k:(R i*S j-S i*R j).eval 0=0:=by
  simp only[R,S,up,dn,uni,taylor_eval,eval_sub,eval_mul,zero_add,e,q]
  ring
 simp only[a,b,mi,mj,Nat.cast_one,mul_one,kernel]
 split
 ·simp[mi,mj]
 rename_i c
 have p:=(rootMultiplicity_pos c).mpr (show (R i*S j-S i*R j).IsRoot 0 from k)
 simp[mi,mj,min_eq_left (show 1<=(R i*S j-S i*R j).rootMultiplicity 0 from p)]
private lemma lNc(N M d c g z u a:ℝ)
 (e:(z=313/50/\u=23/\a=23/20)\/(z=89/10/\u=1416/25/\a=17/5))
 (f:0<N)(l:M<=N)(j:0<=g)
 (paid:d+M^2<=c\/d<=c/\(if u=23 then 23 else 160/3)/N*M<=g):
 3*(z/N)^2*d+u/N*M<=3*(z/N)^2*c+a+g:=by
 have n:0<u:=by rcases e with ⟨_,rfl,_⟩|⟨_,rfl,_⟩<;>norm_num
 have m:0<=a:=by rcases e with ⟨_,_,rfl⟩|⟨_,_,rfl⟩<;>norm_num
 rcases paid with k|⟨k,b⟩
 ·have v:=mul_le_mul_of_nonneg_left k (by positivity:0<=3*(z/N)^2)
  have w:u/N*M<=3*(z/N)^2*M^2+a:=by
   rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
   ·field_simp
    nlinarith only[sq_nonneg (N-10*M),sq_nonneg M,sq_nonneg N]
   ·field_simp
    nlinarith only[sq_nonneg (85*N-708*M),sq_nonneg M,sq_nonneg N]
  linarith only[v,w,j]
 have h:=mul_le_mul_of_nonneg_left k (by positivity:0<=3*(z/N)^2)
 have w:u/N*M<=(if u=23 then 23 else 160/3)/N*M+a:=by
  rcases e with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> norm_num <;> field_simp <;> linarith only[l,f]
 linarith only[h,b,w]
namespace ah3
variable {ix b ℓ:ℕ}{r U:K[X]}{a A:BiPoly L}(t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
local notation "n₀" => (Fintype.card (Subtype (·∈t.KT)):ℝ)
local notation "p₀" => (anH t.P t.Q (target D) (arA D T))
local notation "pZ" => (anH t.P t.Q (target D) (bdU D))
local notation "kt" => (aWY W₀ t.tier.G H₀ a h₀ t.P t.Q p₀)
include NL in
lemma ejF(x:Option L)(m:¬token D x=1)
 (zero:∀y,x=some y->arA D T y=0)
 (f:t.tier.e=13\/t.tier.e=14)(h:api (μ T) x=0)(g:0<ald W₀ t.tier.G a x)
 (u:L)(l:x=some u)(b:bdU D u=1):
 ∃c:ℕ,(C (X^c):BiPoly L)∣RG W₀ H₀ h₀ x/\t.avo x+
  (if t.tier.e=13 then 23 else (160/3:ℝ))/(Fintype.card (↥t.KT):ℝ)*(∑i,(bF6 (agb W₀ H₀ 4 h₀ t.P t.Q x) (anH t.P t.Q (target D) (bdU D) x) i:ℝ))<=(if t.tier.e=13 then 27/2 else if t.tier.e=14 then 15 else 27)*(c:ℝ)+19*api (μ T) x:=by
 have j:token D x=0:=by have:=dz6 D x;omega
 let p:=anH t.P t.Q (target D) (arA D T)
 have d:p x=fun _=>0:=by
  funext i
  cases x with
  | none=>rfl
  | some y=>simp only[p,anH,zero y rfl,ite_self]
 have n:0< Fintype.card (↥t.KT):=by
  rw[Fintype.card_coe]
  exact lt_of_lt_of_le (by decide:0<70000000) t.n
 obtain⟨c,div,kO⟩:=t.frame.meE n rfl t.cqr t.tier.low t.tier.high x (μ T) (t.raw NL x) p d (target D u) f h g
 refine⟨c,div,?_⟩
 unfold avo
 rw[sub_add_eq_add_sub]
 apply sub_le_iff_le_add.mpr
 unfold uk6
 simp only[<-show p=anH t.P t.Q (target D) (arA D T) from rfl,aWY,ad6,j,
  Nat.add_zero,d,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
 simp only[aDV,d] at kO
 subst x
 have k:pZ (some u)=fun i=>if (t.P i).eval u=target D u*(t.Q i).eval u then 1 else 0:=by
  funext i
  simp only[anH,b]
 rw[k]
 simp only[Push.up,Push.dn,uni,taylor_eval,zero_add] at kO ⊢
 exact kO
def avI(x:Option L):ℝ:=if T=1/\aCv D x=1 then
 if 0<ald W₀ t.tier.G a x then (if uc2 t.tier.e=23 then 23 else 160/3)/n₀*(∑i,(bF6 (agb W₀ H₀ 4 h₀ t.P t.Q x) (pZ x) i:ℝ)) else 0
 else 0
lemma hNU(x:Option L):0<=t.avI x:=by
 have a:=hEA t.tier.e
 unfold avI
 split_ifs<;>positivity
def dFv:Prop:=T=1/\∀j:I,D.k j=0->∀i:↥t.KT,
 pZ (some (DJ j)) i=1->agb W₀ H₀ 4 h₀ t.P t.Q (some (DJ j)) i=0
def bAh(ℓ:ℕ)(gift:ℝ):Prop:=gift=0 \/
 t.dFv /\ ∃q:ℕ,gift<=8*((ℓ:ℝ)-q)-(D.n0:ℝ)*8/20 /\
  ∀i:↥t.KT,(1476421:ℝ)-q<=∑j:I,((p₀ (some (DJ j)) i:ℝ)+(pZ (some (DJ j)) i:ℝ))
lemma mK1(A:t.tier.e=13\/t.tier.e=14)(b:t.dFv)(x:Option L):
 3*(UT t.tier.e/n₀)^2*(∑i,∑j,kt (token D) x i j)+uc2 t.tier.e/n₀*(∑i,(pZ x i:ℝ))<=
 3*(UT t.tier.e/n₀)^2*(∑i,∑j,kt (fun u=>token D u+aCv D u) x i j)+cQp t.tier.e*(aCv D x:ℝ)+t.avI x:=by
 by_cases z:aCv D x=0
 ·have p (i:↥t.KT):pZ x i=0:=by
   cases x
   ·rfl
   simp only[aCv] at z
   simp[anH,z]
  simp only[aWY,p,Nat.cast_zero,Finset.sum_const_zero,mul_zero,zero_mul,zero_div,add_zero,z,avI,
   Nat.zero_ne_one,and_false,if_false,le_refl]
 have o:∃j:I,x=some (DJ j)/\D.k j=0:=by
  cases x
  ·exact False.elim (z rfl)
  rename_i x
  by_cases m:∃j,DJ j=x
  ·obtain⟨j,rfl⟩:=m
   exact⟨j,rfl,by by_contra B;exact z (by simp[aCv,u2K,B])⟩
  exact False.elim (z (u7T D m))
 obtain⟨j,rfl,kj⟩:=o
 let x:=some (DJ j)
 let g:=ald W₀ t.tier.G a x
 let M:=ad6 (agb W₀ H₀ 4 h₀ t.P t.Q x) (p₀ x) g (token D x)
 have f:aCv D x=1:=by simp[x,aCv,u2K,kj]
 have d (i:↥t.KT):pZ x i=0\/pZ x i=1:=by
  simp only[x,anH,u2K,kj];split<;>simp
 have n:0<n₀:=by rw[Fintype.card_coe];exact_mod_cast (by have:=t.n;omega:0<t.KT.card)
 have C:(∑i,(pZ x i:ℝ))<=n₀:=by
  have c(i:↥t.KT):(pZ x i:ℝ)<=1:=by exact_mod_cast (by have:=d i;omega:pZ x i<=1)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>c i)
 rw[f,Nat.cast_one,mul_one]
 refine lNc _ _ _ _ _ _ _ _ (by rcases A with h|h<;>norm_num[UT,uc2,cQp,h]) n C (t.hNU x) ?_
 have m:(fun i=>M i+1)=ad6 (agb W₀ H₀ 4 h₀ t.P t.Q x) (p₀ x) g (token D x+aCv D x):=by
  funext i;unfold M ad6;rw[f,add_assoc]
 change (∑i,∑k,kernel (up W₀ t.P t.Q x) (dn t.Q x) M i k)+_<=_\/_
 unfold aWY;rw[<-m]
 by_cases q:g=0
 ·left
  apply i7X (DJ j) (target D (DJ j)) M (pZ x) d
  intro i l
  constructor
  ·have h:=b.2 j kj i l
   have v:p₀ x i=0:=by simp[x,anH,u0n,bdc,kj]
   have w:token D x=0:=by simp[x,token,a8Y,a6p,kj]
   simp only[M,ad6,aoi,q,v,w,x,h,mul_zero,add_zero]
  simp only[x,anH] at l
  split at l
  ·assumption
  omega
 right
 have r:0<ald W₀ t.tier.G a x:=Nat.pos_of_ne_zero q
 refine⟨Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun k _=>?_,?_⟩
 swap
 ·
  rw[avI,if_pos (show T=1/\aCv D x=1 from ⟨b.1,f⟩),if_pos r,bF6,if_pos (b.2 j kj)]
 unfold kernel;split<;>apply Nat.cast_le.mpr<;>first | exact min_le_min (Nat.le_succ _) (Nat.le_succ _) | exact min_le_min (min_le_min (Nat.le_succ _) (Nat.le_succ _)) le_rfl
