import ProximityPrize.SubmissionBinaryLower.CashHit70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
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
noncomputable def uc2 (e:ℕ):ℝ:=if e=13 then 144/5 else if e=14 then 224/5 else 32
theorem MtK (e:ℕ):0<uc2 e:=by unfold uc2;split_ifs<;>norm_num
noncomputable def FET (e:ℕ):ℝ:=if e=14 then 12/5 else uc2 e*8/160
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
variable {T:K[X]} {ι':Type} {R S':ι'->L[X]}
private theorem K2 {ι₀:Type} [Fintype ι₀] {P Q:ι₀->L[X]} {w:ℕ} (x:L)
 (y:L) (M f:ι₀->ℕ) (one:∀i,f i=0\/f i=1)
 (at0:∀i,f i=1->M i=0/\(P i).eval x=y*(Q i).eval x):
 let R:=up w P Q (some x)
 let S:=dn Q (some x)
 (∑i,∑j,kernel R S M i j)+(∑i,(f i:ℝ))^2<=∑i,∑j,kernel R S (fun i=>M i+1) i j:=by
 intro R S
 rw[pow_two,Finset.sum_mul]
 simp only [Finset.mul_sum,<-Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>?_
 have BqO:kernel R S M i j<=kernel R S (fun i=>M i+1) i j:=by
  unfold kernel;split<;>apply Nat.cast_le.mpr<;>first | exact min_le_min (Nat.le_succ _) (Nat.le_succ _) | exact min_le_min (min_le_min (Nat.le_succ _) (Nat.le_succ _)) le_rfl
 rcases one i with a|a
 .simpa [a] using BqO
 rcases one j with b|b
 .simpa [b] using BqO
 obtain ⟨mi,e⟩:=at0 i a
 obtain ⟨mj,q⟩:=at0 j b
 have eq:(R i*S j-S i*R j).eval 0=0:=by
  simp only [R,S,up,dn,uni,taylor_eval,eval_sub,eval_mul,zero_add,e,q]
  ring
 simp only[a,b,mi,mj,Nat.cast_one,mul_one,kernel]
 split
 .simp[mi,mj]
 rename_i c
 have p:=(rootMultiplicity_pos c).mpr (show (R i*S j-S i*R j).IsRoot 0 from eq)
 simp[mi,mj,min_eq_left (show 1<=(R i*S j-S i*R j).rootMultiplicity 0 from p)]
private theorem K3 (N M src dst g z u cost:ℝ)
 (hz:(z=176/25/\ u=144/5/\ cost=36/25) \/(z=87/10/\ u=224/5/\ cost=12/5))
 (pos:0<N) (le:M<=N) (gn:0<=g)
 (RA:src+M^2<=dst \/src<=dst/\ u/N*M<=cost+g):
 3*(z/N)^2*src+u/N*M<=3*(z/N)^2*dst+cost+g:=by
 have up:0<u:=by rcases hz with ⟨_,rfl,_⟩|⟨_,rfl,_⟩<;>norm_num
 have cp:0<=cost:=by rcases hz with ⟨_,_,rfl⟩|⟨_,_,rfl⟩<;>norm_num
 rcases RA with k|⟨k,b⟩
 .have v:=mul_le_mul_of_nonneg_left k (by positivity:0<=3*(z/N)^2)
  have w:u/N*M<=3*(z/N)^2*M^2+cost:=by
   rcases hz with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
   .field_simp
    nlinarith only [sq_nonneg (N-10*M),sq_nonneg M]
   .field_simp
    nlinarith only [sq_nonneg (53*N-560*M),sq_nonneg M,sq_nonneg N]
  linarith only[v,w,gn]
 have h:=mul_le_mul_of_nonneg_left k (by positivity:0<=3*(z/N)^2)
 linarith only[h,b,cp]
namespace AmD
variable {ix b ℓ:ℕ} {r U:K[X]} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
local notation "n₀" => (Fintype.card (Subtype (·∈t.ABT)):ℝ)
local notation "p₀" => (Axz t.P t.Q (target D) (A7O D T))
local notation "pZ" => (Axz t.P t.Q (target D) (DE4 D))
local notation "kt" => (B9F W₀ t.PI.G H₀ a h₀ t.P t.Q p₀)
include NL in
theorem IFO (x:Option L) (hx:¬token D x=1)
  (zero:∀y,x=some y->A7O D T y=0)
  (ee:t.PI.e=13\/t.PI.e=14) (tt:A51 (μ T) x=0) (pv:0<Ayc W₀ t.PI.G a x)
  (u:L) (eq:x=some u) (one:DE4 D u=1):
  ∃c:ℕ,(C (X^c):Nd L)∣AHN W₀ H₀ h₀ x/\t.BMM x+
   (if t.PI.e=13 then 144/5 else (43:ℝ))/(Fintype.card (↥t.ABT):ℝ)*(∑i,(Axz t.P t.Q (target D) (DE4 D) x i:ℝ))<=(if t.PI.e=13 then 69/4 else if t.PI.e=14 then 81/5 else 27)*(c:ℝ)+19*A51 (μ T) x:=by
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
  obtain ⟨c,div,MO⟩:=t.frame.Sd8 n rfl t.Eaf t.PI.low t.PI.high x (μ T) (t.raw NL x) p px (target D u) ee tt pv
  refine ⟨c,div,?_⟩
  unfold BMM
  rw [sub_add_eq_add_sub]
  apply sub_le_iff_le_add.mpr
  unfold uk6
  simp only[<-show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[BXL,px] at MO
  subst x
  simp only[Axz,one,Push.up,Push.dn,uni,taylor_eval,zero_add] at MO ⊢;exact MO
def BTo (x:Option L):ℝ:=if T=1/\Bhb D x=1 then
  if 0<Ayc W₀ t.PI.G a x then (if t.PI.e=14 then 43 else uc2 t.PI.e)/n₀*(∑i,(pZ x i:ℝ)) else 0
  else 0
theorem M1b (x:Option L):0<=t.BTo x:=by
 have bh:=MtK t.PI.e
 unfold BTo
 split_ifs<;>positivity
def HZS:Prop:=T=1/\∀j:I,D.k j=0->∀i:↥t.ABT,
 pZ (some (jJ j)) i=1->AhP W₀ H₀ 4 h₀ t.P t.Q (some (jJ j)) i=0
def D1c (ℓ:ℕ) (Ahe:ℝ):Prop:=Ahe=0 \/
 t.HZS/\ ∃q:ℕ,Ahe<=8*((ℓ:ℝ)-q)-(D.n0:ℝ)*8/20/\
  ∀i:↥t.ABT,(1476660:ℝ)-q<=∑j:I,((p₀ (some (jJ j)) i:ℝ)+(pZ (some (jJ j)) i:ℝ))
theorem S16 (he:t.PI.e=13\/t.PI.e=14) (safe:t.HZS) (x:Option L):
 3*(ueJ t.PI.e/n₀)^2*(∑i,∑j,kt (token D) x i j)+uc2 t.PI.e/n₀*(∑i,(pZ x i:ℝ))<=
 3*(ueJ t.PI.e/n₀)^2*(∑i,∑j,kt (fun u=>token D u+Bhb D u) x i j)+FET t.PI.e*(Bhb D x:ℝ)+t.BTo x:=by
 by_cases z:Bhb D x=0
 .have p (i:↥t.ABT):pZ x i=0:=by
   cases x
   .rfl
   simp only [Bhb] at z
   simp[Axz,z]
  simp only[B9F,p,Nat.cast_zero,Finset.sum_const_zero,mul_zero,zero_mul,zero_div,add_zero,z,BTo,
   Nat.zero_ne_one,and_false,if_false,le_refl]
 have own:∃j:I,x=some (jJ j)/\D.k j=0:=by
  cases x
  .exact False.elim (z rfl)
  rename_i x
  by_cases m:∃j,jJ j=x
  .obtain ⟨j,rfl⟩:=m
   exact ⟨j,rfl,by by_contra hh;exact z (by simp[Bhb,u2K,hh])⟩
  exact False.elim (z (u7T D m))
 obtain ⟨j,rfl,kj⟩:=own
 let x:=some (jJ j)
 let g:=Ayc W₀ t.PI.G a x
 let M:=AW3 (AhP W₀ H₀ 4 h₀ t.P t.Q x) (p₀ x) g (token D x)
 have one:Bhb D x=1:=by simp[x,Bhb,u2K,kj]
 have pair (i:↥t.ABT):pZ x i=0\/pZ x i=1:=by
  simp only[x,Axz,u2K,kj];split<;>simp
 have n:0<n₀:=by rw[Fintype.card_coe];exact_mod_cast (by have:=t.n;omega:0<t.ABT.card)
 have ub:(∑i,(pZ x i:ℝ))<=n₀:=by
  have c(i:↥t.ABT):(pZ x i:ℝ)<=1:=by exact_mod_cast (by have:=pair i;omega:pZ x i<=1)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>c i)
 rw [one,Nat.cast_one,mul_one]
 refine K3 _ _ _ _ _ _ _ _ (by rcases he with h|h<;>norm_num[ueJ,uc2,FET,h]) n ub (t.M1b x) ?_
 have m:(fun i=>M i+1)=AW3 (AhP W₀ H₀ 4 h₀ t.P t.Q x) (p₀ x) g (token D x+Bhb D x):=by
  funext i;unfold M AW3;rw[one,add_assoc]
 change (∑i,∑k,kernel (up W₀ t.P t.Q x) (dn t.Q x) M i k)+_<=_ \/_
 unfold B9F;rw[<-m]
 by_cases bg:g=0
 .left
  apply K2 (jJ j) (target D (jJ j)) M (pZ x) pair
  intro i ip
  constructor
  .have h:=safe.2 j kj i ip
   have v:p₀ x i=0:=by simp[x,Axz,u0n,C6H,kj]
   have w:token D x=0:=by simp[x,token,CxF,CqW,kj]
   simp only [M,AW3,AzB,bg,v,w,x,h,mul_zero,add_zero]
  simp only[x,Axz] at ip
  split at ip
  .assumption
  omega
 right
 have gp:0<Ayc W₀ t.PI.G a x:=Nat.pos_of_ne_zero bg
 refine ⟨Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun k _=>?_,?_⟩
 swap
 ·
  rw [BTo,if_pos ⟨safe.1,one⟩,if_pos gp]
  rcases he with h|h
  ·norm_num[h,uc2,FET]
  have Ab3 (s N:ℝ) (p:0<N) (v:s≤N):(224/5)/N*s≤12/5+43/N*s:=by
   field_simp
   linarith
  simp only [h,uc2,FET,if_true,if_false,show ¬(14:ℕ)=13 by decide]
  exact Ab3 _ _ n ub
 unfold kernel;split<;>apply Nat.cast_le.mpr<;>first | exact min_le_min (Nat.le_succ _) (Nat.le_succ _) | exact min_le_min (min_le_min (Nat.le_succ _) (Nat.le_succ _)) le_rfl
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
