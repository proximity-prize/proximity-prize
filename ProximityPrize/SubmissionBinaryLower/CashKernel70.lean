import ProximityPrize.SubmissionBinaryLower.CashHit70
set_option Elab.async false
set_option linter.all false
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
noncomputable def uc2 (e:ℕ):ℝ:=if e=13 then 24 else if e=14 then 160/3 else 32
theorem uAp2 (e:ℕ):0<uc2 e:=by unfold uc2;split_ifs<;>norm_num
/-- The zero-site cost used by the quadratic bound at a marked root. -/
noncomputable def zeroCost70 (e:ℕ):ℝ:=if e=14 then 3 else uc2 e*8/160
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

private theorem earn70 {ι₀:Type} [Fintype ι₀] {P Q:ι₀→ L[X]} {w:ℕ} (x:L)
 (y:L) (M f:ι₀→ℕ) (one:∀i,f i=0∨f i=1)
 (at0:∀i,f i=1→M i=0∧(P i).eval x=y*(Q i).eval x):
 let R:=up w P Q (some x)
 let S:=dn Q (some x)
 (∑i,∑j,kernel R S M i j)+(∑i,(f i:ℝ))^2≤∑i,∑j,kernel R S (fun i=>M i+1) i j:=by
 intro R S
 rw[pow_two,Finset.sum_mul]
 simp only [Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun i _=> Finset.sum_le_sum fun j _=>?_
 have rise:kernel R S M i j≤kernel R S (fun i=>M i+1) i j:=by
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
 have p:= (rootMultiplicity_pos c).mpr (show (R i*S j-S i*R j).IsRoot 0 from eq)
 simp[mi,mj,min_eq_left (show 1≤(R i*S j-S i*R j).rootMultiplicity 0 from p)]

private theorem uCBR (N M src dst g z u cost:ℝ)
 (hz:(z=13/2 ∧ u=24 ∧ cost=6/5) ∨ (z=89/10 ∧ u=160/3 ∧ cost=3))
 (pos:0<N) (le:M≤N) (gn:0≤g)
 (paid:src+M^2≤dst ∨ src≤dst ∧ u/N*M≤g):
 3*(z/N)^2*src+u/N*M≤3*(z/N)^2*dst+cost+g:=by
 have up:0<u:=by rcases hz with ⟨_,rfl,_⟩|⟨_,rfl,_⟩<;>norm_num
 have cp:0≤cost:=by rcases hz with ⟨_,_,rfl⟩|⟨_,_,rfl⟩<;>norm_num
 rcases paid with k|⟨k,b⟩
 ·have v:=mul_le_mul_of_nonneg_left k (by positivity:0≤3*(z/N)^2)
  have w:u/N*M≤3*(z/N)^2*M^2+cost:=by
   rcases hz with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
   ·field_simp
    nlinarith only [sq_nonneg (N-10*M),sq_nonneg M,sq_nonneg N]
   ·field_simp
    nlinarith only [sq_nonneg (8000*N-71289*M),sq_nonneg M,sq_nonneg N]
  linarith only[v,w,gn]
 have h:=mul_le_mul_of_nonneg_left k (by positivity:0≤3*(z/N)^2)
 linarith only[h,b,cp]
namespace Survey
variable {ix b ℓ:ℕ} {r U:K[X]} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
local notation "n₀" => (Fintype.card (Subtype (·∈t.labels)):ℝ)
local notation "p₀" => (wage t.P t.Q (target D) (marksLow D T))
local notation "pZ" => (wage t.P t.Q (target D) (idle70 D))
local notation "kt" => (metricW W₀ t.tier.G H₀ a h₀ t.P t.Q p₀)

include NL in
theorem uD0F (x:Option L) (hx:¬token D x=1)
  (zero:∀y,x=some y→ marksLow D T y=0)
  (ee:t.tier.e=13∨t.tier.e=14) (tt:tord (μ T) x=0) (pv:0<varG W₀ t.tier.G a x)
  (u:L) (eq:x=some u) (one:idle70 D u=1):
  ∃c:ℕ,(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ x∧t.net68 x+
   (if t.tier.e=13 then 24 else (160/3:ℝ))/(Fintype.card (↥t.labels):ℝ)*(∑i,(safeWage79 (valueG W₀ H₀ 4 h₀ t.P t.Q x) (wage t.P t.Q (target D) (idle70 D) x) i:ℝ))≤(if t.tier.e=13 then 14 else if t.tier.e=14 then 33/2 else 27)*(c:ℝ)+19*tord (μ T) x:=by
  have tx:token D x=0:=by have:=token_le D x;omega
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p x=fun _=>0:=by
   funext i
   cases x with
   | none=>rfl
   | some y=>simp only[p,wage,zero y rfl,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,fee⟩:=t.frame.uD0B n rfl t.top68 t.tier.low t.tier.high x (μ T) (t.raw NL x) p px (target D u) ee tt pv
  refine ⟨c,div,?_⟩
  unfold net68
  rw [sub_add_eq_add_sub]
  apply sub_le_iff_le_add.mpr
  unfold uk6
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[metric,px] at fee
  subst x
  have wz:pZ (some u)=fun i=>if (t.P i).eval u=target D u*(t.Q i).eval u then 1 else 0:=by
   funext i
   simp only[wage,one]
  rw[wz]
  simp only[Push.up,Push.dn,uni,taylor_eval,zero_add] at fee ⊢
  exact fee
def home70 (x:Option L):ℝ:=if T=1∧zero70 D x=1 then
  if 0<varG W₀ t.tier.G a x then uc2 t.tier.e/n₀*(∑i,(safeWage79 (valueG W₀ H₀ 4 h₀ t.P t.Q x) (pZ x) i:ℝ)) else 0
  else 0
theorem uAzz (x:Option L):0≤t.home70 x:=by
 have bh:=uAp2 t.tier.e
 unfold home70
 split_ifs <;> positivity
def Safe70:Prop:=T=1∧∀j:I,D.k j=0→∀i:↥t.labels,
 pZ (some (point j)) i=1→valueG W₀ H₀ 4 h₀ t.P t.Q (some (point j)) i=0
def Gift70 (ℓ:ℕ) (gift:ℝ):Prop:=gift=0 ∨
 t.Safe70 ∧ ∃q:ℕ,gift≤8*((ℓ:ℝ)-q)-(D.n0:ℝ)*8/20 ∧
  ∀i:↥t.labels,(1476580:ℝ)-q≤∑j:I,((p₀ (some (point j)) i:ℝ)+(pZ (some (point j)) i:ℝ))
theorem uDhp (he:t.tier.e=13∨t.tier.e=14) (safe:t.Safe70) (x:Option L):
 3*(ueJ t.tier.e/n₀)^2*(∑i,∑j,kt (token D) x i j)+uc2 t.tier.e/n₀*(∑i,(pZ x i:ℝ))≤
 3*(ueJ t.tier.e/n₀)^2*(∑i,∑j,kt (fun u=>token D u+zero70 D u) x i j)+zeroCost70 t.tier.e*(zero70 D x:ℝ)+t.home70 x:=by
 by_cases z:zero70 D x=0
 ·have p (i:↥t.labels):pZ x i=0:=by
   cases x
   ·rfl
   simp only [zero70] at z
   simp[wage,z]
  simp only[metricW,p,Nat.cast_zero,Finset.sum_const_zero,mul_zero,zero_mul,zero_div,add_zero,z,home70,
   Nat.zero_ne_one,and_false,if_false,le_refl]
 have own:∃j:I,x=some (point j)∧D.k j=0:=by
  cases x
  ·exact False.elim (z rfl)
  rename_i x
  by_cases m:∃j,point j=x
  ·obtain ⟨j,rfl⟩:=m
   exact ⟨j,rfl,by by_contra hh;exact z (by simp[zero70,u2K,hh])⟩
  exact False.elim (z (u7T D m))
 obtain ⟨j,rfl,kj⟩:=own
 let x:=some (point j)
 let g:=varG W₀ t.tier.G a x
 let M:=capW (valueG W₀ H₀ 4 h₀ t.P t.Q x) (p₀ x) g (token D x)
 have one:zero70 D x=1:=by simp[x,zero70,u2K,kj]
 have pair (i:↥t.labels):pZ x i=0∨pZ x i=1:=by
  simp only[x,wage,u2K,kj];split<;>simp
 have n:0<n₀:=by rw[Fintype.card_coe];exact_mod_cast (by have:=t.n;omega:0<t.labels.card)
 have ub:(∑i,(pZ x i:ℝ))≤n₀:=by
  have c(i:↥t.labels):(pZ x i:ℝ)≤1:=by exact_mod_cast (by have:=pair i;omega:pZ x i≤1)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>c i)
 rw [one,Nat.cast_one,mul_one]
 refine uCBR _ _ _ _ _ _ _ _ (by rcases he with h|h <;>norm_num[ueJ,uc2,zeroCost70,h]) n ub (t.uAzz x) ?_
 have m:(fun i=>M i+1)=capW (valueG W₀ H₀ 4 h₀ t.P t.Q x) (p₀ x) g (token D x+zero70 D x):=by
  funext i;unfold M capW;rw[one,add_assoc]
 change (∑i,∑k,kernel (up W₀ t.P t.Q x) (dn t.Q x) M i k)+_≤_ ∨ _
 unfold metricW; rw[←m]
 by_cases bg:g=0
 ·left
  apply earn70 (point j) (target D (point j)) M (pZ x) pair
  intro i ip
  constructor
  ·have h:=safe.2 j kj i ip
   have v:p₀ x i=0:=by simp[x,wage,u0n,badgeLow,kj]
   have w:token D x=0:=by simp[x,token,marks_eq,badge,kj]
   simp only [M,capW,capV,bg,v,w,x,h,mul_zero,add_zero]
  simp only[x,wage] at ip
  split at ip
  ·assumption
  omega
 right
 have gp:0<varG W₀ t.tier.G a x:=Nat.pos_of_ne_zero bg
 refine ⟨Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun k _=>?_,?_⟩
 swap
 ·
  rw [home70,if_pos ⟨safe.1,one⟩,if_pos gp,safeWage79,if_pos (safe.2 j kj)]
 unfold kernel;split<;>apply Nat.cast_le.mpr<;>first | exact min_le_min (Nat.le_succ _) (Nat.le_succ _) | exact min_le_min (min_le_min (Nat.le_succ _) (Nat.le_succ _)) le_rfl
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
