import ProximityPrize.SubmissionBinaryLower.BinPack54
import ProximityPrize.SubmissionBinaryLower.BinPack52
import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
set_option linter.all false
set_option Elab.async false
section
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
noncomputable def uc2 (e:ℕ):ℝ:=if e=13 then 18 else 80/3
theorem uAp2 (e:ℕ):0<uc2 e:=by unfold uc2;split<;>norm_num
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

private theorem uCBR (N M src dst g z u:ℝ) (hz:(z=7 ∧ u=18) ∨ (z=89/10 ∧ u=80/3)) (pos:0<N) (le:M≤N) (gn:0≤g)
 (paid:src+M^2≤dst ∨ src≤dst ∧ u/N*M≤g):
 3*(z/N)^2*src+u/N*M≤3*(z/N)^2*dst+u*1/32+g:=by
 have up:0<u:=by rcases hz with ⟨_,rfl⟩|⟨_,rfl⟩<;>norm_num
 rcases paid with k|⟨k,b⟩
 ·have v:=mul_le_mul_of_nonneg_left k (by positivity:0≤3*(z/N)^2)
  have w:u/N*M≤3*(z/N)^2*M^2+u*1/32:=by
   rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>field_simp<;>nlinarith only [sq_nonneg (N-16*M),sq_nonneg M]
  linarith only[v,w,gn]
 have h:=mul_le_mul_of_nonneg_left k (by positivity:0≤3*(z/N)^2)
 have d:u/N*M≤u:=by field_simp;exact le
 linarith only[h,b,up]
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
   (if t.tier.e=13 then 18 else (80:ℝ)/3)/(Fintype.card (↥t.labels):ℝ)*(∑i,(wage t.P t.Q (target D) (idle70 D) x i:ℝ))≤(if t.tier.e=13 then 18 else if t.tier.e=14 then 102/5 else 27)*(c:ℝ)+19*tord (μ T) x:=by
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
  simp only[wage,one,Push.up,Push.dn,uni,taylor_eval,zero_add] at fee ⊢;exact fee
def home70 (x:Option L):ℝ:=if T=1∧zero70 D x=1 then
  if 0<varG W₀ t.tier.G a x then uc2 t.tier.e/n₀*(∑i,(pZ x i:ℝ)) else 0
  else 0
theorem uAzz (x:Option L):0≤t.home70 x:=by
 have bh:=uAp2 t.tier.e
 unfold home70
 split_ifs <;> positivity
def Safe70:Prop:=T=1∧∀j:I,D.k j=0→∀i:↥t.labels,
 pZ (some (point j)) i=1→valueG W₀ H₀ 4 h₀ t.P t.Q (some (point j)) i=0
def Gift70 (ℓ:ℕ) (gift:ℝ):Prop:=gift=0 ∨
 t.Safe70 ∧ ∃q:ℕ,gift≤8*((ℓ:ℝ)-q)-(D.n0:ℝ)/4 ∧
  ∀i:↥t.labels,(1476980:ℝ)-q≤∑j:I,((p₀ (some (point j)) i:ℝ)+(pZ (some (point j)) i:ℝ))
theorem uDhp (he:t.tier.e=13∨t.tier.e=14) (safe:t.Safe70) (x:Option L):
 3*(ueJ t.tier.e/n₀)^2*(∑i,∑j,kt (token D) x i j)+uc2 t.tier.e/n₀*(∑i,(pZ x i:ℝ))≤
 3*(ueJ t.tier.e/n₀)^2*(∑i,∑j,kt (fun u=>token D u+zero70 D u) x i j)+uc2 t.tier.e*(zero70 D x:ℝ)/32+t.home70 x:=by
 by_cases z:zero70 D x=0
 ·have p (i:↥t.labels):pZ x i=0:=by
   cases x
   ·rfl
   simp only [zero70] at z
   simp[wage,z]
  simp only[metricW,p,Nat.cast_zero,Finset.sum_const_zero,mul_zero,zero_div,add_zero,z,home70,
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
 rw [one,Nat.cast_one]
 refine uCBR _ _ _ _ _ _ _ (by rcases he with h|h <;>norm_num[ueJ,uc2,h]) n ub (t.uAzz x) ?_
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
  rw [home70,if_pos ⟨safe.1,one⟩,if_pos gp]
 unfold kernel;split<;>apply Nat.cast_le.mpr<;>first | exact min_le_min (Nat.le_succ _) (Nat.le_succ _) | exact min_le_min (min_le_min (Nat.le_succ _) (Nat.le_succ _)) le_rfl
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
section ProofsUnitRate72
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 430000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom

noncomputable def uwb (D:ubN):ℤ:=
 342964128000-1100000*((D.W_F:ℤ)-5242874)-20000*(back49 D 1 1 1:ℤ)-
  1433000*D.n0-1403000*D.n1+1346750*D.n3
def uAZQ (D:ubN):Prop:=
 0<uwb D ∧ D.n0+D.n1+D.n3≤16500 ∧
 uwb D+8000*((D.n0:ℤ)+D.n1+D.n3)≤237000000+90*(back49 D 1 1 1:ℤ) ∧
 uwb D+8000*((D.n0:ℤ)+D.n1+D.n3)≤283000000

theorem uDz6 (l c:ℕ) (ps:uAZQ D) (sm:c≤D.n0) {B:ℕ}
  (ofr:uAot l c B):
  ∃s:ℤ,udI.Ledger.uAXv D (2*(l+2081)) s (B-7651) ∧
   udI.Ledger.rate D 1 1 1 0 (l+2081) s c:=by
 obtain ⟨a,r,lr,credit,low,mid,high⟩:=ofr
 obtain ⟨base,ex,p,q⟩:=ps
 have hx:uhK D 0=0:=Nat.min_eq_left (Nat.zero_le _)
 have wh:=D.hWF_lo
 unfold wY at wh
 have facts: ∃y w:ℤ,ulC (y-a) w B c ∧
    1000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+↑(2*(l+2081))-2*1479061-1048575)≤
    1000*w+2726*((D.n0:ℤ)+D.n1+D.n3) ∧
    uwb D+8000*((D.n0:ℤ)+D.n1+D.n3)≤10000*(y-430000):=by
  by_cases g:340000≤back49 D 1 1 1
  ·refine ⟨458300,497369+2*r,high,?_,by clear * - q;omega⟩
   unfold N47.H
   unfold uwb at base
   clear * - wh g lr base
   omega
  by_cases h:170000≤back49 D 1 1 1
  ·refine ⟨456760,500460+2*r,mid,?_,by clear * - p g;omega⟩
   unfold N47.H
   unfold uwb at base
   clear * - wh h lr base
   omega
  refine ⟨455230,503551+2*r,low,?_,by clear * - p h;omega⟩
  unfold N47.H
  unfold uwb at base
  clear * - wh lr base
  omega
 obtain ⟨y,w,ticket,hw,cash⟩:=facts
 obtain ⟨N,hN,s,d,m,e,x,b,p',u1,u2,u3,u4,u5,ka,lv⟩:=
  ticket ((D.n0:ℤ)+D.n1+D.n3) (by clear * - sm;omega) (by clear * - ex;omega)
 unfold udI.Ledger.uAXv udI.Ledger.bad udI.Ledger.rate
 simp only[hx,natDegree_one]
 have bound:(targets D).card≤N:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=sumsR D
  clear * - hN u v
  omega
 refine ⟨s,⟨N,bound,d,m,e,x,b,p',u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear * - u3;omega
 ·clear * - hw u4;omega
 ·clear * - u5;omega
 clear * - cash ka sm credit
 unfold uwb at cash
 omega
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end ProofsUnitRate72

section ProofsFlexCuts60
section UnitScalarCash65
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem uDz4 (t n m v τ tags ℓ o:ℤ)
  (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<289067000000)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (wide:10*v+o≤7*t-2097166+8*(n+m))
  (half:2*ℓ≤n+2) (quarter:4*ℓ≤n+300) (on0:0≤o)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<293453000000)
  (dτ:τ≤ t)
  (bad:4300000000000≤347264128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  191500≤t∧t≤364000∧
  4484947873+38900*v+4850*o+202575*0+285442*0+54248*0+
    369075*0+63848*0+216596*ℓ+216596*0<19027*t+17054*m+99384*0+20254*n∧
  21*(ℓ+0)+8*(0+0)+2*0+4≤114300∧
  21*(ℓ+0)+8*(0+0)+2*0+4+t+4*n+2*m+2*0+4*0+0+0≤456600∧
  7143500+4*n+2*m+2*0+4*0+0+0≤7148260+t∧
  t+2*(4*n+2*m+2*0+4*0+0+0)+4*0+17*0+0≤665000:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitScalarCash65

section UnitBlendCuts60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem uDKC (t n m v τ tags ℓ o:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (wide:10*v+o≤7*t-2097166+8*(n+m))
  (pl:0≤ℓ) (on0:0≤o)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<293453000000)
  (dτ:τ≤ t)
  (δ:ℤ) (pos:0≤δ) (gl:2*ℓ≤n+δ)
  (bad:4300000000000+1600000000*δ≤347264128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  ℓ+0≤1476980∧0≤(2*(4*1048575+t-4*0-0-5*0)+4*1476980-4*ℓ-4*0+t-(317141+2*v))∧(2*(4*1048575+t-4*0-0-5*0)+4*1476980-4*ℓ-4*0+t-(317141+2*v))+8*(0+0-0)≤15100000∧
  104*(1048575+0)+24*t+80*(0+0-0)+500≤8*(2*(4*1048575+t-4*0-0-5*0)+4*1476980-4*ℓ-4*0+t-(317141+2*v))∧
  (4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+200+324*(1048575+0)+360*(0+0-0)<36*(2*(4*1048575+t-4*0-0-5*0)+4*1476980-4*ℓ-4*0+t-(317141+2*v))+23999900∧
  10000*(4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+4000000+3056400*(1048575+0)+2256800*(0+0-0)+240000*t<364000*(2*(4*1048575+t-4*0-0-5*0)+4*1476980-4*ℓ-4*0+t-(317141+2*v))∧
  2*(10000*(4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+4000000+3056400*(1048575+0)+2256800*(0+0-0)+240000*t)<2*(364000*(2*(4*1048575+t-4*0-0-5*0)+4*1476980-4*ℓ-4*0+t-(317141+2*v)))+15999*((1048575+0)-3*t-6)∧
  100*(4*(20*1048575+9*t+20*0+14-20*0-9*0-19*0)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*0-3*0-18*0-18*0-5*0-5*0))+80000+36321*(1048575+0)+32562*(0+0-0)+2400*t<4020*(2*(4*1048575+t-4*0-0-5*0)+4*1476980-4*ℓ-4*0+t-(317141+2*v))+439*(2*(1048575+0)-3*t-6):=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitBlendCuts60

section UnitFlexCuts60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem uDKE (t n m v τ tags ℓ δ:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pt:0≤ tags) (qn:ℓ≤ n)
  (cap:11*v≤7*t-2097166+8*(n+m))
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<293453000000)
  (dτ:τ≤ t)
  (cros:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ+31034*(tags-v)<293474000000)
  (sh:1000*t+1278*(2*n+m)≤315615000+1210*v)
  (cut:ℓ=0 ∨ 4*ℓ+t≤317141+2*v)
  (pos:0≤δ) (loss:2*ℓ≤n+δ)
  (gift:ℤ) (gpos:0≤gift) (pad:160*ℓ≤gift+45*n+12000) (actual:160*ℓ≤gift+45*n-40*δ+12000)
  (bad:((if n+m+v≤7707 ∧ n-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤347264128000000-1100000000*t-1450000000*n-1420000000*m+1329750000*v+
    17000000*(n+m+v)):
  (32800*t+8591*n+41471*m+1200*tags+98280*ℓ <
    39200*v+1200*τ+10082195632+135*gift) ∧
  (767295*t+783783*m+3868830*ℓ <
    734967*n+940500*v+242356622931+3750*gift) ∧
  (8393997*t+10986960*m+34312320*ℓ <
    3013040*n+12400000*v+2848134396369):=by
  split_ifs at bad with h
  ·rcases cut with cut|cut <;> refine ⟨?_,?_,?_⟩ <;>linarith
  have cases:7708≤n+m+v ∨ δ+133≤n:=by omega
  rcases cases with large|many <;> rcases cut with cut|cut <;> refine ⟨?_,?_,?_⟩ <;>linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexCuts60
end ProofsFlexCuts60

section ProofsCashTotal70
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 13000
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
namespace Survey
variable {ix b ℓ:ℕ} {r U:K[X]} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
local notation "n₀" => (Fintype.card (Subtype (·∈t.labels)):ℝ)
local notation "p₀" => (wage t.P t.Q (target D) (marksLow D T))
local notation "pZ" => (wage t.P t.Q (target D) (idle70 D))
local notation "kt" => (metricW W₀ t.tier.G H₀ a h₀ t.P t.Q p₀)
theorem uCBY (he:t.tier.e=13∨t.tier.e=14) (safe:t.Safe70):
  let z:ℝ:=ueJ t.tier.e
  let n:ℝ:=Fintype.card (↥t.labels)
  let p:=wage t.P t.Q (target D) (marksLow D T)
  let η:ℝ:=ue3 t.tier.e
  let N₀:=2097152-(D.n0:ℝ)-D.n1
  6*(z/n)*massV H₀ 4 t.Q+6*(z/n)*η*massK t.W p+29*N₀-3*(η+3)^2*N₀+
  uhc t.tier.e*(t.tier.G:ℝ)-
  ((t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ))-
  3*(z/n)^2*(3*massV H₀ 4 t.Q+2*n*t.tier.G+2*massK t.W p+n*(N₀+D.n0)+areaD W₀ t.Q)+uc2 t.tier.e/n*massK t.W pZ-uc2 t.tier.e*(D.n0:ℝ)/32 ≤
   (∑x∈places t.W,t.uk6 x)+(∑x∈places t.W,t.home70 x):=by
  intro z n p η N₀
  simp only[uk6,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
   t.totalA,t.totalG,t.totalToken]

  have pay:=Finset.sum_le_sum (s:=places t.W) (fun x _=>t.uDhp he safe x)
  have step:=t.frame.uAXq t.W t.ig t.ih p (fun u=>token D u+zero70 D u)
  simp only[Nat.cast_add,Finset.sum_add_distrib, t.totalToken,uBQZ t.W t.inc] at step
  have b:=mul_le_mul_of_nonneg_left step (by positivity:0≤3*(z/n)^2)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.sum_div,←Finset.mul_sum,uBQZ t.W t.inc] at pay
  unfold z
  unfold massK at b
  unfold massK
  dsimp only[n,N₀,p] at *
  linarith only [pay,b,t.totalRes]

theorem uj4 (sd:Joined60 D T r U ℓ t.P t.Q) (he:t.tier.e=13∨t.tier.e=14) (gift:ℝ)
 (safe:t.Safe70) (q:ℕ) (upper:gift≤8*((ℓ:ℝ)-q)-(D.n0:ℝ)/4)
 (cash:∀i:↥t.labels,(1476980:ℝ)-q≤∑j:I,((p₀ (some (point j)) i:ℝ)+(pZ (some (point j)) i:ℝ))):
 let z:=ueJ t.tier.e
 let η:=ue3 t.tier.e
 let ax:=need60 D T ℓ
 uc2 t.tier.e/8*gift+uc2 t.tier.e*(D.n0:ℝ)/32 ≤ uc2 t.tier.e/n₀*massK t.W pZ+
  (6*(z/n₀)*η-6*(z/n₀)^2)*(massK t.W p₀-n₀*ax):=by
 intro z η ax
 have b(i:↥t.labels):(1476980:ℝ)-q≤∑x∈places t.W,((p₀ x i:ℝ)+(pZ x i:ℝ)):=by
  rw[on_grid t.inc _ (by simp[wage]) (fun x off=>by simp[wage,u7v D T off,u7T D off])]
  exact cash i
 have p:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>b i)
 rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_comm] at p
 simp only [Finset.sum_add_distrib] at p
 have m:n₀*(1476980-q)≤massK t.W p₀+massK t.W pZ:=p
 have np:(70000000:ℝ)≤n₀:=by rw[Fintype.card_coe]; exact_mod_cast (show 70000000≤t.labels.card from t.n)
 have nn:0<n₀:=by linarith only[np]
 have r:uc2 t.tier.e/n₀≤6*(z/n₀)*η-6*(z/n₀)^2:=by
  rw[Fintype.card_coe] at np nn ⊢
  rcases he with e|e<;>norm_num[z,η,ueJ,ue3,uc2,e]<;>field_simp<;>linarith only[np]
 have w:=mul_le_mul_of_nonneg_right r (sub_nonneg.mpr (t.uAl0 sd))
 have up:=uAp2 t.tier.e
 have g:=mul_le_mul_of_nonneg_left m (show 0≤uc2 t.tier.e/n₀ by positivity)
 have k:uc2 t.tier.e/n₀*n₀=uc2 t.tier.e:=div_mul_cancel₀ _ nn.ne'
 dsimp only[ax]
 rw[←mul_assoc,k] at g
 have u:uc2 t.tier.e/n₀*(n₀*need60 D T ℓ)=uc2 t.tier.e*(1476980-(ℓ:ℝ)):=by
  have dz:ucL D T=0:=by rw[safe.1];simp[ucL]
  rw[←mul_assoc,k,need60,dz,Nat.cast_zero,sub_zero]
 linarith only[g,w,u,mul_le_mul_of_nonneg_left upper up.le]

theorem line70 (sd:Joined60 D T r U ℓ t.P t.Q) (he:t.tier.e=13∨t.tier.e=14) (gift budget:ℝ)
 (valid:t.Gift70 ℓ gift)
 (ax0:0≤need60 D T ℓ) (ax1:need60 D T ℓ≤1476980)
 (width:b+T.natDegree≤9360) (hht:H₀≤4576000)
 (bound:(∑x∈places t.W,t.uk6 x)+(∑x∈places t.W,t.home70 x)≤budget):
 let w:ℝ:=W₀
 let ht:ℝ:=H₀
 let z:ℝ:=ueJ t.tier.e
 let η:ℝ:=ue3 t.tier.e
 let r:ℝ:=(b:ℝ)+T.natDegree
 let ax:=need60 D T ℓ
 6*z*(ht+4*r+η*ax)-3*z^2*(w+2*r)≤
  budget-uc2 t.tier.e/8*gift-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  uhc t.tier.e*t.tier.G+
  ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
 rcases valid with rfl|⟨safe,q,upper,cash⟩
 ·rw[mul_zero,sub_zero]
  exact t.line60 _ _ ax0 ax1 (t.uAl0 sd) width hht ((le_add_of_nonneg_right
   (Finset.sum_nonneg (fun x _=>t.uAzz x))).trans bound)
 intro w ht z η r ax
 have p:=(t.uCBY he safe).trans bound
 have paid:=t.uj4 sd he gift safe q upper cash
 have ne:70000000≤n₀:=by rw[Fintype.card_coe]; exact_mod_cast (show 70000000≤t.labels.card from t.n)
 have low:0≤2097152-(D.n0:ℝ)-D.n1+D.n0:=by
  have k:=D.n_sum_eq_N
  norm_num[N] at k
  have nn:(D.n1:ℝ)≤2097152:=by exact_mod_cast (by omega:D.n1≤2097152)
  linarith
 have up:2097152-(D.n0:ℝ)-D.n1+D.n0≤2097152:=by linarith
 apply uBFV z η (Fintype.card (↥t.labels)) w ht t.tier.G _
   (n₀*ax) _ ax r _
   (by unfold z ueJ;split_ifs<;>norm_num) (by unfold z ueJ;split_ifs<;>norm_num)
   (by unfold η ue3;split_ifs<;>norm_num)
   ne (by unfold w;positivity) (by unfold ht;positivity) (by unfold ht;exact_mod_cast hht)
   (by positivity) low up ax0 ax1 (by unfold r;exact_mod_cast width) _ t.totalQ le_rfl
 ·norm_num only [massV,areaD,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at p
  unfold w ht z η ax
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only[p,paid]
 exact Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsCashTotal70

section ProofsTopFour72
set_option maxHeartbeats 1500000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push.uAQr
open scoped Classical BigOperators
open Finset
variable {I:Type} [Fintype I]
local notation "J" => Fin 14
local notation "S" => J → I
local notation "N" => (Fintype.card I:ℝ)
private def charge (k:I→I→ℝ) (x:S):ℝ:=
 (∑a,∑b∈univ.erase a,k (x a) (x b))
private theorem jump (k:I→I→ℝ) (sym:∀i j,k i j=k j i) (x:S) (a:J) (i:I):
 let row:=fun i:I=>(∑b∈univ.erase a,k i (x b))
 charge k (Function.update x a i)-charge k x=2*(row i-row (x a)):=by
 intro row
 unfold charge row
 let y:=Function.update x a i
 have u:y a=i:=Function.update_self _ _ _
 have v (b:J) (hb:b∈univ.erase a):y b=x b:=Function.update_of_ne (mem_erase.mp hb).1 _ _
 have term (b:J) (hb:b∈univ.erase a):
  (∑c∈univ.erase b,k (y b) (y c))-(∑c∈univ.erase b,k (x b) (x c))=k i (x b)-k (x a) (x b):=by
  have h:a∈univ.erase b:=mem_erase.mpr ⟨(mem_erase.mp hb).1.symm,mem_univ _⟩
  rw[v b hb,←sum_erase_add _ _ h,←sum_erase_add _ (fun c=>k (x b) (x c)) h,u]
  have eq:(∑c∈(univ.erase b).erase a,k (x b) (y c))=
      ∑c∈(univ.erase b).erase a,k (x b) (x c):=by
   refine sum_congr rfl fun c hc=>?_
   rw[v c (mem_erase.mpr ⟨(mem_erase.mp hc).1,mem_univ _⟩)]
  rw[eq,sym i,sym (x a)];ring
 have q:=sum_congr (s₁:=univ.erase a) rfl term
 rw[sum_sub_distrib,sum_sub_distrib] at q
 have r:(∑b∈univ.erase a,k (y a) (y b))=∑b∈univ.erase a,k i (x b):=by
  refine sum_congr rfl fun b hb=>?_
  rw[u,v b hb]
 have ha:a∈(univ:Finset J):=mem_univ _
 have l₁:=sum_erase_add univ (fun a=>∑b∈univ.erase a,k (y a) (y b)) ha
 have l₂:=sum_erase_add univ (fun a=>∑b∈univ.erase a,k (x a) (x b)) ha
 change charge k y-charge k x=_
 unfold charge
 linarith only[q,r,l₁,l₂]
/-- Each row of a minimizing sample has cost at most twice the number
of other columns times the mean. Normalize the row against all substitutions. -/
theorem select (pos:0<Fintype.card I) (k:I→I→ℝ) (sym:∀i j,k i j=k j i)
 (nn:∀i j,0≤k i j) (tri:∀i j l,min (k i l) (k j l)≤k i j):
 ∃x:S,∀a:J,(∑b∈univ.erase a,k (x a) (x b))≤26*(1/N)^2*(∑i,∑j,k i j):=by
 classical
 have p:0<N:=by exact_mod_cast pos
 haveI:Nonempty I:=Fintype.card_pos_iff.mp pos
 obtain ⟨x,_,opt⟩:=exists_min_image univ (charge k) univ_nonempty
 refine ⟨x,fun a=>?_⟩
 let D:=univ.erase a
 let row:=fun i:I=>∑b∈D,k i (x b)
 let r:=row (x a)
 have good(i:I):r≤row i:=by
  have z:=jump k sym x a i
  change _=2*(row i-r) at z
  linarith only[z,opt _ (mem_univ (Function.update x a i))]
 have nnk:0≤∑i,∑j,k i j:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>nn _ _
 change r≤_
 by_cases h:0<r
 case neg=>exact (le_of_not_gt h).trans (by positivity)
 let w:=fun i b=>k i (x b)/row i
 have wp (i b):0≤w i b:=div_nonneg (nn _ _) (h.le.trans (good i))
 have cap (i b):r*w i b≤k i (x b):=by
  refine (mul_le_mul_of_nonneg_right (good i) (wp i b)).trans ?_
  rw[show w i b=_ from rfl,mul_div_cancel₀ _ (h.trans_le (good i)).ne']
 have mass (i:I):(∑b∈D,w i b)=1:=by
  unfold w
  rw[←sum_div]
  exact div_self (h.trans_le (good i)).ne'
 have pay (i j:I):r*(∑b∈D,w i b*w j b)≤2*k i j:=by
  calc
   _≤∑b∈D,k i j*(w i b+w j b):=by
     rw[mul_sum]
     apply sum_le_sum
     intro b _
     rw[mul_add]
     have pn:=mul_nonneg (nn i j) (wp i b)
     have qn:=mul_nonneg (nn i j) (wp j b)
     rcases min_le_iff.mp (tri i j (x b)) with l|l
     ·rw[←mul_assoc]
      exact le_add_of_nonneg_of_le pn (mul_le_mul_of_nonneg_right ((cap i b).trans l) (wp j b))
     rw[mul_comm (w i b),←mul_assoc]
     exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ((cap j b).trans l) (wp i b)) qn
   _=2*k i j:=by rw[←mul_sum,sum_add_distrib,mass,mass];ring
 let col:=fun b=>∑i,w i b
 have csum:(∑b∈D,col b)=N:=by
  unfold col
  rw[sum_comm]
  simp[mass]
 have cs:=Finset.sum_mul_sq_le_sq_mul_sq D (fun _=> (1:ℝ)) col
 have dc:D.card=13:=by simp[D]
 simp only[one_mul,one_pow,sum_const,dc,nsmul_eq_mul,mul_one,csum] at cs
 norm_num at cs
 have sw:(∑b∈D,col b^2)=∑i,∑j,∑b∈D,w i b*w j b:=by
  unfold col
  simp only[pow_two,sum_mul,mul_sum]
  rw[sum_comm]
  exact sum_congr rfl fun i _=>by
   rw[sum_comm]
   exact sum_congr rfl fun j _=>sum_congr rfl fun b _=>mul_comm _ _
 rw[sw] at cs
 have key:=sum_le_sum (s:=univ) fun i _=>sum_le_sum (s:=univ) fun j _=>pay i j
 simp only[←mul_sum] at key
 field_simp
 linarith only[mul_le_mul_of_nonneg_left cs h.le,key]
end ProximityPrize.SubmissionBinaryLower.ucH.Push.uAQr
end
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push.uAQr
open scoped Classical BigOperators
open Finset Polynomial
local notation (priority:=high) "X" => Polynomial.X
variable {F:Type} [Field F] {J:Type} [DecidableEq J]
private theorem peel {m n:ℕ} {d p:F[X]} (lo:¬X^(m+1)∣d) (h:X^(m+n)∣d*p):X^n∣p:=by
 by_cases pn:p=0
 ·simp[pn]
 have dn:d≠0:=fun e=>lo (by simp[e])
 rw[←sub_zero (X:F[X]),←C_0,←le_rootMultiplicity_iff dn] at lo
 rw[←sub_zero (X:F[X]),←C_0,←le_rootMultiplicity_iff (mul_ne_zero dn pn),rootMultiplicity_mul (mul_ne_zero dn pn)] at h
 rw[←sub_zero (X:F[X]),←C_0,←le_rootMultiplicity_iff pn]
 omega
/-- Remove a point of maximal incident sum. The remaining divisibility
requirements each decrease by exactly the cost of the removed factor. -/
private theorem sample (f:F[X][X]) (m:ℕ) (y:J→F[X]) (d:J→J→ℕ)
 (base:∀j,X^m∣y j) (s:Finset J)
 (sep:∀i∈s,∀j∈s,i≠j→¬ X^(m+d i j+1)∣y i-y j)
 (pay:∀i∈s,X^(s.card*m+∑j∈s.erase i,d i j)∣f.eval (y i)):
 X^(s.card*m)∣f.eval 0:=by
 induction s using Finset.strongInductionOn generalizing f with
 | _ s ih=>
  rcases s.eq_empty_or_nonempty with rfl|ne
  ·simp
  obtain ⟨a,ha,big⟩:=Finset.exists_max_image s (fun i=>∑j∈s.erase i,d i j) ne
  obtain ⟨g,eq⟩:=X_sub_C_dvd_sub_C_eval (p:=f) (a:=y a)
  have id(b:F[X]):f.eval b-f.eval (y a)=(b-y a)*g.eval b:=by
   simpa only[eval_sub,eval_C,eval_mul,eval_X] using congrArg (eval b) eq
  have size:s.card*m=m+(s.erase a).card*m:=by
   rw[add_comm m,←Nat.succ_mul,Nat.succ_eq_add_one,card_erase_add_one ha]
  have hg:X^((s.erase a).card*m)∣g.eval 0:=by
   apply ih _ (erase_ssubset ha) g (fun i hi j hj=>sep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
   intro i hi
   obtain ⟨dif,im⟩:=mem_erase.mp hi
   have bb:=big i im
   have d0:=dvd_sub (pay i im) ((pow_dvd_pow _ (Nat.add_le_add_left bb _)).trans (pay a ha))
   rw[id] at d0
   have e:a∈s.erase i:=mem_erase.mpr ⟨dif.symm,ha⟩
   have ds:=sum_erase_add (s.erase i) (d i) e
   rw[erase_right_comm] at ds
   apply peel (sep i im a ha dif)
   rw[show m+d i a+((s.erase a).card*m+∑j∈(s.erase a).erase i,d i j)=
     s.card*m+∑j∈s.erase i,d i j by omega]
   exact d0
  have good:X^(s.card*m)∣f.eval (y a):=
   (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (pay a ha)
  apply (dvd_sub_left good).mp
  rw[id,size,pow_add]
  exact mul_dvd_mul (dvd_sub (dvd_zero _) (base a)) hg
private def turn72 (B:F[X][X]) (e:ℕ) : F[X][X]:=
 ∑k∈Finset.range (e+1),C (B.coeff k)*X^(e-k)
private theorem uDy3 (B:F[X][X]) (e:ℕ): (turn72 B e).eval 0=B.coeff e:=by
 rw[turn72,Finset.sum_range_succ,eval_add,eval_finsetSum,Finset.sum_eq_zero,zero_add,
  Nat.sub_self,pow_zero,mul_one,eval_C]
 intro k hk
 simp only[eval_mul,eval_C,eval_pow,eval_X,zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne',mul_zero]

private theorem uAi8 {u v:F[X]} (B:F[X][X]) (m e L:ℕ)
 (nu:u.eval 0≠0) (dv:X^m∣v) (h:X^(L)∣form B e u v):
 ∃y:F[X],X^m∣y ∧ X^(L)∣(turn72 B e).eval y ∧ X^(m+L)∣v-u*y:=by
 have cp:IsCoprime (X:F[X]) u:=irreducible_X.coprime_iff_not_dvd.mpr (by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact nu)
 obtain ⟨a,w,eq⟩:=cp.pow_left (m:=L)
 have d:X^(L)∣1-u*w:=⟨a,by linear_combination -eq⟩
 refine ⟨v*w,dvd_mul_of_dvd_left dv _,?_,?_⟩
 ·have dk (k:ℕ):X^(L)∣1-(u*w)^k:=by
   induction k with
   | zero=>simp
   | succ k ih=>
    rw[show 1-(u*w)^(k+1)=1-u*w+u*w*(1-(u*w)^k) by ring]
    exact dvd_add d (dvd_mul_of_dvd_right ih _)
  apply (dvd_sub_left (dvd_mul_of_dvd_left h (w^e))).mp
  rw[turn72,eval_finsetSum,form,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k hk=>?_
  have a:k≤e:=by simpa using Finset.mem_range.mp hk
  rw[eval_mul,eval_C,eval_pow,eval_X,
   show B.coeff k*(v*w)^(e-k)-B.coeff k*u^k*v^(e-k)*w^e=
    (B.coeff k*(v*w)^(e-k))*(1-(u*w)^k) by
     conv_lhs=>rhs;rhs;rw[←Nat.sub_add_cancel a,pow_add]
     rw[mul_pow,mul_pow];ring]
  exact dvd_mul_of_dvd_right (dk k) _
 ·rw[show v-u*(v*w)=v*(1-u*w) by ring]
  rw[pow_add]; exact mul_dvd_mul dv d

private theorem tall72 {m:ℕ} {u v s t a b:F[X]}
 (ia:X^(m)∣v-u*a) (ib:X^(m)∣t-s*b) (co:X^(m)∣b-a) : X^(m)∣u*t-v*s:=by
 rw[show u*t-v*s=u*(t-s*b)-s*(v-u*a)+(u*s)*(b-a) by ring]
 exact dvd_add (dvd_sub (dvd_mul_of_dvd_right ib _) (dvd_mul_of_dvd_right ia _))
  (dvd_mul_of_dvd_right co _)
variable {I:Type} [Fintype I]
theorem fourteen (B:F[X][X]) (U V:I→F[X]) (M:I→ℕ) (m e L:ℕ) (ht:L≤14*m)
 (pos:0<Fintype.card I) (cap:∀i,m+L≤M i)
 (nu:∀i,(U i).eval 0≠0) (dv:∀i,X^m∣V i)
 (val:∀i,X^(L)∣form B e (U i) (V i))
 (kl:∀i j,(m:ℝ)≤kernel U V M i j) (nz:B.coeff e≠0):
  (L:ℝ)≤rootMultiplicity 0 (B.coeff e)+
   26*((1/(Fintype.card I:ℝ))^2*(∑i,∑j,kernel U V M i j)-m):=by
 classical
 let N:ℝ:=Fintype.card I
 have np:0<N:=by unfold N;exact_mod_cast pos
 let c:=fun i j=>U i*V j-V i*U j
 let q:=fun i j=>if c i j=0 then min (M i) (M j)
  else min (min (M i) (M j)) (rootMultiplicity 0 (c i j))
 have qeq (i j:I):(q i j:ℝ)=kernel U V M i j:=by
  simp only[q,c,kernel];split<;>rfl
 have qs (i j:I):q i j=q j i:=by
  have e:c i j= -c j i:=by unfold c;ring
  unfold q;rw[e,min_comm (M i) (M j)];simp only[neg_eq_zero]
  split
  ·rfl
  rename_i ht
  have w:rootMultiplicity 0 (-c j i)=rootMultiplicity 0 (c j i):=by
   apply le_antisymm
   ·rw[le_rootMultiplicity_iff ht,←dvd_neg]
    exact pow_rootMultiplicity_dvd _ _
   rw[le_rootMultiplicity_iff (neg_ne_zero.mpr ht),dvd_neg]
   exact pow_rootMultiplicity_dvd _ _
  rw[w]
 have qlo (i j:I):m≤q i j:=by
  have e:=kl i j
  rw[←qeq] at e
  exact_mod_cast e
 let d:=fun i j=>q i j-m
 have de(i j:I):(d i j:ℝ)=kernel U V M i j-m:=by
  rw[←qeq,←Nat.cast_sub (qlo i j)]
 have nn (i j:I):0≤(d i j:ℝ):=by positivity
 have qchar (i j:I) (w:ℕ):w≤q i j ↔ w≤M i ∧ w≤M j ∧ X^w∣c i j:=by
  unfold q
  split
  ·rename_i h
   simp[h]
  rename_i h
  rw[le_min_iff,le_min_iff,le_rootMultiplicity_iff h,C_0,sub_zero,and_assoc]
 have tree (i j l:I):min (q i l) (q j l)≤q i j:=by
  let w:=min (q i l) (q j l)
  obtain ⟨ui,_,di⟩:=(qchar i l w).mp (min_le_left _ _)
  obtain ⟨uj,_,dj⟩:=(qchar j l w).mp (min_le_right _ _)
  refine (qchar i j w).mpr ⟨ui,uj,?_⟩
  have cp:IsCoprime (X:F[X]) (U l):=irreducible_X.coprime_iff_not_dvd.mpr (by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact nu l)
  apply cp.pow_left.dvd_of_dvd_mul_left
  rw[show U l*c i j=U j*c i l-U i*c j l by unfold c;ring]
  exact dvd_sub (dvd_mul_of_dvd_right di _) (dvd_mul_of_dvd_right dj _)
 have tri (i j l:I):min (d i l:ℝ) (d j l:ℝ)≤(d i j:ℝ):=by
  exact_mod_cast (show min (d i l) (d j l)≤d i j by unfold d;have:=tree i j l;omega)
 obtain ⟨x,good⟩:=select pos (fun i j=>(d i j:ℝ)) (by intros i j;unfold d;rw[qs]) nn tri
 have sumd:(∑i,∑j,(d i j:ℝ))=(∑i,∑j,kernel U V M i j)-N*N*m:=by
  simp only[de,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,N,mul_assoc]
 let r:=rootMultiplicity 0 (B.coeff e)
 by_contra! low
 have bound (a:Fin 14):r+(∑b∈univ.erase a,d (x a) (x b))<L:=by
  have h:=good a
  rw[sumd] at h
  rw[show 26*(1/N)^2*((∑i,∑j,kernel U V M i j)-N*N*m)=
    26*((1/N)^2*(∑i,∑j,kernel U V M i j)-m) by field_simp] at h
  exact_mod_cast (lt_of_le_of_lt (add_le_add le_rfl h) low)
 let E:=14*m-(r+1)
 have er:E+r+1=14*m:=by have:=bound 0;omega
 choose y base hit eq using fun i=>uAi8 B m e L (nu i) (dv i) (val i)
 let D:=fun a b=>d (x a) (x b)
 have sep (a b:Fin 14) (ab:a≠b):¬X^(m+D a b+1)∣y (x a)-y (x b):=by
  intro same
  have h1:D a b≤∑j∈univ.erase a,d (x a) (x j):=by
   exact single_le_sum (f:=fun j=>d (x a) (x j)) (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨ab.symm,mem_univ _⟩)
  have h2:m+D a b+1≤m+L:=by have:=bound a;omega
  have h3:X^(m+D a b+1)∣c (x b) (x a):=
   tall72 ((pow_dvd_pow _ h2).trans (eq (x b))) ((pow_dvd_pow _ h2).trans (eq (x a))) same
  have h4:m+D a b+1≤min (M (x b)) (M (x a)):=le_min (h2.trans (cap _)) (h2.trans (cap _))
  have h5:m+D a b+1≤q (x b) (x a):=by
   unfold q
   split
   ·exact h4
   rename_i hn
   refine le_min h4 ?_
   rw[le_rootMultiplicity_iff hn,C_0,sub_zero];exact h3
  rw[qs] at h5
  unfold D d at h5
  omega
 have full:X^(14*m)∣(C (X^E)*turn72 B e).eval 0:=by
  have eq:14*m=(univ:Finset (Fin 14)).card*m:=by simp
  rw[eq]
  apply sample _ _ (fun a=>y (x a)) D (fun a=>base _) _ (fun a _ b _=>sep a b)
  intro a _
  apply (pow_dvd_pow _ (show (univ:Finset (Fin 14)).card*m+(∑j∈univ.erase a,D a j)≤ E+L by
    rw[←eq];unfold D;have:=bound a;omega)).trans
  rw[eval_mul,eval_C,pow_add]
  exact mul_dvd_mul (dvd_refl _) (hit _)
 rw[eval_mul,eval_C,uDy3,←er,add_assoc,pow_add] at full
 have got: X^(r+1)∣B.coeff e:=(mul_dvd_mul_iff_left (pow_ne_zero E X_ne_zero)).mp full
 rw[←sub_zero (X:F[X]),←C_0,←le_rootMultiplicity_iff nz] at got
 exact Nat.not_succ_le_self r got
end ProximityPrize.SubmissionBinaryLower.ucH.Push.uAQr
end
end ProofsTopFour72

section ProofsFlexRebate60
section UnitFlexShared60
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
namespace Outside
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
theorem uBVd [Fintype I] [Infinite L] {z:ℝ} (pos:0< Fintype.card I)
  (ze:z=uzk e) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    ≤(if e=13 then 1/2 else 31/2)*(c:ℝ)+(if e=13 then 16 else 19)*t:=by
  exact uBVa pos (.inr ⟨ze,rfl⟩) lo hi hd bd rn hn vp qn pq fn raw
end
end Outside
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
theorem uBFw [Fintype I] [Infinite L] {z:ℝ}
  (pos:0< Fintype.card I) (ze:z=uzk e)
  (lo:13≤ e) (hi:e≤15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+uhc e*varG w G g x-
   varRes w H J e h B x-3*(z/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)
    ≤(if e=13 then 1/2 else 31/2)*(c:ℝ)+(if e=13 then 16 else 19)*tord T x:=by
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have pay:=Outside.uBVd (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x) (v:=varG w G g x) (t:=tord T x) pos ze lo hi hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn raw
  exact pay
end Frame
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
section
theorem earn60 (e:ℕ) (lo:13≤e) (hi:e≤15) (n v j u a k q c t:ℝ) (np:0<n) (jj:0≤j) (uu:0≤u)
  (te:a=n*(4*j+u)) (ke:n*n*j≤k)
  (fee:6*(uzk e/n)*a+v-q-3*(uzk e/n)^2*k≤(if e=13 then 1/2 else 31/2)*c+(if e=13 then 16 else 19)*t):
  6*(ueJ e/n)*a+v-q-3*(ueJ e/n)^2*k≤
    (if e=13 then 1/2 else 31/2)*c+(if e=13 then 16 else 19)*t+(if e=13 then 33/2 else if e=14 then 14 else 12)*u-(if e=13 then 429/16 else 44)*j:=by
  rw[te] at fee ⊢
  have p:=mul_nonneg (sq_nonneg n) jj
  have pu:=mul_nonneg (sq_nonneg n) uu
  interval_cases e <;> norm_num[ueJ,uzk] at fee ⊢ <;> field_simp at fee ⊢ <;> linarith only[p,pu,ke,fee]
end
section
open Polynomial ubi ucD uco.Grove
open scoped Classical BigOperators
variable {L:Type} [Field L] [CharP L 2] {I:Type}
theorem uBB8 {r:L[X]} (rn:r≠0) (x:L) (n:ℕ):
  rootMultiplicity x (r^n)=n*rootMultiplicity x r:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n rn) rn),ih,Nat.succ_mul]
theorem uBPw {r U f C₀ M:L[X]} (x:L) (rx:r.eval x=0)
  (cp:IsCoprime r C₀) (cm:IsCoprime r M) (fn:f≠0) (eq:C₀^4*f=r^4*U*M):
  rootMultiplicity x f=4*rootMultiplicity x r+rootMultiplicity x U:=by
  have ok (A:L[X]) (p:IsCoprime r A):A.eval x≠0:=by
    obtain ⟨a,b,e⟩:=p
    intro h
    have c:=congrArg (eval x) e
    simp only[eval_add,eval_mul,rx,h,mul_zero,add_zero,eval_one,zero_ne_one] at c
  have cn:C₀≠0:=fun h=>ok C₀ cp (by rw[h,eval_zero])
  have k:=mul_ne_zero (pow_ne_zero 4 cn) fn
  have lr:=k
  rw[eq] at k
  have rr:=left_ne_zero_of_mul k
  have rn:r≠0:=fun h=>left_ne_zero_of_mul rr (by rw[h];norm_num)
  have b:=congrArg (rootMultiplicity x) eq
  rw[rootMultiplicity_mul lr,rootMultiplicity_mul k,rootMultiplicity_mul rr,uBB8 rn,
   uBB8 cn,rootMultiplicity_eq_zero (show ¬C₀.IsRoot x from ok C₀ cp),
   rootMultiplicity_eq_zero (show ¬M.IsRoot x from ok M cm)] at b
  omega
theorem uA2m {r:L[X]} (P Q:I→ L[X]) (M:I→ℕ) (w:ℕ) (x:L)
  (mh:∀i,rootMultiplicity x r≤M i)
  (div:∀i j,r∣P i*Q j-Q i*P j) (i j:I):
  (rootMultiplicity x r:ℝ)≤kernel (up w P Q (some x)) (dn Q (some x)) M i j:=by
  have m:=le_min (mh i) (mh j)
  let V:=P i*Q j-Q i*P j
  have ee:up w P Q (some x) i*dn Q (some x) j-dn Q (some x) i*up w P Q (some x) j=
    uni 0 V (some x):=by
   change shifted x (P i)*shifted x (Q j)-shifted x (Q i)*shifted x (P j)=shifted x (P i*Q j-Q i*P j)
   rw[map_sub,map_mul,map_mul]
  rw[kernel,ee]
  split
  ·exact Nat.cast_le.mpr m
  rename_i ne
  have vn:V≠0:=fun e=>ne (by rw[e,uni,map_zero])
  rw[orderSome vn]
  exact Nat.cast_le.mpr (le_min m ((le_rootMultiplicity_iff vn).mpr
   ((pow_rootMultiplicity_dvd r x).trans (div i j))))
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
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
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
open ugW
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
include sd
theorem miss60 (x:L) (rx:(μ r).eval x=0):¬∃i,point i=x:=by
  rintro ⟨i,rfl⟩
  change (r.map ι).eval _=0 at rx
  rw[point,eval_map_apply] at rx
  exact usH sd.rc i ((_root_.map_eq_zero_iff ι (ι).injective).mp rx)
theorem ugd (x:L) (rx:(μ r).eval x=0) (i:↥t.labels):
  valueG W₀ H₀ 4 h₀ t.P t.Q (some x) i=4*ordK(x,r)+ordK(x,U):=by
  rw[valueG,up,dn,form_place _ t.frame.hc (t.frame.sheet.pd i),orderSome (t.frame.fn i)]
  obtain ⟨C₀,M,cp,cm,eq⟩:=sd.val i
  exact uBPw x rx cp cm (t.frame.fn i) eq
theorem mass60:
 (∑x∈t.W.filter (fun x=>¬token D (some x)=1),ordK(x,r))=r.natDegree:=by
  have inc:(μ r).roots.toFinset⊆t.W.filter (fun x=>¬token D (some x)=1):=by
   intro x h
   have rx:(μ r).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
   have non:0<t.labels.card:=lt_of_lt_of_le (by decide:0<70000000) t.n
   obtain ⟨y,hy⟩:=Finset.card_pos.mp non
   let i:↥t.labels:=⟨y,hy⟩
   refine Finset.mem_filter.mpr ⟨t.ih i (Multiset.mem_toFinset.mpr ((mem_roots (t.frame.fn i)).mpr ?_)),?_⟩
   ·obtain ⟨C₀,M,cp,cm,eq⟩:=sd.val i
    have h:=congrArg (eval x) eq
    rw[eval_mul,eval_pow,eval_mul,eval_mul,eval_pow,rx] at h
    have k:C₀.eval x≠0:=by
     obtain ⟨a,b,u⟩:=cp
     intro v
     have c:=congrArg (eval x) u
     simp only[eval_add,eval_mul,rx,v,mul_zero,add_zero,eval_one,zero_ne_one] at c
    change eval x _=0
    simpa only [zero_pow (by decide:4≠0),zero_mul,mul_eq_zero,or_iff_right (pow_ne_zero 4 k)] using h
   rw[token,off_marks D (t.miss60 sd x rx)];omega
  have z:=sumRoot _ (μ r) inc
  rw[coe_mapRingHom,natDegree_map] at z
  exact z
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexShared60

section UnitFlexRebate60
section EarlierProof
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I] [Infinite L]
variable {P Q:I→ L[X]} {M:I→ℕ} {B:L[X][X]}
/-- The determinant and the degree bound control the same sum of contacts. -/
theorem uBgN (n j u c v K R:ℝ) (np:0<n) (jj:0≤j) (uu:0≤u)
  (cu:c≤u) (uj:u≤j) (det:n*n*j≤K) (vol:v=0)
  (fee:6*(4/n)*(n*(4*j+u))+20/3*v-R-3*(4/n)^2*K≤0*c+28/3*0):
  6*(ueJ 14/n)*(n*(4*j+u))+uhc 14*v-R-3*(ueJ 14/n)^2*K≤
   31*u-7071/100*j:=by
  have k:j≤(1/n)^2*K:=by field_simp;linarith only[det]
  have eq (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
  have sq (q:ℝ):3*(q/n)^2*K=3*q^2*((1/n)^2*K):=by ring
  rw[eq,sq] at fee ⊢
  norm_num[ueJ,uhc] at fee k vol ⊢
  linarith only[vol,k,fee,jj,uu,cu,uj]

/-- On the denominator divisor the lost order is exactly twice its
multiplicity.  The residual contact still forces a negative contribution. -/
theorem uBgP (n j u c v K R qcost lead:ℝ) (nl:0≤lead) (tr:2317/500*min (10*j+3*u+2*v) (14*j)≤lead+121*((1/n)^2*K-j)) (vv:0≤v) (np:0<n) (jj:0≤j) (uu:0≤u)
  (cu:3*c≤3*j+qcost) (nn:0≤qcost) (uj:u≤j) (det:n*n*j≤K) (vol:v=0 ∨ 10*j+3*u+2*v≤14*(1/n)^2*K)
  (fee:6*((14/3)/n)*(n*(4*j+u))+28/3*v-R-3*((14/3)/n)^2*K≤2*c+28/3*j):
  6*(ueJ 14/n)*(n*(4*j+u))+uhc 14*v-R-3*(ueJ 14/n)^2*K≤
   (-211/2)*j+15*u+(34/5)*qcost+lead:=by
  have k:j≤(1/n)^2*K:=by field_simp;linarith only[det]
  have eq (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
  have sq (q:ℝ):3*(q/n)^2*K=3*q^2*((1/n)^2*K):=by ring
  rw[eq,sq] at fee ⊢
  norm_num[ueJ,uhc] at fee k vol ⊢
  rw[mul_min_of_nonneg _ _ (by norm_num:(0:ℝ)≤2317/500),min_le_iff] at tr
  norm_num at tr
  rcases vol with h|h <;> rcases tr with tr|tr <;> linarith only[h,k,fee,jj,uu,cu,nn,uj,nl,tr,vv]

namespace Frame
variable {w G H J e:ℕ} {g h:L[X][X]} (f:Frame w G H J e g h B P Q)
include f in
theorem pole65 (pos:0< Fintype.card I) (he:e=14)
  (x:Option L) (j u₀:ℕ) (zero:varG w G g x=0)
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
    form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0)
  (val:∀i,valueG w H 4 h P Q x i=4*j+u₀)
  (ke:(Fintype.card I:ℝ)*Fintype.card I*j≤∑i,∑l,metric w G H g h P Q p x i l):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  (c≤u₀ → u₀≤j →
   let n:ℝ:=Fintype.card I
   6*(ueJ e/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+uhc e*varG w G g x-
    varRes w H J e h B x-3*(ueJ e/n)^2*(∑i,∑l,metric w G H g h P Q p x i l)
      ≤31*u₀-7071/100*j):=by
  subst e
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ 14:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  intro cu uj N
  have sum:(∑i,(valueG w H 4 h P Q x i:ℝ))=N*(4*j+u₀):=by
   simp only[val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  rw[sum]
  refine uBgN N j u₀ c _ _ _ (by unfold N;exact_mod_cast pos) (by positivity)
   (by positivity) (by exact_mod_cast cu) (by exact_mod_cast uj) ke ?_ ?_
  ·exact_mod_cast zero
  rw[←sum]
  rw[v] at hd rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have pay:=Outside.uApu (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x)
   (v:=varG w G g x) (t:=0) (e:=14) (bound:=0) (z:=4) (rate:=20/3)
   pos ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩ (by decide) (by decide) hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn (by simpa using raw)
  simpa only[N,Nat.cast_zero,if_neg (by decide:¬(14:ℕ)=13)] using pay
include f in
theorem uC8M (pos:0< Fintype.card I) (he:e=14)
  (x:Option L) (j u₀:ℕ)
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
    X^(2*j)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0)
  (val:∀i,valueG w H 4 h P Q x i=4*j+u₀)
  (ke:(Fintype.card I:ℝ)*Fintype.card I*j≤∑i,∑l,metric w G H g h P Q p x i l):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  (∀qcost:ℝ,0≤qcost → 3*(c:ℝ)≤3*j+qcost → u₀≤j →
   ∀lead:ℝ,0≤lead →
   let n:ℝ:=Fintype.card I
   (2317/500*min (10*(j:ℝ)+3*u₀+2*varG w G g x) (14*j)≤lead+121*((1/n)^2*(∑i,∑l,metric w G H g h P Q p x i l)-j)) →
   6*(ueJ e/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+uhc e*varG w G g x-
    varRes w H J e h B x-3*(ueJ e/n)^2*(∑i,∑l,metric w G H g h P Q p x i l)
      ≤(-211/2)*j+15*u₀+(34/5)*qcost+lead):=by
  subst e
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ 14:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  intro qcost nn cu uj lead nl N alt
  have sum:(∑i,(valueG w H 4 h P Q x i:ℝ))=N*(4*j+u₀):=by
   simp only[val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  rw[sum]
  refine uBgP N j u₀ c _ _ _ qcost lead nl alt (Nat.cast_nonneg (varG w G g x)) (by unfold N;exact_mod_cast pos) (by positivity)
   (by positivity) cu nn (by exact_mod_cast uj) ke ?_ ?_
  ·by_cases zero:varG w G g x=0
   ·exact Or.inl (by rw[zero,Nat.cast_zero])
   right
   have prB:=f.posPrim x (Nat.pos_of_ne_zero zero)
   unfold metric
   rw[pe]
   have d:=uAsE (P:=up w P Q x) (Q:=dn Q x)
     (M:=capV (valueG w H 4 h P Q x) (fun _=>0) (varG w G g x))
     pos bd prB (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x)
     (10*j+3*u₀+2*varG w G g x)
     (fun i=>by rw[capV,val];omega)
     (fun i=>by
       have h0:=raw i
       rw[val,show 3*(4*j+u₀)+2*varG w G g x=2*j+(10*j+3*u₀+2*varG w G g x) by omega,
         pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at h0
       exact h0)
   dsimp only[N] at d ⊢
   push_cast at d
   linarith only[d]
  rw[←sum]
  rw[v] at hd rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have pay:=Outside.uApu (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x)
   (v:=varG w G g x) (t:=j) (e:=14) (bound:=2) (z:=14/3) (rate:=28/3)
   pos ⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩ (by decide) (by decide) hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn (by simpa using raw)
  simpa only[N,if_neg (by decide:¬(14:ℕ)=13)] using pay
end Frame
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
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
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
open ugW
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
include NL sd in
theorem uAk5 (rn:r≠0) (rt:IsCoprime r T) (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (rx:(μ r).eval x=0):
  t.net68 (some x)≤(if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+(if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*ordK(x,r):=by
  have off:=t.miss60 sd x rx
  have tx:token D (some x)=0:=by rw[token,off_marks D off]
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,wage,u7v D T off,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,fee⟩:=t.frame.uBFw n rfl t.tier.low t.tier.high (some x) (μ T)
    (t.raw NL (some x)) p px
  have ch:c≤ordK(x,U):=smallR aux x div (by rw[zapply];exact rx)
  let N:ℝ:=Fintype.card (↥t.labels)
  let a':=valueG W₀ H₀ 4 h₀ t.P t.Q (some x)
  let k:=metric W₀ t.tier.G H₀ a h₀ t.P t.Q p (some x)
  have te:(∑i,(a' i:ℝ))=N*(4*ordK(x,r)+ordK(x,U)):=by
   simp only[a',t.ugd sd x rx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  have kl (i j:↥t.labels):(ordK(x,r):ℝ)≤k i j:=by
   apply uA2m t.P t.Q _ W₀ x _ sd.det
   intro l
   rw[capV,t.ugd sd x rx l]
   omega
  have ke:N*N*ordK(x,r)≤∑i,∑j,k i j:=by
   have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
  have tz:ordK(x,T)=0:=by
    apply rootMultiplicity_eq_zero
    intro tx
    have g:=IsCoprime.map rt μ
    obtain ⟨i,j,h⟩:=g
    have f:=congrArg (eval x) h
    simp only [eval_add,eval_mul,rx,mul_zero,zero_add,eval_one] at f
    rw [show (μ T).eval x=0 from tx, mul_zero] at f
    exact zero_ne_one f
  by_cases he:t.tier.e=14
  ·have tz':tord (μ T) (some x)=0:=tz
   by_cases vp:0<varG W₀ t.tier.G a (some x)
   ·have jp:0<ordK(x,r):=(rootMultiplicity_pos (Polynomial.map_ne_zero rn)).mpr rx
    have un(i:↥t.labels):(dn t.Q (some x) i).eval 0≠0:=by
     change (taylor x (t.Q i)).eval 0≠0
     rw[taylor_eval,zero_add]
     obtain ⟨z,w,e⟩:=sd.cop i
     intro h
     have eq:=congrArg (eval x) e
     simp only [eval_add,eval_mul,rx,h,mul_zero,zero_add,eval_one] at eq
     exact zero_ne_one eq
    have det(i l:↥t.labels):X^ordK(x,r)∣up W₀ t.P t.Q (some x) i*dn t.Q (some x) l-
       dn t.Q (some x) i*up W₀ t.P t.Q (some x) l:=by
     change X^ordK(x,r)∣shifted x (t.P i)*shifted x (t.Q l)-shifted x (t.Q i)*shifted x (t.P l)
     rw[←map_mul,←map_mul,←map_sub]
     have z:=_root_.map_dvd (shifted x) ((pow_rootMultiplicity_dvd (μ r) x).trans (sd.det i l))
     rw[map_pow,map_sub,show shifted x X=X+C x by exact taylor_X x,show shifted x (C x)=C x by exact taylor_C x x,add_sub_cancel_right] at z
     exact z
    have bound:=t.frame.pole69 (f:=D.f0.map μ) NL n he x (ordK(x,r)) (ordK(x,U)) jp vp p px
      (t.ugd sd x rx) kl un det (t.top68 he) t.ct.fc t.eq
    unfold net68
    apply sub_le_iff_le_add.mpr
    unfold uk6
    simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
     Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
    simp only[metric,px] at bound
    rw[tz,Nat.cast_zero,mul_zero,add_zero]
    simp [he] at bound ⊢
    exact bound
   obtain ⟨c',dv,rate⟩:=t.frame.pole65 n he (some x) (ordK(x,r)) (ordK(x,U))
    (by omega) (by simpa only[tz',mul_zero,pow_zero,one_mul] using t.raw NL (some x)) p px
    (t.ugd sd x rx) ke
   have xu:ordK(x,U)≤ordK(x,r):=
    (le_rootMultiplicity_iff (Polynomial.map_ne_zero rn)).mpr
      ((pow_rootMultiplicity_dvd (μ U) x).trans (map_dvd μ sd.uv68))
   have bound:=rate (smallR aux x dv (by rw[zapply];exact rx)) xu
   apply (t.u7b _).trans
   unfold uk6
   simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[metric,px] at bound
   rw[tz,Nat.cast_zero,mul_zero,add_zero]
   simp [he] at bound ⊢
   exact bound
  apply (t.u7b _).trans
  simp only [if_neg he]
  have pay:=earn60 t.tier.e t.tier.low t.tier.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke fee
  have e:(if t.tier.e=13 then 1/2 else 31/2)*(c:ℝ)+(if t.tier.e=13 then 16 else 19)*tord (μ T) (some x)+
    (if t.tier.e=13 then 33/2 else if t.tier.e=14 then 14 else 12)*ordK(x,U)-(if t.tier.e=13 then 429/16 else 44)*ordK(x,r)≤
    (if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+(if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)-(if t.tier.e=13 then 429/16 else 40)*ordK(x,r):=by
   rw[show tord (μ T) (some x)=ordK(x,T) from rfl]
   have hc:(c:ℝ)≤ordK(x,U):=by exact_mod_cast ch
   have hu:0≤(ordK(x,U):ℝ):=Nat.cast_nonneg _
   have ht:0≤(ordK(x,T):ℝ):=Nat.cast_nonneg _
   rw[tz,Nat.cast_zero]
   split_ifs <;> linarith only[hc,hu,Nat.cast_nonneg (α:=ℝ) (ordK(x,r))]
  unfold uk6
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[k,metric,px] at pay
  simp only [if_neg he] at e pay
  exact pay.trans e
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexRebate60
end ProofsFlexRebate60
end
