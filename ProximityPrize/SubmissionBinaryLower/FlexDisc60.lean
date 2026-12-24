import ProximityPrize.SubmissionBinaryLower.FlexFan60
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertEarth51

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6407Prefix B6407Prefix.N47 B6407Prefix.Sphere47
open Darboux51.Push
namespace Twin
noncomputable def unit60 (e:ℕ):ℝ:=(if e=13 then 33 else if e=14 then 182/5 else 40)/3
noncomputable def extra60 (D:KerD45Data) (i:I) (q e:ℕ):ℝ:=
 if markFour51 D i∧q=1 then 22-unit60 e else 0
variable {s:KerD45Syzygy D} (f:Twin s)
include f
theorem m4All60 (ct:ChartNative47 D) (i:I) (hi:2≤ D.k i) (cap:D.k i≤3) (d e:ℕ) (he:13≤e) (high:e≤15)
  (div:∀j,(X-C (BinaryIRSProfile.domain i))^d∣D.gj j):
  (if 0< d then tag60 e else 0)+(if markFour51 D i then debt60 e d (deepFour54 D i d) (3≤D.k i) else 0) ≤
   tag60 e*(if i∈tags47 D then (1:ℝ) else 0)+
   unit60 e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):ℝ)-
    11*(if 3≤ D.k i then 1 else 0))+
    40*(if 3≤ D.k i then 1 else 0)+
   extra60 D i ((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)) e:=by
  let x:=BinaryIRSProfile.domain i
  let l:=X-C x
  let q:=(f.E*f.C0^2).rootMultiplicity x
  have nn:=tag60nn high
  have un:0≤unit60 e:=by unfold unit60;split_ifs<;>norm_num
  have exn:0≤extra60 D i q e:=by unfold extra60 unit60; split_ifs<;>norm_num
  have ht:(if 0< d then tag60 e else 0)≤tag60 e*(if i∈tags47 D then (1:ℝ) else 0):=by
   split_ifs with v n
   ·norm_num
   ·exact False.elim (n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,
     dvd_iff_isRoot.mp ((dvd_pow_self _ v.ne').trans (div 2))⟩))
   all_goals norm_num<;>assumption
  dsimp only[q,x] at exn
  rw[add_assoc (tag60 e*_),add_assoc (tag60 e*_)]
  refine add_le_add ht ?_
  by_cases h3:3≤ D.k i
  ·have hq:11≤ q:=f.paid51 i 11
    ((pow_dvd_pow_of_dvd (loc_factor i (AbForce48.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ i,h3⟩)) _).trans (AbForce48.peaks_both f))
   have ed:d≤1:=by
    rw[←peakOrd51 ct i (by omega)]
    exact (le_rootMultiplicity_iff D.g2_ne_zero).mpr (div 2)
   have hq':(11:ℝ)≤ q:=by exact_mod_cast hq
   dsimp only[q,x] at hq'
   rw[if_pos h3]
   refine le_trans ?_ (le_add_of_nonneg_right exn)
   rcases show d=0∨d=1 by omega with rfl|rfl<;>norm_num[debt60,unit60,h3]<;>split_ifs<;>linarith only[hq']
  rw[if_neg h3]
  by_cases m:markFour51 D i
  case neg=>
   rw[if_neg m]
   refine le_trans ?_ (le_add_of_nonneg_right exn)
   norm_num<;>positivity
  rw[if_pos m]
  by_cases hd:d=0
  ·have hq:1≤ q:=by
    refine f.paid51 i 1 ?_
    rw[pow_one]
    by_cases os:i∈off s
    ·exact dvd_mul_of_dvd_left ((loc_factor _ _ os).trans (Twin.Cool.Link.Root.Route51.off_dvd f)) _
    have inc:i∈baseFour51 s:=Finset.mem_filter.mpr
     ⟨Finset.mem_filter.mpr ⟨by
     by_contra nf
     exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,nf⟩),hi⟩,by omega,m⟩
    exact (loc_factor _ _ inc).trans f.baseFour51_dvd
   have hq':(1:ℝ)≤ q:=by exact_mod_cast hq
   dsimp only[q,x] at hq'
   rw[hd]
   by_cases one:q=1
   ·dsimp only[q,x] at one
    norm_num[debt60,extra60,unit60,m,one]<;>split_ifs<;>norm_num
   have h2:(2:ℝ)≤q:=by exact_mod_cast (by omega:2≤q)
   dsimp only[q,x] at h2
   refine le_trans ?_ (le_add_of_nonneg_right exn)
   norm_num[debt60,unit60];split_ifs<;>linarith only[h2]
  refine le_trans ?_ (le_add_of_nonneg_right exn)
  have hh:3≤ q:=f.m4Triple i hi m ((dvd_pow_self _ hd).trans (div 2))
  have ht:3*d≤ q+4:=f.m4Tall i d div
  have hq':(3:ℝ)≤ q:=by exact_mod_cast hh
  have ht':3*(d:ℝ)≤ q+4:=by exact_mod_cast ht
  dsimp only[q,x] at hq' ht'
  by_cases d1:d=1
  ·norm_num[debt60,unit60,d1,h3]<;>split_ifs<;>linarith only[hq']
  by_cases deep:deepFour54 D i d
  ·have s0:(3:ℝ)*d≤q:=by exact_mod_cast f.deepCost54 i hi d deep div
   dsimp only[q,x] at s0
   norm_num[debt60,unit60,hd,d1,deep]
   split_ifs<;>linarith only[s0]
  norm_num[debt60,unit60,hd,d1,deep]
  split_ifs<;>linarith only[hq',ht']
end Twin
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open Twin (unit60 extra60)
def excess60 (x:Option L):ℝ:=
 let z:ℝ:=zFlex60 t.tier.e
 let n:ℝ:=Fintype.card (↥t.labels)
 let p:=wage t.P t.Q (target D) (marksLow D T)
 let η:=etaFlex60 t.tier.e
 6*(z/n)*(∑i,(valueG W₀ H₀ 4 h₀ t.P t.Q x i:ℝ))+
 6*(z/n)*η*(∑i,(p x i:ℝ))+29*(token D x:ℝ)-3*(η+3)^2*(token D x:ℝ)+
 recovery60 t.tier.e*(varG W₀ t.tier.G a x:ℝ)-
 (varRes W₀ H₀ t.tier.J t.tier.e h₀ A x:ℝ)-
 3*(z/n)^2*(∑i,∑j,metricW W₀ t.tier.G H₀ a h₀ t.P t.Q p (token D) x i j)
theorem scope_eq60 (j:I) (kj:2≤ D.k j):
  let x:=some (point j)
  t.excess60 x=
  scope60 (Push.chart W₀ H₀ h₀ x) (Push.chart W₀ t.tier.J A x) t.tier.e
   (up W₀ t.P t.Q x) (dn t.Q x) (valueG W₀ H₀ 4 h₀ t.P t.Q x)
   (wage t.P t.Q (target D) (marksLow D T) x) (varG W₀ t.tier.G a x):=by
  simp only[excess60,scope60,metricW,varRes,token,marks_eq,badge,if_pos kj,Nat.cast_one,mul_one]
include NL in
theorem single60 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:KerD45Syzygy D} (f:Twin s) (j:I) (hj:2≤ D.k j):
  t.excess60 (some (point j))≤
   tag60 t.tier.e*(if j∈tags47 D then (1:ℝ) else 0)+
   unit60 t.tier.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
    11*(if 3≤ D.k j then 1 else 0))+
    40*(if 3≤ D.k j then 1 else 0)+
   extra60 D j ((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)) t.tier.e:=by
  letI:Nonempty (↥t.labels):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (point j)
  have b:=t.bench44 NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=primitiveFactor b.hn
  have p:=t.paint44 NL clear j hj fac
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.graph51 (point j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=tr_ready51 (D:=D) (ix:=ix) j hj
  have fp:0<d→((D.f0.map μ).map (shifted (point j))).map (evalRingHom 0)≠0:=by
   intro hd
   have hp:(h₀).map (shifted (point j))=C (X^d)*u:=fac
   have flat (p:BiPoly L):residue (shiftBi (point j) 0 p)=(p.map (shifted (point j))).map (evalRingHom 0):=by
    rw[shiftBi,peelShift,C_0,C_0,zero_add,comp_X]
   have pr':=t.ct.prim (point j)
   rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul] at pr'
   exact pr'.resolve_right (not_not.mpr rfl)
  have ord (np:¬3≤D.k j):¬OrdinaryOrder (N47.sf D j) 5∨¬OrdinaryOrder (N47.sh D j) 5:=
   (t.ct.two j (by omega)).2.2.2.2
  unfold N47.sf N47.sh at ord
  rw[shiftBi,shiftBi,peelShift] at ord
  have pk (peak:3≤D.k j):d≤1:=by
   have cap:=t.cap j
   rw[←peakOrd51 t.ct j (by omega)]
   exact (le_rootMultiplicity_iff D.g2_ne_zero).mpr (tr_deg51 j fac 2)
  have q:=b.quote60 NL t.tier.high fac pr p (tr_src51 j) b0 h0 (natDegree_map_le.trans t.ct.fc) fp rk y ye sl recov (3≤D.k j) ord pk
  simp only[tr_type51] at q
  simp only[tr_eval51,tr_dvd51] at q
  rw[t.scope_eq60 j hj]
  exact q.trans (f.m4All60 t.ct j hj (t.cap j) d t.tier.e t.tier.low t.tier.high (tr_deg51 j fac))
end Survey
end Field44
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.FlexDisc60
open Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
section
variable {R:Type} [CommRing R] [IsDomain R] [CharP R 2]
omit [IsDomain R] in
theorem bracket {a b u v x y δ r s:R}
  (l:x*r+a*s=δ*u) (m:y*r+b*s=δ*v) (P Q:R):
 (x*b+a*y)*(r*Q+δ*P)=δ*(a*(y*P+v*Q)+b*(x*P+u*Q)):=by
 linear_combination b*Q*l+a*Q*m-CharTwo.two_eq_zero (R:=R)*(a*b*Q*s)
theorem discriminant {a b c l m n q p r U δ ξ:R} (P Q π:R)
 (hd:δ≠0) (ha:p^2*U=δ*(a*n+c*l)) (hb:q^2*U=δ*(a*m+b*l))
 (hc:r^2*U=δ*(b*n+c*m)) (pay:p^2+q*r=δ*ξ)
 (mb:π^2∣b) (mm:π^2∣m)
 (H:π^5∣a*P^4+b*P^2*Q^2+c*Q^4)
 (F:π^5∣l*P^4+m*P^2*Q^2+n*Q^4):
 π^9∣(ξ*U*Q^4)^2:=by
 let h:=a*P^4+b*P^2*Q^2+c*Q^4
 let f:=l*P^4+m*P^2*Q^2+n*Q^4
 let k:=a*m+b*l
 have eq:(ξ*U)^2=(a*n+c*l)^2+k*(b*n+c*m):=by
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw[←mul_pow,←mul_assoc,←pay,mul_pow,add_pow_char _ _ 2,mul_pow]
  unfold k
  linear_combination (p^2*U+δ*(a*n+c*l))*ha+r^2*U*hb+δ*(a*m+b*l)*hc
 have ae:(a*n+c*l)*Q^4=(a*f+h*l)+k*(P^2*Q^2):=by
  unfold h f k
  linear_combination -CharTwo.two_eq_zero (R:=R)*(a*l*P^4+(a*m+b*l)*P^2*Q^2)
 have be:(b*n+c*m)*Q^4=(b*f+h*m)+k*P^4:=by
  unfold h f k
  linear_combination -CharTwo.two_eq_zero (R:=R)*(b*m*P^2*Q^2+(a*m+b*l)*P^4)
 have out:(ξ*U*Q^4)^2=(a*f+h*l)^2+k*(b*f+h*m)*Q^4:=by
  rw[mul_pow,eq,add_mul,←mul_pow,ae,add_pow_char _ _ 2,
   show k*(b*n+c*m)*(Q^4)^2=k*((b*n+c*m)*Q^4)*Q^4 by ring,be]
  linear_combination CharTwo.two_eq_zero (R:=R)*(k^2*P^4*Q^4)
 rw[out]
 apply dvd_add
 ·have d:π^5∣a*f+h*l:=dvd_add (dvd_mul_of_dvd_right F _) (dvd_mul_of_dvd_left H _)
  have y:=pow_dvd_pow_of_dvd d 2
  rw[←pow_mul] at y
  exact dvd_trans (pow_dvd_pow _ (by decide:9≤5*2)) y
 have u:π^2∣k:=dvd_add (dvd_mul_of_dvd_right mm _) (dvd_mul_of_dvd_left mb _)
 have v:π^7∣b*f+h*m:=by
  apply dvd_add
  ·rw[show (7:ℕ)=2+5 by decide,pow_add];exact mul_dvd_mul mb F
  rw[show (7:ℕ)=5+2 by decide,pow_add];exact mul_dvd_mul H mm
 rw[show (9:ℕ)=2+7 by decide,pow_add]
 exact dvd_mul_of_dvd_left (mul_dvd_mul u v) _
