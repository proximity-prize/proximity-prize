import ProximityPrize.SubmissionBinaryLower.FlexLowSingle60
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertContradiction51
import ProximityPrize.SubmissionBinaryLower.BlendIntake60
set_option Elab.async false
set_option linter.all false
section UnitBlendRoof60
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.Wz
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:Mt}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Yx.AUq.ATM.AeS
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:AEP (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
open udI ube ubY.Ra
attribute [local irreducible] LY
variable {s:Ra D} (f:Yx s)
include f in
theorem SUo (r t:K[X]) (Kw:∀i,D.k i<=3):
  (∑v∈udI.unJ D r t,ur3 D v)+56*D.n0+44*D.n1+198*D.n3<=
    56*2097152+69*D.n3+18*∑i∈ugY D,
      (f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=by
 let M:=Finset.univ.image x ∪ (D.APd.map ι).roots.toFinset
 have e:udI.unJ D r t⊆M:=Finset.filter_subset _ _
 apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
   (Finset.sum_le_sum_of_subset e) _) _) _).trans
 rw[EWR M Finset.subset_union_left]
 have p0 (v:L) (hv:v∈away M):ur3 D v=0:=by
  have no:¬∃i:I,x i=v:=by
   rintro ⟨i,rfl⟩
   exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  unfold ur3 Function.extend
  rw[dif_neg no]
 rw[Finset.sum_eq_zero p0,add_zero]
 let q (i:I):=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)
 have p (i:I):ur3 D (x i)+56*zero D i+44*one D i+198*three D i<=
    56+69*three D i+18*(if 2<=D.k i then q i else 0):=by
  rw[ur3,AaR.extend_apply]
  by_cases h3:3<=D.k i
  .have hq:11<=q i:=f.CqJ i 11
    ((pow_dvd_pow_of_dvd (BYm i (uhr.Bj6 D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ i,h3⟩)) _).trans (uhr.EGh f))
   have:=Kw i
   unfold u5u zero one three flag
   split_ifs<;>omega
  by_cases hi:2<=D.k i
  .by_cases m:utl D i
   .have hq:1<=q i:=by
     refine f.CqJ i 1 ?_
     rw[pow_one]
     by_cases os:i∈off s
     .exact dvd_mul_of_dvd_left ((BYm _ _ os).trans (Yx.AUq.ATM.AeS.u1a.Eq6 f)) _
     have inc:i∈FW7 s:=Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨by
      by_contra nf
      exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,nf⟩),hi⟩,by omega,m⟩
     exact (BYm _ _ inc).trans f.uAZy
    unfold u5u zero one three flag
    split_ifs<;>omega
   unfold u5u zero one three flag
   split_ifs<;>omega
  unfold u5u zero one three flag
  split_ifs<;>omega
 have c:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>p i
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Fte,Ftf,Ftg,
    Finset.sum_const,Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at c
 rw[ugY,Finset.sum_filter]
 exact c
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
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
open ube uhr vP.AAA.Reduced.uez
variable {s:Ra D} {T r U:K[X]} {ix:ℕ}
theorem IDX
  (ct:AYY D) (Kw:∀i,D.k i<=3)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix):
  (∑v∈udI.unJ D r T,ur3 D v)+56*D.n0+44*D.n1+129*D.n3+
    18*(2097166+12*r.natDegree+7*U.natDegree+18*T.natDegree+18*ix+5*YX D T+
    5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)<=56*2097152+18*(7*cost D+8*(D.n0+D.n1)):=by
  obtain ⟨m⟩:=GWI f fc tp oI ct nodes rn un ur rt cp d
  have p:=m.ASZ ∅ (by simp)
  rw[Finset.sum_empty,zero_add] at p
  have b:=m.deg
  unfold FGf at b
  have u:=IEm f H M ct (c:=0) (by simp)
  have k:=SUo f r T Kw
  clear * - p b u k
  omega
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitBlendRoof60
section UnitBlendTrim60
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
theorem Skd (N d z r G w k L budget:ℝ)
  (n:72000000<=N) (dl:0<=d) (du:d<=8) (sl:0<=z) (su:z<=4*d+18)
  (rl:0<=r) (ru:r<=10664) (wl:0<=w) (wu:w<=1053524)
  (gn:0<=G) (gl:-36120<=G-d*w) (ll:0<=L) (lu:L<=15139600) (kl:N*L<=k)
  (win:2*(z/N)*(4*(N*G+d*(N*r))+k)<=
    budget+(z/N)^2*(2*(N*G+d*(N*r))+k+(N-1)*(N*w+2*(N*r)))):
  2*z*(4*(G+d*r)+L)<=
    budget+z^2*(w+2*r)+(G-d*w)/10000+150*d+200:=by
 have nn:0<N:=by linarith
 have dn:0<=d:=by linarith
 have z1:0<=z/N:=div_nonneg sl nn.le
 have z2:z/N<=2:=(div_le_iff₀ nn).mpr (by linarith)
 have f:=mul_nonneg (sub_nonneg.mpr z2) z1
 have base:2*(z/N)*(4*(N*G+d*(N*r))+N*L)<=
    budget+(z/N)^2*(2*(N*G+d*(N*r))+N*L+N*(N*w+2*(N*r))):=by
  linarith only[win,mul_nonneg f (sub_nonneg.mpr kl),
   mul_nonneg (sq_nonneg (z/N)) (show 0<=N*w+2*(N*r) by positivity)]
 have norm:2*z*(4*(G+d*r)+L)<=budget+z^2*(w+2*r)+(z^2/N)*(2*(G+d*r)+L):=by
  field_simp at base ⊢
  linarith only[base]
 have dec:z^2/N<=(4*d+5)/1000000:=by
  apply (div_le_iff₀ nn).mpr
  have q:=mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr dl)
  have h:=mul_le_mul su su sl (by positivity)
  linarith only[q,h,mul_le_mul_of_nonneg_right n (sub_nonneg.mpr dl),n,dl]
 have prod:=mul_le_mul_of_nonneg_right dec (show 0<=2*(G+d*r)+L by positivity)
 have bot:2*(G+d*r)+L<=2*(G-d*w)+32500000:=by
  linarith only[lu,mul_le_mul_of_nonneg_left (show w+r<=1064300 by linarith) dn,du]
 have K2:=mul_le_mul_of_nonneg_left bot dn
 linarith only[norm,prod,K2,bot,mul_le_mul_of_nonneg_right du (show 0<=G-d*w+36120 by linarith),gl,dl]
structure Ihq (t w r L C:ℝ):Prop where
 lo:0<=L
 hi:L+8*r<=15100000
 slope:104*w+24*t+80*r+500<=8*L
 flat:C+200+324*w+360*r<36*L+23999900
 BKK:10000*C+4000000+3056400*w+2256800*r+240000*t<364000*L
 A5B:2*(10000*C+4000000+3056400*w+2256800*r+240000*t)<2*(364000*L)+15999*(w-3*t-6)
 AJO:100*C+80000+36321*w+32562*r+2400*t<4020*L+439*(2*w-3*t-6)
theorem G1F {t w r L C:ℝ} (X7:Ihq t w r L C)
 (N d e G J k f δ:ℝ) (hd:0<=δ) (hm:δ<=19798)
 (nn:72000000<=N) (dl:d=0\/1<=d) (du:d<=8)
 (fl:0<=f) (fr:f<=r) (ru:r<=10664) (wl:1048575<=w) (wu:w<=1053524)
 (gn:0<=G) (gl:-36120<=G-d*w) (ADK:d*w<=G \/2*(d*w)+w<=2*G+3*t+6) (em:e=2*d+14\/e=2*d+15/\2*(d*w)+2*w<=2*G+3*t+6)
 (jl:J<=2*G+13*w+3*t+5)
 (kl:N*(L+2*δ+8*f)<=k)
 (win:∀s:ℝ,2*s*(4*(N*G+d*(N*f))+k)<=
    8*(e*G+d*J-d*e*w)+C+36*δ+s^2*(2*(N*G+d*(N*f))+k+(N-1)*(N*w+2*(N*f)))):
 d=0/\G<=1000000/\G+t<=1120000/\(e<=14->2*G+3*t<=1800000):=by
 have dn:0<=d:=by rcases dl with h|h<;>linarith only[h]
 have rr:=fl.trans fr
 have ll:=X7.lo
 have small (x:ℝ) (lo:0<=x) (hi:x<=18):=
   Skd N d (4*d+x) f G w k (L+2*δ+8*f) (8*(e*G+d*J-d*e*w)+C+36*δ)
    nn dn du (by positivity) (by linarith) fl (fr.trans ru) (by linarith only [wl]) wu gn gl (by positivity)
    (by linarith only[X7.hi,fr,hm]) kl (win _)
 rcases dl with dz|dl
 .subst d
  refine ⟨rfl,?_⟩
  have el:e<=15:=by rcases em with h|⟨h,_⟩<;>linarith only[h]
  have i:=small 18 (by norm_num) le_rfl
  have b:=mul_le_mul_of_nonneg_right el gn
  have g:G<=1000000:=by linarith only[i,X7.flat,fr,b,hd]
  refine ⟨g,?_,?_⟩
  .linarith only[i,X7.BKK,fr,b,X7.hi,wu,ru,g,hd]
  intro e14
  have V7:=small 16 (by norm_num) (by norm_num)
  linarith only[V7,X7.BKK,rr,fr,X7.hi,wl,ru,g,hd,mul_le_mul_of_nonneg_right e14 gn]
 have j0:=mul_le_mul_of_nonneg_left jl dn
 have jr:=mul_le_mul_of_nonneg_left fr dn
 exfalso
 rcases em with eq|⟨eq,bg⟩
 .subst e
  have sl:0<=8*L-104*w-24*t-40-8*(1420/100-8)*r-150:=by linarith only[X7.slope,rr]
  have AY9:=small (1420/100) (by norm_num) (by norm_num)
  have delta:=mul_nonneg sl (sub_nonneg.mpr dl)
  rcases ADK with h|h
  .linarith only[AY9,X7.BKK,fr,jr,j0,delta,h,hd,mul_nonneg dn hd]
  .linarith only[AY9,X7.A5B,fr,jr,j0,delta,h,hd,mul_nonneg dn hd]
 subst e
 have sl:0<=8*L-104*w-24*t-40-8*(161/10-8)*r-150:=by linarith only[X7.slope,rr]
 have wt:3*t+6<=2*w:=by linarith only[X7.slope,X7.hi,wl,rr]
 linarith only[small (161/10) (by norm_num) (by norm_num),X7.AJO,bg,wt,fr,jr,j0,hd,mul_nonneg dn hd,
   mul_nonneg sl (sub_nonneg.mpr dl)]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
set_option maxHeartbeats 1850000
noncomputable def uw5 (t b u z ℓ J AFp MO:ℝ):ℝ:=(2*(4*1048575+t-4*b-u-5*z)+4*1476660-4*ℓ-4*J+AFp-MO+11*(b+z))
noncomputable def u94 (t n m v i b u z J hG:ℝ):ℝ:=(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-129*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))
def uu9 (AFp MO t n m v b u z i J ℓ hG limit:ℕ):Prop:=
 ℓ+J<=1476660/\Ihq t (1048575+(i:ℝ)) ((b:ℝ)+z-limit)
   (uw5 t b u z ℓ J AFp MO) (u94 t n m v i b u z J hG)
theorem u8O (AFp MO t n m v b u z i J ℓ hG limit:ℤ) (h:ℓ+J<=1476660/\0<=(2*(4*1048575+t-4*b-u-5*z)+4*1476660-4*ℓ-4*J+AFp-MO+11*(b+z))/\(2*(4*1048575+t-4*b-u-5*z)+4*1476660-4*ℓ-4*J+AFp-MO+11*(b+z))+8*(b+z-limit)<=15100000/\
  104*(1048575+i)+24*t+80*(b+z-limit)+500<=8*(2*(4*1048575+t-4*b-u-5*z)+4*1476660-4*ℓ-4*J+AFp-MO+11*(b+z))/\
  (4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-129*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+200+324*(1048575+i)+360*(b+z-limit)<36*(2*(4*1048575+t-4*b-u-5*z)+4*1476660-4*ℓ-4*J+AFp-MO+11*(b+z))+23999900/\
  10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-129*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-limit)+240000*t<364000*(2*(4*1048575+t-4*b-u-5*z)+4*1476660-4*ℓ-4*J+AFp-MO+11*(b+z))/\
  2*(10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-129*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-limit)+240000*t)<2*(364000*(2*(4*1048575+t-4*b-u-5*z)+4*1476660-4*ℓ-4*J+AFp-MO+11*(b+z)))+15999*((1048575+i)-3*t-6)/\
  100*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-129*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+80000+36321*(1048575+i)+32562*(b+z-limit)+2400*t<4020*(2*(4*1048575+t-4*b-u-5*z)+4*1476660-4*ℓ-4*J+AFp-MO+11*(b+z))+439*(2*(1048575+i)-3*t-6)):
 ℓ+J<=1476660/\Ihq t (1048575+(i:ℝ)) ((b:ℝ)+z-limit)
   (uw5 t b u z ℓ J AFp MO) (u94 t n m v i b u z J hG):=by
 rcases h with ⟨j,a,c,d,e,f,A5B,g⟩
 unfold uw5 u94
 refine ⟨j,?_,?_,?_,?_,?_,?_,?_⟩
 .exact_mod_cast a
 .exact_mod_cast c
 .exact_mod_cast d
 .exact_mod_cast e
 .exact_mod_cast f
 .exact_mod_cast A5B
 exact_mod_cast g
end ProximityPrize.SubmissionBinaryLower.ucH.Push
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open scoped Classical BigOperators
variable {L I:Type} [Field L] [CharP L 2] [Fintype I]
local notation (priority:=high) "X" => Polynomial.X
theorem SEW {AFp MO t n m v b u z i J ℓ hG limit:ℕ} (δ:ℕ) (de:δ<=4*i+2)
 {g A:L[X][X]} (c:FMz (1048575+i) (t+2) g A)
 (X7:uu9 AFp MO t n m v b u z i J ℓ hG limit)
 (sz:b+z<=10664) (ix:i<=4949)
 (Q:I->L[X]) (M:I->ℕ) (cp:ℕ) (ZU:72000000<=Fintype.card I)
 (dq:∀j,(Q j).natDegree+limit<=b+z)
 (EH9:∀j,2*(4*1048575+t)+4*1476660+AFp+2*δ+8*(Q j).natDegree+11*(b+z)<=M j+2*(4*b+u+5*z)+4*(ℓ+J)+MO)
 (charge:cp+56*n+44*m+129*v+18*(2097166+12*b+7*u+18*z+18*i+5*J+5*hG)<=
    56*2097152+18*(7*t+8*(n+m)))
 (win:∀s:ℝ,2*s*(4*CHP c.G c.d Q+(∑j,(M j:ℝ)))<=
    8*((c.e:ℝ)*c.G+c.d*c.J-c.d*c.e*(1048575+(i:ℝ)))+4*(20*1048575+9*(t:ℝ)-16*i+9*δ+14-((20*b+9*u+19*z:ℕ):ℝ))+
     (cp+121*((b:ℝ)+z))+s^2*(2*CHP c.G c.d Q+(∑j,(M j:ℝ))+Dbf (1048575+i) Q)):
 c.d=0/\c.G<=1000000/\c.G+t<=1120000/\(c.e<=14->2*c.G+3*t<=1800000):=by
 let N:ℝ:=Fintype.card I
 let f:ℝ:=(∑j,((Q j).natDegree:ℝ))/N
 have nn:72000000<=N:=by unfold N;exact_mod_cast ZU
 have np:0<N:=by linarith
 have fe:N*f=∑j,((Q j).natDegree:ℝ):=mul_div_cancel₀ _ np.ne'
 have s (j:I):((Q j).natDegree:ℝ)<=(b:ℝ)+z-limit:=
  le_sub_iff_add_le.mpr (by exact_mod_cast dq j)
 have fr:f<=(b:ℝ)+z-limit:=by
  apply (div_le_iff₀ np).mpr
  rw[mul_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N] using
    Finset.sum_le_sum (s:=Finset.univ) (fun j _=>s j)
 have a (j:I):uw5 t b u z ℓ J AFp MO+2*δ+8*((Q j).natDegree:ℝ)<=(M j:ℝ):=by
  have p:2*(4*1048575+(t:ℝ))+4*1476660+AFp+2*δ+8*(Q j).natDegree+11*((b:ℝ)+z)<=
    (M j:ℝ)+2*(4*(b:ℝ)+u+5*z)+4*((ℓ:ℝ)+J)+MO:=by exact_mod_cast EH9 j
  unfold uw5
  linarith only[p]
 have p:N*(uw5 t b u z ℓ J AFp MO+2*δ+8*f)<=∑j,(M j:ℝ):=by
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>a j)
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-fe,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw[mul_add,mul_left_comm N 8]
  exact h
 have cc:4*(20*1048575+9*(t:ℝ)-16*i+14-((20*b+9*u+19*z:ℕ):ℝ))+((cp:ℝ)+121*((b:ℝ)+z))<=u94 t n m v i b u z J hG:=by
  have q:(cp:ℝ)+56*n+44*m+129*v+18*(2097166+12*(b:ℝ)+7*u+18*z+18*i+5*J+5*hG)<=
    56*2097152+18*(7*(t:ℝ)+8*((n:ℝ)+m)):=by exact_mod_cast charge
  unfold u94
  push_cast
  linarith only[q]
 have dj:(c.d:ℝ)=0\/1<=(c.d:ℝ):=by exact_mod_cast (by omega:c.d=0\/1<=c.d)
 have ee:(c.e:ℝ)=2*c.d+14\/(c.e:ℝ)=2*c.d+15/\2*((c.d:ℝ)*(1048575+(i:ℝ)))+2*(1048575+(i:ℝ))<=2*c.G+3*t+6:=by
  have e0:=c.low
  have e1:=c.high
  exact_mod_cast (show c.e=2*c.d+14\/c.e=2*c.d+15/\2*(c.d*(1048575+i))+2*(1048575+i)<=2*c.G+3*t+6 from
    (by by_cases h:c.e=2*c.d+15;exact Or.inr ⟨h,by have:=c.bg h;omega⟩;left;omega))
 have jl:(c.J:ℝ)<=2*c.G+13*(1048575+(i:ℝ))+3*t+5:=by
  have h:=c.le
  exact_mod_cast (show c.J<=2*c.G+13*(1048575+i)+3*t+5 by omega)
 have ru:(b:ℝ)+z-limit<=10664:=by
  have k:(b:ℝ)+z<=10664:=by exact_mod_cast sz
  linarith only[k,Nat.cast_nonneg (α:=ℝ) limit]
 have h:=G1F X7.2 N c.d c.e c.G c.J _ f δ (by positivity) (by exact_mod_cast (show δ<=19798 by omega)) nn dj (by exact_mod_cast c.dm)
   (by unfold f;positivity) fr ru (by exact_mod_cast (show 1048575<=1048575+i by omega)) (by exact_mod_cast (by omega:1048575+i<=1053524))
   (by positivity) (by
     have hh:(c.d:ℝ)*(1048575+(i:ℝ))<=(c.G:ℝ)+36120:=by exact_mod_cast c.ADK.1
     linarith only[hh]) (by
     rcases c.ADK.2 with hh|hh
     .left;exact_mod_cast hh
     .right
      have h:(2:ℝ)*(c.d*(1048575+(i:ℝ)))+(1048575+(i:ℝ))<=2*c.G+3*((t:ℝ)+2):=by exact_mod_cast hh
      linarith only[h]) ee jl p
 have g:=h (by
  intro s
  have y:=win s
  have y':2*s*(4*CHP c.G c.d Q+(∑j,(M j:ℝ)))<=
    8*((c.e:ℝ)*c.G+c.d*c.J-c.d*c.e*(1048575+(i:ℝ)))+u94 t n m v i b u z J hG+36*δ+
    s^2*(2*CHP c.G c.d Q+(∑j,(M j:ℝ))+Dbf (1048575+i) Q):=by
    linarith only [y,cc]
  simpa only [CHP,Dbf,Nat.cast_add,Nat.cast_ofNat,fe] using y')
 exact_mod_cast g
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.Wz
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:Mt}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Yx.AUq.ATM.AeS
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:AEP (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
open ube
attribute [local irreducible] LY
local notation "μ" => mapRingHom ι
variable {U AtL:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix XC ℓ:ℕ}
variable (a:udI D U P S r t u g ix XC)
include NL a in
theorem M1J {limit AFp MO:ℕ} {B A:Nd L}
 (ct:AYY D) (s:Ra D) (Kw:∀i,D.k i<=3)
 (clean:∀j∈U,IsCoprime (S j) D.APd)
 (red:∀j∈U,(S j).natDegree+limit<=r.natDegree)
 (sub:AtL⊆U) (ZU:72000000<=AtL.card)
 (AA0:∀j∈AtL,4*1476660+AFp<=(∑i∈uff D (P j) (S j*t) t,uma D i)+4*(ℓ+YX D t)+MO)
 (costs:(∑v∈udI.unJ D r t,ur3 D v)+56*D.n0+44*D.n1+129*D.n3+
    18*(2097166+12*r.natDegree+7*u.natDegree+18*t.natDegree+18*ix+5*YX D t+
    5*(EuclideanDomain.gcd t (D.gj 0)).natDegree)<=56*2097152+18*(7*cost D+8*(D.n0+D.n1)))
 (X7:uu9 AFp MO (cost D) D.n0 D.n1 D.n3 r.natDegree u.natDegree t.natDegree ix
   (YX D t) ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit)
 (NB:uol (cost D) r.natDegree t.natDegree ix)
 (c:FMz (1048575+ix) (cost D+2) B A)
 (sh:A95 (1048575+ix) c.G c.J c.d c.e B A
   (fun j:↥AtL=>μ (P j)) (fun j:↥AtL=>μ (S j*t)))
 (eq:∀j:↥AtL,let y:=ψ (μ (P j))/ψ (μ (S j*t))
    V(y) (f D)=V(y) (h D)*dL.d1 y/\V(y) A=(V(y) B)^2*(V(y) (h D))^3*dL.d2 y):
 c.d=0/\c.G<=1000000/\c.G+cost D<=1120000/\(c.e<=14->2*c.G+3*cost D<=1800000):=by
 let W:=udI.unJ D r t
 let R:=μ (r*t)
 have rd:R.natDegree=r.natDegree+t.natDegree:=by
  unfold R
  rw[coe_mapRingHom,natDegree_map,natDegree_mul a.rn a.tn]
 have zR:∀v∈W,R.rootMultiplicity v=0:=by
  intro v hv
  obtain ⟨_,hr,ht⟩:=Finset.mem_filter.mp hv
  apply rootMultiplicity_eq_zero
  change (μ (r*t)).eval v≠0
  rw[map_mul,eval_mul]
  exact mul_ne_zero hr ht
 have qR (v:L) (pos:0<R.rootMultiplicity v) (j:↥AtL):
    (μ (S j*t)).rootMultiplicity v<=R.rootMultiplicity v:=by
  have x:=a.base _ (sub j.property)
  have rn:R≠0:=udI.mapped (mul_ne_zero a.rn a.tn)
  have nv:R.eval v=0:=(rootMultiplicity_pos rn).mp pos
  have sn:(μ (S j)).eval v≠0:=by
   obtain ⟨i,k,eq⟩:=(x.2.2.2.2.2.mul_right x.2.2.2.2.1).map μ
   intro h
   have c:=congrArg (eval v) eq
   unfold R at nv
   simp only[eval_add,eval_mul,h,nv,mul_zero,add_zero,eval_one,zero_ne_one] at c
  have nz:μ (S j*t)≠0:=udI.mapped (mul_ne_zero x.1 a.tn)
  rw[map_mul] at nz ⊢
  rw[rootMultiplicity_mul nz,rootMultiplicity_eq_zero (show ¬(μ (S j)).IsRoot v from sn),zero_add]
  exact (le_rootMultiplicity_iff rn).mpr ((pow_rootMultiplicity_dvd _ _).trans
    (map_dvd μ (dvd_mul_left t r)))
 have hR (j:↥AtL):R^4∣form (h D) 4 (μ (P j)) (μ (S j*t)):=by
  rw[G2m D _ _ (mul_ne_zero (a.base _ (sub j.property)).1 a.tn)]
  unfold R
  rw[<-map_pow]
  apply _root_.map_dvd μ
  rw[mul_pow]
  have WU:IsCoprime (r^4) (t^4):=a.rt.pow_left.pow_right
  apply WU.mul_dvd
  .obtain ⟨M,hm,_⟩:=a.rm _ (sub j.property)
   rw[hm,mul_assoc];exact dvd_mul_right _ _
  obtain ⟨M,hm,_⟩:=a.tm _ (sub j.property)
  rw[hm,mul_assoc];exact dvd_mul_right _ _
 have dR (j k:↥AtL):R∣μ (P j)*μ (S k*t)-μ (S j*t)*μ (P k):=by
  rw[<-map_mul,<-map_mul,<-map_sub]
  apply _root_.map_dvd μ
  by_cases z:j=k
  .rw[z,mul_comm (P k) (S k*t),sub_self];exact dvd_zero _
  have dv:=(a.pair _ (sub j.property) _ (sub k.property) (fun h=>z (Subtype.ext h))).2
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  convert mul_dvd_mul dv (dvd_refl t) using 1
  ring
 obtain ⟨δ,de,win⟩:=Rpj (P:=P) (Q:=fun j=>S j*t) (U:=AtL) NL ct s Kw ix sh c.low c.ge eq
  W (20*r.natDegree+9*u.natDegree+19*t.natDegree) (fun _ hv j hj=>a.M5y clean hv j (sub hj)) (fun j hj=>a.graph j (sub hj))
  ((Nat.add_le_add_left (by omega) _).trans a.M5z) R zR qR hR dR
 let M (j:↥AtL):=F9L D (4*1048575+cost D+δ) W (P j) (S j*t)+11*(r.natDegree+t.natDegree)
 refine SEW δ de c X7 NB.mix NB.ilo (fun j:↥AtL=>μ (S j*t)) M _ (by simpa using ZU)
    ?_ ?_ costs ?_
 .intro j
  rw[coe_mapRingHom,natDegree_map,natDegree_mul (a.base _ (sub j.property)).1 a.tn]
  have:=red _ (sub j.property)
  omega
 .intro j
  rw[coe_mapRingHom,natDegree_map]
  have k:=SMb a (sub j.property) δ (AA0 j j.property)
  unfold M W
  omega
 intro z
 rw[Nat.cast_sum]
 have w:=win z
 rw[rd,Nat.cast_add r.natDegree t.natDegree] at w
 exact w
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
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
open ugi
open ugW (A19 ALf)
theorem Im1 (U:Finset K) (P S:K->K[X]) (t:K[X]) (nn:t≠0)
 (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
 ∃V⊆U,U.card<=V.card+t.natDegree/\∀y∈V,IsCoprime t (P y):=by
 let roots:=(t.map ι).roots.toFinset
 let KG (x:L):=U.filter fun y=>ALf x (P y)=0
 have tn:t.map ι≠0:=(Polynomial.map_ne_zero_iff (ι).injective).mpr nn
 have bound (x:L) (hx:x∈roots):(KG x).card<=1:=by
  have tx:ALf x t=0:=(mem_roots tn).mp (Multiset.mem_toFinset.mp hx)
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra ne
  have a:=((A19 _ _).mp (pair i (Finset.mem_filter.mp hi).1 j
    (Finset.mem_filter.mp hj).1 ne) x).resolve_left (not_not.mpr tx)
  apply a
  rw[map_add,map_mul,map_mul,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2,
    zero_mul,zero_mul,zero_add]
 have count:roots.card<=t.natDegree:=(Multiset.toFinset_card_le _).trans
  ((card_roots' _).trans natDegree_map_le)
 have MG:(roots.biUnion KG).card<=t.natDegree:=
  (Finset.card_biUnion_le.trans (Finset.sum_le_sum bound)).trans (by simpa using count)
 refine ⟨U \ roots.biUnion KG,Finset.sdiff_subset,?_,?_⟩
 .have c:U.card<=(U \ roots.biUnion KG).card+(roots.biUnion KG).card:=
   Finset.card_le_card_sdiff_add_card
  omega
 intro i hi
 obtain ⟨hu,ne⟩:=Finset.mem_sdiff.mp hi
 apply (A19 _ _).mpr
 intro x
 by_cases tx:ALf x t=0
 .right
  intro hz
  exact ne (Finset.mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots tn).mpr tx),
   Finset.mem_filter.mpr ⟨hu,hz⟩⟩)
 .exact Or.inl tx
theorem SQV  {p q A B c T:K[X]} (D:Mt)
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q LY)
 :
  uff D p (q*T) T⊆uff D A B T:=by
   intro i hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (usH unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,<-mul_assoc,mul_comm (D.y i),mul_assoc] at a
   exact Finset.mem_filter.mpr ⟨m,tn,mul_left_cancel₀ (left_ne_zero_of_mul n) a⟩
theorem S1S {ℓ:ℕ} {p q A B c T:K[X]} (D:Mt)
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q LY)
  (many:4*1476660+cost D<=(∑i∈uff D p (q*T) T,uma D i)+4*(ℓ+YX D T)+(min (318675+D.n3) (cost D+4*D.n0+2*D.n1))):
  4*1476660+cost D<=(∑i∈uff D A B T,uma D i)+4*(ℓ+YX D T)+(min (318675+D.n3) (cost D+4*D.n0+2*D.n1)):=by
  have sub:uff D p (q*T) T⊆uff D A B T:=by
   intro i hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (usH unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,<-mul_assoc,mul_comm (D.y i),mul_assoc] at a
   exact Finset.mem_filter.mpr ⟨m,tn,mul_left_cancel₀ (left_ne_zero_of_mul n) a⟩
  exact le_trans many (Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum_of_subset sub) _) _)
end vP.AAA.Reduced.Equiv
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlendTrim60
section UnitBlendRecover60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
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
open ugi
include N NL in
theorem G3w {ℓ AB3:ℕ} (x:Pin f w g P Az) {B:K->K[X]} (ch:A0K u g B)
  (U:Finset K) (sub:U⊆u.V) (many:60000000000<=U.card)
  (inj:Set.InjOn u.ARB ↑U)
  (M:K[X])
  (ct:AYY (x.d u.z u.hz.mem).D)
  (tp:ube.uh7 (x.d u.z u.hz.mem).D v.t)
  (s:Ra (x.d u.z u.hz.mem).D)
  (k:∀i,(x.d u.z u.hz.mem).D.k i<=3)
  (DcG:∀n:ugW.Normal (x.d u.z u.hz.mem).D v.t,
    u3g (x.d u.z u.hz.mem).D v.t n.G)
  (pr:ugW (x.d u.z u.hz.mem).D U u.ASr p.r (p.r u.z) v.t M
     (uez.AKg v u.z) (2401+ℓ+YX (x.d u.z u.hz.mem).D v.t))
  (pair:∀i∈U,∀l∈U,i≠l->IsCoprime v.t (u.ASr i*p.r l+u.ASr l*p.r i))
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.APd)
  (MG:ℕ) (red:∀y∈U,MG<=(EuclideanDomain.gcd (p.r y) (u.ASr y)).natDegree)
  (X7:let D:=(x.d u.z u.hz.mem).D;uu9 (cost D) (min (318675+D.n3) (cost D+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 (p.r u.z).natDegree M.natDegree v.t.natDegree (uez.AKg v u.z)
   (YX D v.t) ℓ (EuclideanDomain.gcd v.t (D.gj 0)).natDegree MG)
  (costs:let D:=(x.d u.z u.hz.mem).D;(∑v∈udI.unJ D (p.r u.z) v.t,ur3 D v)+56*D.n0+44*D.n1+129*D.n3+
    18*(2097166+12*(p.r u.z).natDegree+7*M.natDegree+18*v.t.natDegree+18*(uez.AKg v u.z)+5*YX D v.t+
    5*(EuclideanDomain.gcd v.t (D.gj 0)).natDegree)<=56*2097152+18*(7*cost D+8*(D.n0+D.n1)))
  (AA0:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,4*1476660+cost D<=(∑i∈uff D (u.ASr y) (p.r y*v.t) v.t,uma D i)+
        4*(ℓ+YX D v.t)+(min (318675+D.n3) (cost D+4*D.n0+2*D.n1)))
  (APy:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,5*1479061+8*(MG+AB3)<=
       5*((uff D (u.ASr y) (p.r y*v.t) v.t).card+DE7 D ℓ v.t)+
       8*(EuclideanDomain.gcd (p.r y) (u.ASr y)).natDegree)
  (ok:DPb s (p.r u.z) v.t M (uez.AKg v u.z) MG ℓ AB3):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.ARB/\73000000<=V.card/\U.card<=V.card+1250000/\
   ∃A g:Nd K,BmL d D.f1 D.f0 A g 1300 V/\g.natDegree=0/\A.natDegree<=15/\(g.coeff 0).natDegree<=1000000/\(A.coeff 14).natDegree+(g.coeff 0).natDegree+cost D<=2700000/\(A.coeff 14).natDegree<=1600000/\
    (A.natDegree<=14->2*(g.coeff 0).natDegree+3*cost D<=1800000/\(A.coeff 14).natDegree<=752000):=by
  intro D
  obtain ⟨W,sw,m,A,E',G,a,C9c⟩:=STm ct tp DcG pr pair
  have n:59000000000<=W.card:=by have:=ok.AUJ.zlo;omega
  have di (y:K) (hy:y∈W):u.u6P y (A y) (E' y*v.t):=by
   obtain ⟨c,cn,cp,ea,eb⟩:=C9c y hy
   refine ⟨c,cn,cp,ea,?_⟩
   change p.r y*v.t=_
   rw[eb,mul_assoc]
  have safe (y:K) (hy:y∈W):IsCoprime (E' y) D.APd:=by
   obtain ⟨c,_,_,_,eb⟩:=C9c y hy
   exact (clean y (sw hy)).of_isCoprime_of_dvd_left ⟨c,eb.trans (mul_comm _ _)⟩
  have entire (y:K) (hy:y∈W):(E' y).natDegree+(EuclideanDomain.gcd (p.r y) (u.ASr y)).natDegree<=(p.r u.z).natDegree:=by
   obtain ⟨c,cn,_,ea,eb⟩:=C9c y hy
   let h:=EuclideanDomain.gcd (p.r y) (u.ASr y)
   have ha:h∣c*A y:=by rw[<-ea];exact EuclideanDomain.gcd_dvd_right _ _
   have hb:h∣c*E' y:=by rw[<-eb];exact EuclideanDomain.gcd_dvd_left _ _
   have hc:h∣c:=by
     obtain ⟨m,n,eq⟩:=a.WU y hy
     have w:=dvd_add (dvd_mul_of_dvd_right ha m) (dvd_mul_of_dvd_right hb n)
     rwa [show m*(c*A y)+n*(c*E' y)=c*(m*A y+n*E' y) by ring,eq,mul_one] at w
   have lm:=natDegree_le_of_dvd hc cn
   unfold h at lm
   have dd:=(pr.base y (sw hy)).2.1
   rw[eb,natDegree_mul cn (a.base y hy).1] at dd
   omega
  have Kw (y:K) (hy:y∈W):(E' y).natDegree+MG<=(p.r u.z).natDegree:=
   (Nat.add_le_add_left (red y (sw hy)) _).trans (entire y hy)
  have DcE (y:K) (hy:y∈W):5*1479061+8*(MG+AB3)+8*(E' y).natDegree<=
        5*((uff D (A y) (E' y*v.t) v.t).card+DE7 D ℓ v.t)+8*(p.r u.z).natDegree:=by
   obtain ⟨l,_,_,ea,eb⟩:=di y hy
   have step:=Finset.card_le_card (SQV D ea (show p.r y*v.t=l*(E' y*v.t) from eb)
    (pr.base y (sw hy)).2.2.1)
   have RA:=APy y (sw hy)
   have vK:=entire y hy
   clear * - step RA vK
   dsimp only [D] at*
   omega
  obtain ⟨V,sv,mv,B9M,APc,XY,Abh,ad,bd⟩:=u.Si5 N NL x ch tp W (sw.trans sub) n (inj.mono (show (↑W:Set K)⊆↑U from sw))
    A E' di M G ct s k a safe MG Kw DcE ok
  change BmL d D.f1 D.f0 APc XY 1300 V at Abh
  obtain ⟨T,ts,nt,tracked⟩:=Abh.clean
  have iw:=inj.mono (show (↑W:Set K)⊆↑U from sw)
  obtain ⟨ARw,ys₁,cy,ys'⟩:=ABT iw (ts.trans sv)
  obtain ⟨Ws,yy,ny,pure⟩:=Im1 ARw u.ASr p.r v.t a.tn (fun i hi j hj=>
   pair i (sw (ys₁ hi)) j (sw (ys₁ hj)))
  have ys:=yy.trans ys₁
  have ZU:72000000<=Ws.card:=by have:=ok.AUJ.zlo;omega
  let R:=fun i:↥Ws=>μ (A i)
  let S':=fun i:↥Ws=>μ (E' i*v.t)
  let y:=fun i:↥Ws=>ψ (R i)/ψ (S' i)
  have valid (i:↥Ws):=u.u93 (sub (sw (ys i.property))) (di i (ys i.property))
  have up (i:↥Ws):
    y i=BU8 K L (u.ARB i)/\
    V(y i) (XY.map μ)≠0/\
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i)/\
    V(y i) (APc.map μ)=(V(y i) (XY.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   Iix N NL (valid i).2.1 (valid i).1 (u.FpU N x (sub (sw (ys i.property))))
    (tracked _ (ys' i (yy i.property)))
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have gn:XY.map μ≠0:=fun z=>Abh.oI.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
  obtain ⟨c,ctop⟩:=LJU gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
    (show 1048575<=1048575+uez.AKg v u.z from Nat.le_add_right _ _)
    (show cost D+2<=373602 from Nat.add_le_add_right ok.AUJ.thi 2)
  have sh:A95 (1048575+uez.AKg v u.z) c.G c.J c.d c.e (XY.map μ) (APc.map μ) R S':=by
   refine c.assemble Abh.oI.gn Abh.rel
    (fun i=>(_root_.map_ne_zero_iff μ mi).mpr (valid i).2.1)
    ?_ ?_ (fun i=>(up i).2.1) ?_
   .intro i
    obtain ⟨l,_,_,ea,_⟩:=di i (ys i.property)
    have WU:IsCoprime (A i) v.t:=(pure i i.property).symm.of_isCoprime_of_dvd_left
      ⟨l,ea.trans (mul_comm _ _)⟩
    exact ((a.WU i (ys i.property)).mul_right WU).map μ
   .intro i
    change ((A i).map ι).natDegree<=_+((E' i*v.t).map ι).natDegree
    rw[natDegree_map,natDegree_map]
    exact (valid i).2.2
   intro i j e
   change y i=y j at e
   rw[(up i).1,(up j).1] at e
   exact Subtype.ext (iw (ys i.property) (ys j.property) ((BU8 K L).injective e))
  have better (i:K) (hi:i∈Ws):4*1476660+cost D<=
     (∑j∈uff D (A i) (E' i*v.t) v.t,uma D j)+4*(ℓ+YX D v.t)+(min (318675+D.n3) (cost D+4*D.n0+2*D.n1)):=by
   obtain ⟨l,_,_,ea,eb⟩:=di i (ys hi)
   exact S1S (ℓ:=ℓ) D ea (show p.r i*v.t=l*(E' i*v.t) from eb)
    (pr.base i (sw (ys hi))).2.2.1 (AA0 _ (sw (ys hi)))
  obtain ⟨h,sg,shh,s14⟩:=M1J NL a ct s k safe Kw ys ZU better costs X7 ok.AUJ c sh
   (fun i=>(up i).2.2)
  have ad':=c.gd
  have bd':=c.bd.trans c.high
  rw[natDegree_map_eq_of_injective mi,h] at ad' bd'
  refine ⟨V,sv.trans (Finset.image_mono _ sw),mv,by have:=ok.AUJ.zlo;omega,APc,XY,Abh,Nat.eq_zero_of_le_zero ad',bd',?_⟩
  have alpha:(XY.coeff 0).natDegree<=c.G:=by
   by_cases na:XY.coeff 0=0
   .rw[na,natDegree_zero];exact Nat.zero_le _
   have nz:(XY.map μ).coeff 0≠0:=by
    rw[coeff_map];exact (_root_.map_ne_zero_iff μ mi).mpr na
   have z:=c.gc 0 nz
   rw[coeff_map,zero_mul,add_zero,coe_mapRingHom,natDegree_map] at z
   exact z
  have tight76 (ba:APc.natDegree<=14):2*c.G+3*cost D<=1800000:=
    s14 (ctop (natDegree_map_le.trans ba) h)
  dsimp only [D] at tight76
  refine ⟨alpha.trans sg,?_⟩
  dsimp only [D]
  have K3:=ok.AUJ.thi
  by_cases top:APc.coeff 14=0
  .rw[top,natDegree_zero]
   refine ⟨by omega,by omega,fun ba=>?_⟩
   have:=tight76 ba
   omega
  have nz:(APc.map μ).coeff 14≠0:=by
   rw[coeff_map];exact (_root_.map_ne_zero_iff μ mi).mpr top
  have z:=c.bc 14 nz
  rw[coeff_map,coe_mapRingHom,natDegree_map] at z
  have le:=c.le
  dsimp only [D] at le
  refine ⟨by omega,by omega,fun ba=>?_⟩
  have:=tight76 ba
  omega
end vP.AAA.Reduced.Equiv
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlendRecover60
