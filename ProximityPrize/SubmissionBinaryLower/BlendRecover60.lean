import ProximityPrize.SubmissionBinaryLower.FlexLowSingle60
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertContradiction51
import ProximityPrize.SubmissionBinaryLower.BlendIntake60
set_option Elab.async false
set_option linter.all false
section UnitBlendRoof60
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Gy.Od.ug1
open Gy.Push
open Gy.Push.a2E
open ME jZ lY.pX
attribute [local irreducible] jF
variable {s:pX D} (f:DF s)
include f in
lemma ioe:
 (ME.aO7 D).card+10*D.n3<=∑i∈ugY D,(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=by
 let q (i:I):=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)
 have n:ME.aO7 D⊆ugY D:=fun i b=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp b).2.1⟩
 have p (i:I) (hi0:i∈ME.aO7 D):1<=q i:=by
  obtain⟨_,b,a⟩:=Finset.mem_filter.mp hi0
  by_cases g:3<=D.k i
  ·have e:11<=q i:=f.aRk i 11
    ((pow_dvd_pow_of_dvd (atn i (uhr.aAh D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ i,g⟩)) _).trans (uhr.bsk f))
   omega
  ·have m:=gaj i a
   have e:1<=q i:=by
     refine f.aRk i 1 ?_
     rw[pow_one]
     by_cases j:i∈off s
     .exact dvd_mul_of_dvd_left ((atn _ _ j).trans (DF.acG.acd.afC.u1a.bPO f)) _
     have h:i∈b9Z s:=Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨by
      by_contra l
      exact j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,l⟩),b⟩,by omega,m⟩
     exact(atn _ _ h).trans f.cpI
   exact e
 have m (i:I):(if 2<=D.k i/\Oi (TK.sh D i) 4 then 1 else 0)+10*three D i<=
     if 2<=D.k i then q i else 0:=by
  by_cases g:3<=D.k i
  .have e:11<=q i:=f.aRk i 11
    ((pow_dvd_pow_of_dvd (atn i (uhr.aAh D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ i,g⟩)) _).trans (uhr.bsk f))
   unfold three flag;split_ifs<;>omega
  by_cases d:2<=D.k i/\Oi (TK.sh D i) 4
  .have e:=p i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)
   unfold three flag;split_ifs<;>omega
  rw[if_neg d]
  unfold three flag;split_ifs<;>omega
 have c:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>m i
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,b5b,<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one] at c
 exact c
include f in
lemma l8s (r t:K[X]) (cap:∀i,D.k i<=3):
  (∑v∈ME.unJ D r t,ur3 D v)+56*D.n0+44*D.n1+198*D.n3 <=
    56*2097152+100*D.n3+18*∑i∈ugY D,
      (f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=by
 let M:=Finset.univ.image x ∪ (D.ResY.map ι).roots.toFinset
 have e:ME.unJ D r t⊆M:=Finset.filter_subset _ _
 apply(Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
   (Finset.sum_le_sum_of_subset e) _) _) _).trans
 rw[bOL M Finset.subset_union_left]
 have n (v:L) (hv:v∈away M):ur3 D v=0:=by
  have l:¬∃i:I,x i=v:=by
   rintro⟨i,rfl⟩
   exact(Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  unfold ur3 Function.extend
  rw[dif_neg l]
 rw[Finset.sum_eq_zero n,add_zero]
 let q (i:I):=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)
 have p (i:I):ur3 D (x i)+56*zero D i+44*one D i+198*three D i<=
    56+100*three D i+18*(if 2<=D.k i then q i else 0):=by
  rw[ur3,aer.extend_apply]
  by_cases g:3<=D.k i
  ·have h:11<=q i:=f.aRk i 11
    ((pow_dvd_pow_of_dvd (atn i (uhr.aAh D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ i,g⟩)) _).trans (uhr.bsk f))
   have:=cap i
   unfold u5u zero one three flag
   split_ifs<;>omega
  by_cases b:2<=D.k i
  ·by_cases m:utl D i
   ·have h:1<=q i:=by
     refine f.aRk i 1 ?_
     rw[pow_one]
     by_cases d:i∈off s
     ·exact dvd_mul_of_dvd_left ((atn _ _ d).trans (DF.acG.acd.afC.u1a.bPO f)) _
     have a:i∈b9Z s:=Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨by
      by_contra j
      exact d (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,j⟩),b⟩,by omega,m⟩
     exact(atn _ _ a).trans f.cpI
    unfold u5u zero one three flag
    split_ifs<;>omega
   unfold u5u zero one three flag
   split_ifs<;>omega
  unfold u5u zero one three flag
  split_ifs<;>omega
 have c:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>p i
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ch6,b5a,b5b,
    Finset.sum_const,Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at c
 rw[ugY,Finset.sum_filter]
 exact c
end ugI
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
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
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
open jZ uhr HE.Iu.NO.uez
variable {s:pX D} {T r U:K[X]} {ix:ℕ}
lemma fNT
 (g:adH D)
 (f:DF s) (j:f.C0.derivative=0) (o:uh7 D T) (e:aDZ D T)
 (a:∀i:I,D.k i=1-> T.eval (BinaryIRSProfile.domain i)=0-> Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
 (l:r≠0) (q:U≠0) (t:U∣r^98000) (n:IsCoprime r T) (h:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix):
 12*(r.natDegree:ℤ)+7*U.natDegree+18*T.natDegree+18*ix+5*(Df D T:ℤ)+
  5*((EuclideanDomain.gcd T (D.gj 0)).natDegree:ℤ)+(ME.aO7 D).card+10*(D.n3:ℤ)<=
   7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 obtain⟨m⟩:=cvv f j o e g a l q t n h d
 have p:=m.aiz ∅ (by simp)
 rw[Finset.sum_empty,zero_add] at p
 have b:=m.deg
 unfold b03 at b
 have u:=cNn f H M g (c:=0) (by simp)
 have k:=ioe f
 clear*-p b u k
 omega
lemma ehC
 (g:adH D) (cap:∀i,D.k i<=3)
 (f:DF s) (j:f.C0.derivative=0) (o:uh7 D T) (e:aDZ D T)
 (a:∀i:I,D.k i=1-> T.eval (BinaryIRSProfile.domain i)=0-> Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
 (l:r≠0) (q:U≠0) (t:U∣r^98000) (n:IsCoprime r T) (h:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix):
 (∑v∈ME.unJ D r T,ur3 D v)+56*D.n0+44*D.n1+98*D.n3+
  18*(2097166+12*r.natDegree+7*U.natDegree+18*T.natDegree+18*ix+5*Df D T+
  5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)<=56*2097152+18*(7*cost D+8*(D.n0+D.n1)):=by
 obtain⟨m⟩:=cvv f j o e g a l q t n h d
 have p:=m.aiz ∅ (by simp)
 rw[Finset.sum_empty,zero_add] at p
 have b:=m.deg
 unfold b03 at b
 have u:=cNn f H M g (c:=0) (by simp)
 have k:=l8s f r T cap
 clear*-p b u k
 omega
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitBlendRoof60
section UnitBlendTrim60
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
lemma ml0 (N d z r G w k L a:ℝ)
  (n:72000000<=N) (l:0<=d) (du:d<=8) (t:0<=z) (u:z<=4*d+18)
  (H:0<=r) (J:r<=11650) (M:0<=w) (O:w<=1053875)
  (D:0<=G) (v:-46916<=G-d*w) (E:0<=L) (A:L<=15198000) (x:N*L<=k)
  (p:2*(z/N)*(4*(N*G+d*(N*r))+k) <=
    a+(z/N)^2*(2*(N*G+d*(N*r))+k+(N-1)*(N*w+2*(N*r)))):
  2*z*(4*(G+d*r)+L) <=
    a+z^2*(w+2*r)+(G-d*w)/10000+150*d+200:=by
 have o:0< N:=by linarith
 have s:0<=d:=by linarith
 have B:0<=z/N:=div_nonneg t o.le
 have C:z/N<=2:=(div_le_iff₀ o).mpr (by linarith)
 have f:=mul_nonneg (sub_nonneg.mpr C) B
 have b:2*(z/N)*(4*(N*G+d*(N*r))+N*L) <=
    a+(z/N)^2*(2*(N*G+d*(N*r))+N*L+N*(N*w+2*(N*r))):=by
  linarith only[p,mul_nonneg f (sub_nonneg.mpr x),
   mul_nonneg (sq_nonneg (z/N)) (show 0<=N*w+2*(N*r) by positivity)]
 have g:2*z*(4*(G+d*r)+L)<=a+z^2*(w+2*r)+(z^2/N)*(2*(G+d*r)+L):=by
  field_simp at b ⊢
  linarith only[b]
 have m:z^2/N<=(4*d+5)/1000000:=by
  apply(div_le_iff₀ o).mpr
  have q:=mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr l)
  have h:=mul_le_mul u u t (by positivity)
  linarith only[q,h,mul_le_mul_of_nonneg_right n (sub_nonneg.mpr l),n,l]
 have j:=mul_le_mul_of_nonneg_right m (show 0<=2*(G+d*r)+L by positivity)
 have c:2*(G+d*r)+L<=2*(G-d*w)+32500000:=by
  linarith only[A,mul_le_mul_of_nonneg_left (show w+r<=1065600 by linarith) s,du]
 have e:=mul_le_mul_of_nonneg_left c s
 linarith only[g,j,e,c,mul_le_mul_of_nonneg_right du (show 0<=G-d*w+46916 by linarith),v,l]
structure exJ (t w r L C:ℝ):Prop where
 short81:r<=11000
 firm81:C+300+256*w+256*r+24*t<32*L+14400000
 lo:0<=L
 hi:L+8*r<=15155000
 slope:104*w+24*t+80*r+500<=8*L
 flat:C+200+324*w+360*r<36*L+23999900
 aLc:10000*C+4000000+3022464*w+2198528*r+240000*t<361600*L
 a1I:2*(10000*C+4000000+3050724*w+2247048*r+240000*t)<2*(363600*L)+14399*(w-3*t-6)
 afX:100*C+80000+36321*w+32562*r+2400*t<4020*L+439*(2*w-3*t-6)
lemma dg5 {t w r L C:ℝ} (a:exJ t w r L C)
 (N d e G J k f δ:ℝ) (o:0<=δ) (hm:δ<=21202)
 (nn:72000000<=N) (q:d=0\/1<=d) (du:d<=8)
 (T:0<=f) (n:f<=r) (M:r<=11650) (R:1048575<=w) (U:w<=1053875)
 (D:0<=G) (gl:-46916<=G-d*w) (v:d*w<=G\/2*(d*w)+w<=2*G+3*t+6) (S:e=2*d+14\/e=2*d+15/\2*(d*w)+2*w<=2*G+3*t+6)
 (jl:J<=2*G+13*w+3*t+5)
 (kl:N*(L+2*δ+8*f)<=k)
 (Q:∀s:ℝ,2*s*(4*(N*G+d*(N*f))+k)<=
    8*(e*G+d*J-d*e*w)+C+36*δ+s^2*(2*(N*G+d*(N*f))+k+(N-1)*(N*w+2*(N*f)))):
 d=0/\G<=1000000/\G+t<=1122000/\(e<=14->2*G+3*t<=1800000):=by
 have u:0<=d:=by rcases q with h|h<;>linarith only[h]
 have A:=T.trans n
 have ll:=a.lo
 have c (x:ℝ) (lo:0<=x) (hi:x<=18):=
   ml0 N d (4*d+x) f G w k (L+2*δ+8*f) (8*(e*G+d*J-d*e*w)+C+36*δ)
    nn u du (by positivity) (by linarith) T (n.trans M) (by linarith only[R]) U D gl (by positivity)
    (by linarith only[a.hi,n,hm]) kl (Q _)
 rcases q with dz|q
 ·subst d
  refine⟨rfl,?_⟩
  have W:e<=15:=by rcases S with h|⟨h,_⟩<;>linarith only[h]
  have i:=c 18 (by norm_num) le_rfl
  have b:=mul_le_mul_of_nonneg_right W D
  have g:G<=1000000:=by linarith only[i,a.flat,n,b,o]
  refine⟨g,?_,?_⟩
  ·linarith only[i,a.aLc,n,b,a.hi,U,M,g,o,a.short81]
  intro B
  have P:=c 16 (by norm_num) (by norm_num)
  linarith only[P,a.aLc,A,n,a.hi,R,M,g,o,mul_le_mul_of_nonneg_right B D,a.firm81]
 have E:=mul_le_mul_of_nonneg_left jl u
 have H:=mul_le_mul_of_nonneg_left n u
 exfalso
 rcases S with F|⟨F,V⟩
 ·subst e
  have O:0<=8*L-104*w-24*t-40-8*(1408/100-8)*r-150:=by linarith only[a.slope,A]
  have z:=c (1408/100) (by norm_num) (by norm_num)
  have p:=mul_nonneg O (sub_nonneg.mpr q)
  rcases v with h|h
  ·linarith only[z,a.aLc,n,H,E,p,h,o,mul_nonneg u o]
  ·have l:0<=8*L-104*w-24*t-40-8*(1418/100-8)*r-150:=by linarith only[a.slope,A]
   have m:=c (1418/100) (by norm_num) (by norm_num)
   have j:=mul_nonneg l (sub_nonneg.mpr q)
   linarith only[m,a.a1I,n,H,E,j,h,o,mul_nonneg u o]
 subst e
 have O:0<=8*L-104*w-24*t-40-8*(161/10-8)*r-150:=by linarith only[a.slope,A]
 have wt:3*t+6<=2*w:=by linarith only[a.slope,a.hi,R,A]
 linarith only[c (161/10) (by norm_num) (by norm_num),a.afX,V,wt,n,H,E,o,mul_nonneg u o,
   mul_nonneg O (sub_nonneg.mpr q)]
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
set_option maxHeartbeats 1850000
noncomputable def uw5 (t b u z ℓ J OT kO:ℝ):ℝ:=(2*(4*1048575+t-4*b-u-5*z)+4*1476421-4*ℓ-4*J+OT-kO+11*(b+z))
noncomputable def u94 (t n m v i b u z J a:ℝ):ℝ:=(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-98*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*a)+121*(b+z))
def uu9 (OT kO t n m v b u z i J ℓ a limit:ℕ):Prop:=
 ℓ+J<=1476421/\exJ t (1048575+(i:ℝ)) ((b:ℝ)+z-limit)
  (uw5 t b u z ℓ J OT kO) (u94 t n m v i b u z J a)
lemma u8O (OT kO t n m v b u z i J ℓ k limit:ℤ) (h:b+z-limit<=11000/\(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-98*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*k)+121*(b+z))+300+256*(1048575+i)+256*(b+z-limit)+24*t<32*(2*(4*1048575+t-4*b-u-5*z)+4*1476421-4*ℓ-4*J+OT-kO+11*(b+z))+14400000/\ℓ+J<=1476421/\0<=(2*(4*1048575+t-4*b-u-5*z)+4*1476421-4*ℓ-4*J+OT-kO+11*(b+z))/\(2*(4*1048575+t-4*b-u-5*z)+4*1476421-4*ℓ-4*J+OT-kO+11*(b+z))+8*(b+z-limit)<=15155000/\
  104*(1048575+i)+24*t+80*(b+z-limit)+500<=8*(2*(4*1048575+t-4*b-u-5*z)+4*1476421-4*ℓ-4*J+OT-kO+11*(b+z))/\
  (4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-98*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*k)+121*(b+z))+200+324*(1048575+i)+360*(b+z-limit)<36*(2*(4*1048575+t-4*b-u-5*z)+4*1476421-4*ℓ-4*J+OT-kO+11*(b+z))+23999900/\
  10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-98*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*k)+121*(b+z))+4000000+3022464*(1048575+i)+2198528*(b+z-limit)+240000*t<361600*(2*(4*1048575+t-4*b-u-5*z)+4*1476421-4*ℓ-4*J+OT-kO+11*(b+z))/\
  2*(10000*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-98*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*k)+121*(b+z))+4000000+3050724*(1048575+i)+2247048*(b+z-limit)+240000*t)<2*(363600*(2*(4*1048575+t-4*b-u-5*z)+4*1476421-4*ℓ-4*J+OT-kO+11*(b+z)))+14399*((1048575+i)-3*t-6)/\
  100*(4*(20*1048575+9*t-16*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-98*v+18*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*k)+121*(b+z))+80000+36321*(1048575+i)+32562*(b+z-limit)+2400*t<4020*(2*(4*1048575+t-4*b-u-5*z)+4*1476421-4*ℓ-4*J+OT-kO+11*(b+z))+439*(2*(1048575+i)-3*t-6)):
 ℓ+J<=1476421/\exJ t (1048575+(i:ℝ)) ((b:ℝ)+z-limit)
   (uw5 t b u z ℓ J OT kO) (u94 t n m v i b u z J k):=by
 rcases h with ⟨p,o,j,a,c,d,e,f,l,g⟩
 unfold uw5 u94
 refine⟨j,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast p
 ·exact_mod_cast o
 ·exact_mod_cast a
 ·exact_mod_cast c
 ·exact_mod_cast d
 ·exact_mod_cast e
 ·exact_mod_cast f
 ·exact_mod_cast l
 exact_mod_cast g
end ProximityPrize.SubmissionBinaryLower.Gy.Push
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open scoped Classical BigOperators
variable {L I:Type} [Field L] [CharP L 2] [Fintype I]
local notation (priority:=high) "X" => Polynomial.X
lemma lPY {OT kO t n m v b u z i J ℓ x limit:ℕ} (δ:ℕ) (de:δ<=4*i+2)
 {g A:L[X][X]} (c:cqv (1048575+i) (t+2) g A)
 (w:uu9 OT kO t n m v b u z i J ℓ x limit)
 (F:b+z<=11650) (ix:i<=5300)
 (Q:I-> L[X]) (M:I->ℕ) (C:ℕ) (r:72000000<=Fintype.card I)
 (R:∀j,(Q j).natDegree+limit<=b+z)
 (o:∀j,2*(4*1048575+t)+4*1476421+OT+2*δ+8*(Q j).natDegree+11*(b+z)<=M j+2*(4*b+u+5*z)+4*(ℓ+J)+kO)
 (l:C+56*n+44*m+98*v+18*(2097166+12*b+7*u+18*z+18*i+5*J+5*x)<=
    56*2097152+18*(7*t+8*(n+m)))
 (D:∀s:ℝ,2*s*(4*aPq c.G c.d Q+(∑j,(M j:ℝ)))<=
    8*((c.e:ℝ)*c.G+c.d*c.J-c.d*c.e*(1048575+(i:ℝ)))+4*(20*1048575+9*(t:ℝ)-16*i+9*δ+14-((20*b+9*u+19*z:ℕ):ℝ))+
     (C+121*((b:ℝ)+z))+s^2*(2*aPq c.G c.d Q+(∑j,(M j:ℝ))+bn3 (1048575+i) Q)):
 c.d=0/\c.G<=1000000/\c.G+t<=1122000/\(c.e<=14->2*c.G+3*t<=1800000):=by
 let N:ℝ:=Fintype.card I
 let f:ℝ:=(∑j,((Q j).natDegree:ℝ))/N
 have V:72000000<=N:=by unfold N;exact_mod_cast r
 have H:0<N:=by linarith
 have E:N*f=∑j,((Q j).natDegree:ℝ):=mul_div_cancel₀ _ H.ne'
 have s (j:I):((Q j).natDegree:ℝ)<=(b:ℝ)+z-limit:=
  le_sub_iff_add_le.mpr (by exact_mod_cast R j)
 have T:f<=(b:ℝ)+z-limit:=by
  apply(div_le_iff₀ H).mpr
  rw[mul_comm]
  simpa only[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N] using
    Finset.sum_le_sum (s:=Finset.univ) (fun j _=>s j)
 have a (j:I):uw5 t b u z ℓ J OT kO+2*δ+8*((Q j).natDegree:ℝ)<=(M j:ℝ):=by
  have p:2*(4*1048575+(t:ℝ))+4*1476421+OT+2*δ+8*(Q j).natDegree+11*((b:ℝ)+z)<=
    (M j:ℝ)+2*(4*(b:ℝ)+u+5*z)+4*((ℓ:ℝ)+J)+kO:=by exact_mod_cast o j
  unfold uw5
  linarith only[p]
 have p:N*(uw5 t b u z ℓ J OT kO+2*δ+8*f)<=∑j,(M j:ℝ):=by
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>a j)
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-E,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw[mul_add,mul_left_comm N 8]
  exact h
 have O:4*(20*1048575+9*(t:ℝ)-16*i+14-((20*b+9*u+19*z:ℕ):ℝ))+((C:ℝ)+121*((b:ℝ)+z))<=u94 t n m v i b u z J x:=by
  have q:(C:ℝ)+56*n+44*m+98*v+18*(2097166+12*(b:ℝ)+7*u+18*z+18*i+5*J+5*x)<=
    56*2097152+18*(7*(t:ℝ)+8*((n:ℝ)+m)):=by exact_mod_cast l
  unfold u94
  push_cast
  linarith only[q]
 have P:(c.d:ℝ)=0\/1<=(c.d:ℝ):=by exact_mod_cast (by omega:c.d=0\/1<=c.d)
 have S:(c.e:ℝ)=2*c.d+14\/(c.e:ℝ)=2*c.d+15/\2*((c.d:ℝ)*(1048575+(i:ℝ)))+2*(1048575+(i:ℝ))<=2*c.G+3*t+6:=by
  have e0:=c.low
  have e1:=c.high
  exact_mod_cast (show c.e=2*c.d+14\/c.e=2*c.d+15/\2*(c.d*(1048575+i))+2*(1048575+i)<=2*c.G+3*t+6 from
    (by by_cases h:c.e=2*c.d+15;exact Or.inr ⟨h,by have:=c.bg h;omega⟩;left;omega))
 have U:(c.J:ℝ)<=2*c.G+13*(1048575+(i:ℝ))+3*t+5:=by
  have h:=c.le
  exact_mod_cast (show c.J<=2*c.G+13*(1048575+i)+3*t+5 by omega)
 have W:(b:ℝ)+z-limit<=11650:=by
  have k:(b:ℝ)+z<=11650:=by exact_mod_cast F
  linarith only[k,Nat.cast_nonneg (α:=ℝ) limit]
 have h:=dg5 w.2 N c.d c.e c.G c.J _ f δ (by positivity) (by exact_mod_cast (show δ<=21202 by omega)) V P (by exact_mod_cast c.dm)
   (by unfold f;positivity) T W (by exact_mod_cast (show 1048575<=1048575+i by omega)) (by exact_mod_cast (by omega:1048575+i<=1053875))
   (by positivity) (by
     have B:(c.d:ℝ)*(1048575+(i:ℝ))<=(c.G:ℝ)+46916:=by exact_mod_cast c.alW.1
     linarith only[B]) (by
     rcases c.alW.2 with B|B
     ·left;exact_mod_cast B
     ·right
      have h:(2:ℝ)*(c.d*(1048575+(i:ℝ)))+(1048575+(i:ℝ))<=2*c.G+3*((t:ℝ)+2):=by exact_mod_cast B
      linarith only[h]) S U p
 have g:=h (by
  intro s
  have y:=D s
  have y':2*s*(4*aPq c.G c.d Q+(∑j,(M j:ℝ))) <=
    8*((c.e:ℝ)*c.G+c.d*c.J-c.d*c.e*(1048575+(i:ℝ)))+u94 t n m v i b u z J x+36*δ+
    s^2*(2*aPq c.G c.d Q+(∑j,(M j:ℝ))+bn3 (1048575+i) Q):=by
    linarith only[y,O]
  simpa only[aPq,bn3,Nat.cast_add,Nat.cast_ofNat,E] using y')
 exact_mod_cast g
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Gy.Od.ug1
open Gy.Push
open Gy.Push.a2E
open jZ
attribute [local irreducible] jF
local notation "μ" => mapRingHom ι
variable {U U₀:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix Di ℓ:ℕ}
variable (a:ME D U P S r t u g ix Di)
include NL a in
lemma hNA {limit OT kO:ℕ} {B A:BiPoly L}
 (ct:adH D) (s:pX D) (cap:∀i,D.k i<=3)
 (m:∀j∈U,IsCoprime (S j) D.ResY)
 (O:∀j∈U,(S j).natDegree+limit<=r.natDegree)
 (b:U₀⊆U) (o:72000000<=U₀.card)
 (g:∀j∈U₀,4*1476421+OT<=(∑i∈uff D (P j) (S j*t) t,uma D i)+4*(ℓ+Df D t)+kO)
 (n:(∑v∈ME.unJ D r t,ur3 D v)+56*D.n0+44*D.n1+98*D.n3+
    18*(2097166+12*r.natDegree+7*u.natDegree+18*t.natDegree+18*ix+5*Df D t+
    5*(EuclideanDomain.gcd t (D.gj 0)).natDegree)<=56*2097152+18*(7*cost D+8*(D.n0+D.n1)))
 (p:uu9 OT kO (cost D) D.n0 D.n1 D.n3 r.natDegree u.natDegree t.natDegree ix
   (Df D t) ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit)
 (l:uol (cost D) r.natDegree t.natDegree ix)
 (c:cqv (1048575+ix) (cost D+2) B A)
 (sh:aoV (1048575+ix) c.G c.J c.d c.e B A
   (fun j:↥U₀=>μ (P j)) (fun j:↥U₀=>μ (S j*t)))
 (C:∀j:↥U₀,let y:=ψ (μ (P j))/ψ (μ (S j*t))
    V(y) (f D)=V(y) (h D)*dL.d1 y/\V(y) A=(V(y) B)^2*(V(y) (h D))^3*dL.d2 y):
 c.d=0/\c.G<=1000000/\c.G+cost D<=1122000/\(c.e<=14->2*c.G+3*cost D<=1800000):=by
 let W:=ME.unJ D r t
 let R:=μ (r*t)
 have rd:R.natDegree=r.natDegree+t.natDegree:=by
  unfold R
  rw[coe_mapRingHom,natDegree_map,natDegree_mul a.rn a.tn]
 have zR:∀v∈W,R.rootMultiplicity v=0:=by
  intro v N
  obtain⟨_,hr,ht⟩:=Finset.mem_filter.mp N
  apply rootMultiplicity_eq_zero
  change (μ (r*t)).eval v≠0
  rw[map_mul,eval_mul]
  exact mul_ne_zero hr ht
 have qR (v:L) (pos:0<R.rootMultiplicity v) (j:↥U₀):
    (μ (S j*t)).rootMultiplicity v<=R.rootMultiplicity v:=by
  have x:=a.base _ (b j.property)
  have rn:R≠0:=ME.mapped (mul_ne_zero a.rn a.tn)
  have F:R.eval v=0:=(rootMultiplicity_pos rn).mp pos
  have sn:(μ (S j)).eval v≠0:=by
   obtain⟨i,k,C⟩:=(x.2.2.2.2.2.mul_right x.2.2.2.2.1).map μ
   intro h
   have c:=congrArg (eval v) C
   unfold R at F
   simp only[eval_add,eval_mul,h,F,mul_zero,add_zero,eval_one,zero_ne_one] at c
  have nz:μ (S j*t)≠0:=ME.mapped (mul_ne_zero x.1 a.tn)
  rw[map_mul] at nz ⊢
  rw[rootMultiplicity_mul nz,rootMultiplicity_eq_zero (show ¬(μ (S j)).IsRoot v from sn),zero_add]
  exact(le_rootMultiplicity_iff rn).mpr ((pow_rootMultiplicity_dvd _ _).trans
    (map_dvd μ (dvd_mul_left t r)))
 have hR (j:↥U₀):R^4∣form (h D) 4 (μ (P j)) (μ (S j*t)):=by
  rw[diJ D _ _ (mul_ne_zero (a.base _ (b j.property)).1 a.tn)]
  unfold R
  rw[<-map_pow]
  apply _root_.map_dvd μ
  rw[mul_pow]
  have q:IsCoprime (r^4) (t^4):=a.rt.pow_left.pow_right
  apply q.mul_dvd
  ·obtain⟨M,H,_⟩:=a.rm _ (b j.property)
   rw[H,mul_assoc];exact dvd_mul_right _ _
  obtain⟨M,H,_⟩:=a.tm _ (b j.property)
  rw[H,mul_assoc];exact dvd_mul_right _ _
 have dR (j k:↥U₀):R∣μ (P j)*μ (S k*t)-μ (S j*t)*μ (P k):=by
  rw[<-map_mul,<-map_mul,<-map_sub]
  apply _root_.map_dvd μ
  by_cases z:j=k
  ·rw[z,mul_comm (P k) (S k*t),sub_self];exact dvd_zero _
  have dv:=(a.pair _ (b j.property) _ (b k.property) (fun h=>z (Subtype.ext h))).2
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  convert mul_dvd_mul dv (dvd_refl t) using 1
  ring
 obtain⟨δ,de,T⟩:=lqN (P:=P) (Q:=fun j=>S j*t) (U:=U₀) NL ct s cap ix sh c.low c.ge C
  W (20*r.natDegree+9*u.natDegree+19*t.natDegree) (fun _ N j E=>a.hTd m N j (b E)) (fun j E=>a.graph j (b E))
  ((Nat.add_le_add_left (by omega) _).trans a.hTe) R zR qR hR dR
 let M (j:↥U₀):=cK5 D (4*1048575+cost D+δ) W (P j) (S j*t)+11*(r.natDegree+t.natDegree)
 refine lPY δ de c p l.mix l.ilo (fun j:↥U₀=>μ (S j*t)) M _ (by simpa using o)
    ?_ ?_ n ?_
 ·intro j
  rw[coe_mapRingHom,natDegree_map,natDegree_mul (a.base _ (b j.property)).1 a.tn]
  have:=O _ (b j.property)
  omega
 ·intro j
  rw[coe_mapRingHom,natDegree_map]
  have k:=lYs a (b j.property) δ (g j j.property)
  unfold M W
  omega
 intro z
 rw[Nat.cast_sum]
 have w:=T z
 rw[rd,Nat.cast_add r.natDegree t.natDegree] at w
 exact w
end ugI
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open ugi
open ugW (amh VH)
lemma eDe (U:Finset K) (P S:K-> K[X]) (t:K[X]) (q:t≠0)
 (f:∀i∈U,∀j∈U,i≠j-> IsCoprime t (P i*S j+P j*S i)):
 ∃V⊆U,U.card<=V.card+t.natDegree/\∀y∈V,IsCoprime t (P y):=by
 let roots:=(t.map ι).roots.toFinset
 let b (x:L):=U.filter fun y=>VH x (P y)=0
 have m:t.map ι≠0:=(Polynomial.map_ne_zero_iff (ι).injective).mpr q
 have d (x:L) (hx:x∈roots):(b x).card<=1:=by
  have h:VH x t=0:=(mem_roots m).mp (Multiset.mem_toFinset.mp hx)
  apply Finset.card_le_one.mpr
  intro i g j l
  by_contra k
  have a:=((amh _ _).mp (f i (Finset.mem_filter.mp g).1 j
    (Finset.mem_filter.mp l).1 k) x).resolve_left (not_not.mpr h)
  apply a
  rw[map_add,map_mul,map_mul,(Finset.mem_filter.mp g).2,(Finset.mem_filter.mp l).2,
    zero_mul,zero_mul,zero_add]
 have e:roots.card<=t.natDegree:=(Multiset.toFinset_card_le _).trans
  ((card_roots' _).trans natDegree_map_le)
 have n:(roots.biUnion b).card<=t.natDegree:=
  (Finset.card_biUnion_le.trans (Finset.sum_le_sum d)).trans (by simpa using e)
 refine⟨U \ roots.biUnion b,Finset.sdiff_subset,?_,?_⟩
 ·have c:U.card<=(U \ roots.biUnion b).card+(roots.biUnion b).card:=
   Finset.card_le_card_sdiff_add_card
  omega
 intro i g
 obtain⟨o,k⟩:=Finset.mem_sdiff.mp g
 apply(amh _ _).mpr
 intro x
 by_cases h:VH x t=0
 ·right
  intro p
  exact k (Finset.mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots m).mpr h),
   Finset.mem_filter.mpr ⟨o,p⟩⟩)
 ·exact Or.inl h
lemma l3n {p q A B c T:K[X]} (D:kA)
  (g:p=c*A) (d:q*T=c*B) (b:IsCoprime q jF)
 :
  uff D p (q*T) T⊆uff D A B T:=by
   intro i f
   obtain⟨m,e,a⟩:=Finset.mem_filter.mp f
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
    rw[eval_mul];exact mul_ne_zero (usH b i) e
   rw[d,eval_mul] at n
   rw[g,d,eval_mul,eval_mul,<-mul_assoc,mul_comm (D.y i),mul_assoc] at a
   exact Finset.mem_filter.mpr ⟨m,e,mul_left_cancel₀ (left_ne_zero_of_mul n) a⟩
lemma mKd {ℓ:ℕ} {p q A B c T:K[X]} (D:kA)
 (j:p=c*A) (f:q*T=c*B) (d:IsCoprime q jF)
 (b:4*1476421+cost D<=(∑i∈uff D p (q*T) T,uma D i)+4*(ℓ+Df D T)+(ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D)):
 4*1476421+cost D<=(∑i∈uff D A B T,uma D i)+4*(ℓ+Df D T)+(ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D):=by
 have e:uff D p (q*T) T⊆uff D A B T:=by
  intro i h
  obtain⟨m,g,a⟩:=Finset.mem_filter.mp h
  have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
   rw[eval_mul];exact mul_ne_zero (usH d i) g
  rw[f,eval_mul] at n
  rw[j,f,eval_mul,eval_mul,<-mul_assoc,mul_comm (D.y i),mul_assoc] at a
  exact Finset.mem_filter.mpr ⟨m,g,mul_left_cancel₀ (left_ne_zero_of_mul n) a⟩
 exact le_trans b (Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum_of_subset e) _) _)
end HE.Iu.NO.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlendTrim60
section UnitBlendRecover60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open ugi
include N NL in
lemma djC {ℓ bonus:ℕ} (x:Pin f w g P Az) {B:K-> K[X]} (ch:aly u g B)
  (U:Finset K) (wm:U⊆u.V) (wB:60000000000<=U.card)
  (wt:Set.InjOn u.abB ↑U)
  (M:K[X])
  (ct:adH (x.d u.z u.hz.mem).D)
  (tp:jZ.uh7 (x.d u.z u.hz.mem).D v.t)
  (s:pX (x.d u.z u.hz.mem).D)
  (k:∀i,(x.d u.z u.hz.mem).D.k i<=3)
  (wl:∀n:ugW.Normal (x.d u.z u.hz.mem).D v.t,
    u3g (x.d u.z u.hz.mem).D v.t n.G)
  (pr:ugW (x.d u.z u.hz.mem).D U u.ac3 p.r (p.r u.z) v.t M
     (uez.SK v u.z) (2560+ℓ+Df (x.d u.z u.hz.mem).D v.t))
  (we:∀i∈U,∀l∈U,i≠l-> IsCoprime v.t (u.ac3 i*p.r l+u.ac3 l*p.r i))
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  (jS:ℕ) (wy:∀y∈U,jS<=(EuclideanDomain.gcd (p.r y) (u.ac3 y)).natDegree)
  (wk:let D:=(x.d u.z u.hz.mem).D;uu9 (cost D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (cost D) D.n0 D.n1 D.n3 (p.r u.z).natDegree M.natDegree v.t.natDegree (uez.SK v u.z)
   (Df D v.t) ℓ (EuclideanDomain.gcd v.t (D.gj 0)).natDegree jS)
  (wh:let D:=(x.d u.z u.hz.mem).D;(∑v∈ME.unJ D (p.r u.z) v.t,ur3 D v)+56*D.n0+44*D.n1+98*D.n3+
    18*(2097166+12*(p.r u.z).natDegree+7*M.natDegree+18*v.t.natDegree+18*(uez.SK v u.z)+5*Df D v.t+
    5*(EuclideanDomain.gcd v.t (D.gj 0)).natDegree)<=56*2097152+18*(7*cost D+8*(D.n0+D.n1)))
  (wd:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,4*1476421+cost D<=(∑i∈uff D (u.ac3 y) (p.r y*v.t) v.t,uma D i)+
        4*(ℓ+Df D v.t)+(ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D))
  (ws:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,5*1478981+8*(jS+bonus)<=
       5*((uff D (u.ac3 y) (p.r y*v.t) v.t).card+bdW D ℓ v.t)+
       8*(EuclideanDomain.gcd (p.r y) (u.ac3 y)).natDegree)
  (ok:bdu s (p.r u.z) v.t M (uez.SK v u.z) jS ℓ bonus):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.abB/\73000000<=V.card /\U.card<=V.card+1250000 /\
   ∃A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 V/\g.natDegree=0/\A.natDegree<=15/\(g.coeff 0).natDegree<=1000000/\(A.coeff 14).natDegree+(g.coeff 0).natDegree+cost D<=2700000/\(A.coeff 14).natDegree<=1600000/\
    (A.natDegree<=14->2*(g.coeff 0).natDegree+3*cost D<=1800000/\(A.coeff 14).natDegree<=752000):=by
  intro D
  obtain⟨W,Q,m,A,O,G,a,wa⟩:=l6Z ct tp wl pr we
  have n:59000000000<=W.card:=by have:=ok.ac8.zlo;omega
  have di (y:K) (hy:y∈W):u.u6P y (A y) (O y*v.t):=by
   obtain⟨c,cn,cp,ea,eb⟩:=wa y hy
   refine⟨c,cn,cp,ea,?_⟩
   change p.r y*v.t=_
   rw[eb,mul_assoc]
  have wf (y:K) (hy:y∈W):IsCoprime (O y) D.ResY:=by
   obtain⟨c,_,_,_,eb⟩:=wa y hy
   exact(clean y (Q hy)).of_isCoprime_of_dvd_left ⟨c,eb.trans (mul_comm _ _)⟩
  have F (y:K) (hy:y∈W):(O y).natDegree+(EuclideanDomain.gcd (p.r y) (u.ac3 y)).natDegree<=(p.r u.z).natDegree:=by
   obtain⟨c,cn,_,ea,eb⟩:=wa y hy
   let h:=EuclideanDomain.gcd (p.r y) (u.ac3 y)
   have ha:h∣c*A y:=by rw[<-ea];exact EuclideanDomain.gcd_dvd_right _ _
   have hb:h∣c*O y:=by rw[<-eb];exact EuclideanDomain.gcd_dvd_left _ _
   have hc:h∣c:=by
     obtain⟨m,n,eq⟩:=a.XA y hy
     have w:=dvd_add (dvd_mul_of_dvd_right ha m) (dvd_mul_of_dvd_right hb n)
     rwa [show m*(c*A y)+n*(c*O y)=c*(m*A y+n*O y) by ring,eq,mul_one] at w
   have lm:=natDegree_le_of_dvd hc cn
   unfold h at lm
   have dd:=(pr.base y (Q hy)).2.1
   rw[eb,natDegree_mul cn (a.base y hy).1] at dd
   omega
  have wq (y:K) (hy:y∈W):(O y).natDegree+jS<=(p.r u.z).natDegree:=
   (Nat.add_le_add_left (wy y (Q hy)) _).trans (F y hy)
  have wj (y:K) (hy:y∈W):5*1478981+8*(jS+bonus)+8*(O y).natDegree<=
        5*((uff D (A y) (O y*v.t) v.t).card+bdW D ℓ v.t)+8*(p.r u.z).natDegree:=by
   obtain⟨l,_,_,ea,eb⟩:=di y hy
   have step:=Finset.card_le_card (l3n D ea (show p.r y*v.t=l*(O y*v.t) from eb)
    (pr.base y (Q hy)).2.2.1)
   have paid:=ws y (Q hy)
   have wv:=F y hy
   clear*-step paid wv
   dsimp only[D] at *
   omega
  obtain⟨V,sv,mv,wx,q,b,o,ad,bd⟩:=u.mjL N NL x ch W (Q.trans wm) n (wt.mono (show (↑W:Set K)⊆↑U from Q))
    A O di M G ct s k a wf jS wq wj ok
  change aCE d D.f1 D.f0 q b 1300 V at o
  obtain⟨T,ts,nt,wb⟩:=o.clean
  have iw:=wt.mono (show (↑W:Set K)⊆↑U from Q)
  obtain⟨wn,S,cy,wA⟩:=KT iw (ts.trans sv)
  obtain⟨C,yy,ny,wu⟩:=eDe wn u.ac3 p.r v.t a.tn (fun i hi j hj=>
   we i (Q (S hi)) j (Q (S hj)))
  have ys:=yy.trans S
  have wi:72000000<=C.card:=by have:=ok.ac8.zlo;omega
  let R:=fun i:↥C=>μ (A i)
  let S':=fun i:↥C=>μ (O i*v.t)
  let y:=fun i:↥C=>ψ (R i)/ψ (S' i)
  have H (i:↥C):=u.u93 (wm (Q (ys i.property))) (di i (ys i.property))
  have up (i:↥C):
    y i=awl K L (u.abB i) /\
    V(y i) (b.map μ)≠0 /\
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) /\
    V(y i) (q.map μ)=(V(y i) (b.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   eyP N NL (H i).2.1 (H i).1 (u.cx1 N x (wm (Q (ys i.property))))
    (wb _ (wA i (yy i.property)))
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have gn:b.map μ≠0:=fun z=>o.LS.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
  obtain⟨c,wr⟩:=fRn gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
    (show 1048575<=1048575+uez.SK v u.z from Nat.le_add_right _ _)
    (show cost D+2<=380802 from Nat.add_le_add_right ok.ac8.thi 2)
  have sh:aoV (1048575+uez.SK v u.z) c.G c.J c.d c.e (b.map μ) (q.map μ) R S':=by
   refine c.assemble o.LS.gn o.rel
    (fun i=>(_root_.map_ne_zero_iff μ mi).mpr (H i).2.1)
    ?_ ?_ (fun i=>(up i).2.1) ?_
   ·intro i
    obtain⟨l,_,_,ea,_⟩:=di i (ys i.property)
    have XA:IsCoprime (A i) v.t:=(wu i i.property).symm.of_isCoprime_of_dvd_left
      ⟨l,ea.trans (mul_comm _ _)⟩
    exact((a.XA i (ys i.property)).mul_right XA).map μ
   ·intro i
    change ((A i).map ι).natDegree<=_+((O i*v.t).map ι).natDegree
    rw[natDegree_map,natDegree_map]
    exact(H i).2.2
   intro i j e
   change y i=y j at e
   rw[(up i).1,(up j).1] at e
   exact Subtype.ext (iw (ys i.property) (ys j.property) ((awl K L).injective e))
  have wc (i:K) (hi:i∈C):4*1476421+cost D<=
     (∑j∈uff D (A i) (O i*v.t) v.t,uma D j)+4*(ℓ+Df D v.t)+(ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D):=by
   obtain⟨l,_,_,ea,eb⟩:=di i (ys hi)
   exact mKd (ℓ:=ℓ) D ea (show p.r i*v.t=l*(O i*v.t) from eb)
    (pr.base i (Q (ys hi))).2.2.1 (wd _ (Q (ys hi)))
  obtain⟨h,sg,wC,wz⟩:=hNA NL a ct s k wf wq ys wi wc wh wk ok.ac8 c sh
   (fun i=>(up i).2.2)
  have wo:=c.gd
  have wp:=c.bd.trans c.high
  rw[natDegree_map_eq_of_injective mi,h] at wo wp
  refine⟨V,sv.trans (Finset.image_mono _ Q),mv,by have:=ok.ac8.zlo;omega,q,b,o,Nat.eq_zero_of_le_zero wo,wp,?_⟩
  have wg:(b.coeff 0).natDegree<=c.G:=by
   by_cases na:b.coeff 0=0
   ·rw[na,natDegree_zero];exact Nat.zero_le _
   have nz:(b.map μ).coeff 0≠0:=by
    rw[coeff_map];exact(_root_.map_ne_zero_iff μ mi).mpr na
   have z:=c.gc 0 nz
   rw[coeff_map,zero_mul,add_zero,coe_mapRingHom,natDegree_map] at z
   exact z
  have E (ba:q.natDegree<=14):2*c.G+3*cost D<=1800000:=
    wz (wr (natDegree_map_le.trans ba) h)
  dsimp only[D] at E
  refine⟨wg.trans sg,?_⟩
  dsimp only[D]
  have upper71:=ok.ac8.thi
  by_cases ww:q.coeff 14=0
  ·rw[ww,natDegree_zero]
   refine⟨by omega,by omega,fun ba=>?_⟩
   have:=E ba
   omega
  have nz:(q.map μ).coeff 14≠0:=by
   rw[coeff_map];exact(_root_.map_ne_zero_iff μ mi).mpr ww
  have z:=c.bc 14 nz
  rw[coeff_map,coe_mapRingHom,natDegree_map] at z
  have le:=c.le
  dsimp only[D] at le
  refine⟨by omega,by omega,fun ba=>?_⟩
  have:=E ba
  omega
