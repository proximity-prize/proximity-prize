import ProximityPrize.SubmissionBinaryLower.G3Ledger77
import ProximityPrize.SubmissionBinaryLower.G5ScoreNative
import ProximityPrize.SubmissionBinaryLower.Layer74
import ProximityPrize.SubmissionBinaryLower.ProbeClaim72
import ProximityPrize.SubmissionBinaryLower.ShiftPass73
import ProximityPrize.SubmissionBinaryLower.GapSignal63
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.AuxBill70
import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsShiftNative73
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ubl ubY ucB ubQ ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "jK" =>(algebraMap K L)
local notation "emb" =>(algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uCZZ (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
 (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
 (num:2^j*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L) (d:ℤ):
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=U.natDegree
 let z:ℤ:=B.den.natDegree
 let H:ℤ:=((2^j:ℕ):ℤ)
 2*H<=d->4*z+d<=y->
 (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
  <=8*z+(y-4*z-d))->
 (∀k:ℤ,k=512\/k=4096->4*z+k<=y->
  (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
   <=8*z+(y-4*z-k))->k<=d)->min H 2048=128->uxY.Shape z y (Mass (A.secondG B) U sites) d:=by
 intro U y z H early lim cap0 reb hh
 have hj:j=7:=by
  have hp:((2^j:ℕ):ℤ)=128:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^7:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 by_cases big:12032<=y
 ·exact Or.inr (.inl big)
 have ld:(linear emb low7).natDegree=256:=udv emb low7 8 uqC.1 uqC.2
 have hd:(linear emb high7).natDegree=4096:=udv emb high7 12 uAS0.1 uAS0.2
 obtain ⟨S,a,f,ej,_,dy,_,dz,bound⟩:=uAHP A B 7 J e jn en gd ed num sites low7 high7 4096
  (by decide) ld split7
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change Frame S 512 4096 (linear emb high7) (linear emb low7) a at f
 have de:S.e=e:=by
  have dx:=A.u0d B 7 J e gd ed (linear emb low7) (linear emb high7) ld split7
  change U.natDegree=max (256+4*B.den.natDegree) (512*(J+linear emb high7*e).natDegree) at dx
  have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  have eq:linear emb high7*(S.e-e)=J+linear emb high7*e-a:=by
   rw[<-ej,f.ej]
   linear_combination -(linear emb high7*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb high7≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb high7*e) a)
  rw[<-eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y at big
  omega
 have hh0:H=128:=by unfold H;norm_num
 have conv (k:ℤ) (ok:k=512\/k=4096) (low:4*z+k<=y)
  (cap:∀i,512*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k)):k<=d:=by
  apply reb k ok low
  intro i
  change 512*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[hasseD_map,natDegree_map_eq_of_injective (algebraMap K L).injective,<-ej,<-de]
  exact cap i
 apply uxY.pass emb f z y _ d (by unfold z;omega) (by unfold y;omega) (by omega) _
  (fun t ht=>bound t (f.witness ht)) conv
 intro dv
 have py:512∣y:=by unfold y;omega
 have pz:128∣z:=by unfold z;omega
 apply reb 512 (.inl rfl) (by omega)
 intro i
 have h:=cap0 i
 rw[hh0] at h ⊢
 omega
theorem uCZZ_cash128 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
 (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
 (num:2^j*J.natDegree=524288+B.den.natDegree)
 (sites:Finset L) (d:ℤ):
 let U:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=U.natDegree
 let z:ℤ:=B.den.natDegree
 let H:ℤ:=((2^j:ℕ):ℤ)
 2*H<=d->4*z+d<=y->
 (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
  <=8*z+(y-4*z-d))->
 (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
  (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
   <=8*z+(y-4*z-k))->k<=d)->
 (∀k:ℤ,k=512\/k=4096->4*z+k<=y->
  (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
   <=8*z+(y-4*z-k))->k<=d)->min H 2048=128->
 ((y-4*z<=5632\/6656<=y-4*z\/1024<=d)/\(y-4*z<=256\/512<=d)):=by
 intro U y z H early lim cap0 top72 top73 hh
 have hj:j=7:=by
  have hp:((2^j:ℕ):ℤ)=128:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^7:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 have ld:(linear emb low7).natDegree=256:=udv emb low7 8 uqC.1 uqC.2
 have deg:=A.u0d B 7 J e gd ed (linear emb low7) (linear emb high7) ld split7
 have loc:Ndom*B.den^4=(C A.gamma)^4*U+(A.secondG B)^4:=B.locator
 rw [gd] at loc
 have lin:IsLinearized Ndom:=Eq.mp (congrArg IsLinearized upX) (uzT 21 le_rfl).1
 have un:U≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 refine Ledger77.Cash.mapped jK (algebraMap K L).injective Ndom J e B.den U A.gamma
  (J+linear emb high7*e).natDegree d A.gamma_ne un lin ed loc deg ?_ top72 top73
 intro i
 have b:=cap0 i
 change 512*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
  <=8*z+(y-4*z-256)
 have hH:H=128:=by rfl
 rw [hH] at early b
 omega
end ProximityPrize.SubmissionBinaryLower.ucG.umB
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem uCrW (f:ℕ->ℤ) (y z t:ℤ) (nn:0<=t) (bound:4*z+t<=y)
 (cap:∀i,f i<=8*z+(y-4*z-t)):
 ∃d:ℤ,0<=d/\0<=y-4*z-d/\(∀i,f i<=8*z+(y-4*z-d))/\
 (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d)/\t<=d/\
 (∀k:ℤ,k=512\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d):=by
 obtain ⟨d,dn,rest,ok,top,ex⟩:=plus72 f y z t nn bound cap
 by_cases h:d<512/\4*z+512<=y/\(∀i,f i<=8*z+(y-4*z-512))
 ·refine ⟨512,by decide,by omega,h.2.2,?_,by omega,?_⟩
  ·intro k a b c;exact (top k a b c).trans h.1.le
  ·rintro k (rfl|rfl) b c
   ·exact le_rfl
   ·exact (top _ (.inr (.inr rfl)) b c).trans h.1.le
 refine ⟨d,dn,rest,ok,top,ex,?_⟩
 rintro k (rfl|rfl) b c
 ·by_contra! bd;exact h ⟨bd,b,c⟩
 ·exact top _ (.inr (.inr rfl)) b c
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsShiftNative73
section ProofsAlphaWallHeight6436
section UnitSpecE53
section
namespace ProximityPrize.SubmissionBinaryLower.ube
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open ubf
theorem ubf.uD0k:ValidED47 16 0 (um9 0) ⟨10883,13850,4992,9705,7258,635,1572,0,0,0,29516,64746,32357,0,41⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  norm_num[u6D,uzA] at cost
  clear hsp
  have zlo:16<=H:=by clear*-range;omega
  have vre:e+2*v<=r:=by clear*-hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i<=r-w:=by clear*-hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i<=K:=by clear*-hi hK hv hv1 hv3;omega
  have vw:v-i<=K+w:=by
   clear*-hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by
   clear*-hi hv hv3 src he
   by_cases vv:v=1
   ·have:=hv3 vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  have pos:10883*(K-r+w)<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   linarith
  have neg: -13850*(K-r+w)-7258<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   linarith
  have negE:(K-r+w)%2=0->-13850*(K-r+w)<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   intro tm
   have hk:e+2*v-i<=K:=by
    clear*-vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+2*v<=K+w:=by
    clear*-tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)=-2*H
   ·have bg:=negE (by clear*-eq mod16;omega)
    linarith
   have more:4*(K-r+w)<=-2*H-4:=by clear*-h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  norm_num[u9Y] at hY
  obtain ⟨va,residual,rG,re⟩:=u0t qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:16<=H:=by clear*-range;omega
  have hiH:H<=16:=by clear*-range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear*-hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    linarith
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Near,um9] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=u2X qn50 src hs3 hv3
  clear qn50
  have lo:16<=H:=by clear*-range;omega
  have hiH:H<=16:=by clear*-range;omega
  have hf:0<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   clear*-hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r<=1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3<=r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
   ·have wr:3*w<=2*r+3*i-4*v-b:=by linarith
    have ve:i+v<=e:=by
     have vp:=hv3.2
     clear*-hi hv he vp src
     by_cases h:v=1
     ·have:=vp h;omega
     by_cases h:i=1
     ·have:=src h;omega
     omega
    have rh:H<=2*(r+i):=by
     rcases hM with hm|hm
     ·linarith
     ·linarith
    have ev:H+2*e<=2*r+4*i:=by
     obtain ⟨l,hl⟩:=hv3.1
     clear*-hl hp rh he hi
     omega
    linarith
   ·linarith
  ·have hY:=hY0 (by clear*-h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear*-h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Main,um9] at hmt ht
  have rlo:16<=H:=by clear*-range;omega
  have rhi:H<=16:=by clear*-range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=u0u qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0<=487296*s+509388*a+16383*H-435480*e+178224*v+2422872*i-1454124*b:=by
   clear*-he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0<=-571500*a+487296*y+59535*H-261288*e-1062576*v+2330856*i-1164852*b:=by
   clear*-he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0<=2697*a+26801*y+1984*H-43548*e-46500*v+290529*i-161493*b:=by
   clear*-he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear*-hp hwr h range u
     omega
    have cutUM3:0<=487296*s+509388*a-2373*H-435480*e+178224*v+2422872*i-1454124*b:=by
     clear*-he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at cutUM3
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear*-hp hwr h range u
     omega
    have cutUM5:0<=487296*s+509388*a-59859*H-435480*e+178224*v+2422872*i-1454124*b:=by
     clear*-he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·linarith
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+32)%3=0:=by clear*-yi h range;omega
     have cutWM1:0<=-571500*a+487296*y-12735*H-261288*e-1062576*v+2330856*i-1164852*b:=by
      clear*-he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
      clear_value y
      by_cases vv:v=1
      ·have:=va vv
       omega
      by_cases ii:i=1
      ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
     unfold y at cutWM1
     linarith
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·have modH:(y+64)%3=0:=by clear*-yi h range;omega
    have cutWM2:0<=-571500*a+487296*y-10359*H-261288*e-1062576*v+2330856*i-1164852*b:=by
     clear*-he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
     clear_value y
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold y at cutWM2
    linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G<=5*H
   all_goals linarith
end
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open ubf
theorem ubf.uD0j:Valid43 16 u1i ⟨12380,12380,2893,11800,8852,6489,1012,0,0,3120,29516,64774,32357,0,520⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[ubf.Zero,u1i,zero_mul] at cost
  clear hsp
  have zlo:16<=H:=by clear*-range;omega
  have vre:e+2*v<=r:=by clear*-hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i<=r-w:=by clear*-hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i<=K:=by clear*-hi hK hv hv1 hv3;omega
  have vw:v-i<=K+w:=by
   clear*-hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by
   clear*-hi hv hv3 src he
   by_cases vv:v=1
   ·have:=hv3 vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  have pos:12380*(K-r+w)<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   linarith
  have neg: -12380*(K-r+w)-8852<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   linarith
  have negE:(K-r+w)%2=0->-12380*(K-r+w)<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   intro tm
   have hk:e+2*v-i<=K:=by
    clear*-vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+2*v<=K+w:=by
    clear*-tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h|h|h
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)=-2*H
   ·have bg:=negE (by clear*-eq mod16;omega)
    linarith
   have more:4*(K-r+w)<=-2*H-4:=by clear*-h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[u1i,zero_mul,add_zero] at hY
  obtain ⟨va,residual,rG,re⟩:=u0t qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:16<=H:=by clear*-range;omega
  have hiH:H<=16:=by clear*-range;omega
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Near,u1i] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=u2X qn50 src hs3 hv3
  clear qn50
  have lo:16<=H:=by clear*-range;omega
  have hiH:H<=16:=by clear*-range;omega
  have hf:0<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   clear*-hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r<=1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3<=r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
   ·have wr:3*w<=2*r+3*i-4*v-b:=by linarith
    have ve:i+v<=e:=by
     have vp:=hv3.2
     clear*-hi hv he vp src
     by_cases h:v=1
     ·have:=vp h;omega
     by_cases h:i=1
     ·have:=src h;omega
     omega
    have rh:H<=2*(r+i):=by
     rcases hM with hm|hm
     ·linarith
     ·linarith
    have ev:H+2*e<=2*r+4*i:=by
     obtain ⟨l,hl⟩:=hv3.1
     clear*-hl hp rh he hi
     omega
    linarith
   ·linarith
  ·have hY:=hY0 (by clear*-h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear*-h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Main,u1i] at hmt ht
  have rlo:16<=H:=by clear*-range;omega
  have rhi:H<=16:=by clear*-range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=u0u qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0<=480396*s+524808*a+39198*H-531120*e+150624*v+2445252*i-1461024*b:=by
   clear*-he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0<=-549828*a+480396*y+67524*H-318672*e-1062576*v+2331864*i-1164852*b:=by
   clear*-he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0<=19782*a+18166*y+157568*H-53112*e-28536*v+277224*i-157002*b:=by
   clear*-he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear*-hp hwr h range u
     omega
    have cutUM5:0<=480396*s+524808*a-53994*H-531120*e+150624*v+2445252*i-1461024*b:=by
     clear*-he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·have modH:(y+32)%3=0:=by clear*-yi h range;omega
    have cutWM1:0<=-549828*a+480396*y-7464*H-318672*e-1062576*v+2331864*i-1164852*b:=by
     clear*-he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
     clear_value y
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold y at cutWM1
    linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G<=5*H
   all_goals linarith
end
end ProximityPrize.SubmissionBinaryLower.ube
end
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 3600000
set_option maxRecDepth 5400
theorem uBU5 (t:Window) (k:FifthJet.Trial)
 (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ)
 (db dt back:ℤ) (dbn:0<=db) (dtn:0<=dt)
 (hk:2*K=degK)
 (hc:4*c<=4*zDen+degY)
 (hl:Λ<=-H)
 (hx:4*xT<=8*zDen+degY)
 (hi:low<=nLow)
 (hs41:2*S<=k.umu zDen (degY-4*zDen) (8*zDen+2*degK-4*degU-4*degR))
 (skip41:k=.skip->171966464+244*zDen+134*degY+640*nThree<=118*degK+304*degU+152*degR+640*nLow)
 (range:t.bound H)
 (minY:4*zDen+2*H<=degY)
 (caps:ucG.xNv H zDen degY joint)
 (a0 S2:ℤ)
 (pair:a0=0\/(a0=(if H=64 then 2 else 3)/\S2<=S-H))
 (allD:k=.psi->∀ (a t':ℤ) (P:Weight) (Q:ℤ),0<=Q->a=a0->
  ufo t' H->(t'=-512->zDen=0)->P.V=0->
  ValidD50 t' a (um9 a) P Q->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B->0<=P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db)
   (524288+zDen) degY c Λ xT V zDen nThree low nOne joint ((14-a)*S+a*S2)+Q*back)
 (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0<=Q->ufo t' H->(t'=-512->zDen=0)->P.V=0->
  zxI t' (u8t k) P Q->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B->0<=P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back) (a65:ℚ)
 (credits65:H=16->k≠.skip->(k=.aux->u7d degR zDen degK degU degY nLow nOne nThree)/\(k=.psi->u7e degR zDen degK degU degY nLow nOne nThree a65)):
 (DirectCaps70 degR zDen degK degU degY nLow nOne nThree a65\/H=16/\k=.psi)\/(32<=H/\k≠.skip):=by
 have hH:16<=H:=by
  clear*-range
  cases t<;>simp only[Window.bound] at range<;>omega
 have hzeta:4*zDen+32<=degY:=by linarith only[hH,minY]
 by_cases ks:k=.skip
 ·exact .inl (.inl (.skip (by exact_mod_cast hzeta) (by exact_mod_cast skip41 ks)))
 by_cases hh:H=16
 ·cases k
  ·rcases pair with hα | ⟨hα,hs2⟩
   ·have paid:=allD rfl 0 16 ⟨10883,13850,4992,9705,7258,635,1572,0,0,0,29516,64746,32357,0,41⟩ 0 (by decide) hα.symm (by simpa [ufo] using hh) (fun h=>by omega) rfl uD0k.fee50 (by decide)
    simp only[Weight.score] at paid
    simp only[FifthJet.Trial.umu] at hs41
    obtain cut|cut:=le_total (8*zDen+2*degK-4*degU-4*degR) 0
    ·rw[max_eq_left cut] at hs41
     have am:30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne<=21766*degK+55400*degU+19968*degR+258984*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl (.inr ⟨hh,rfl⟩)
    ·rw[max_eq_right cut] at hs41
     have am:30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne<=26358*degK+46216*degU+10784*degR+258984*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl (.inr ⟨hh,rfl⟩)
   ·rcases caps.level16_64 hh with further | further
    ·have paid:=allD rfl 3 16 ⟨35617,43779,23175,21120,79396,1570,2109,0,0,0,95461,100000,0,0,151⟩ 0 (by decide) (by clear*-hh hα;split at hα<;>omega) (by simpa [ufo] using hh) (fun h=>by omega) rfl uD0o.fee50 (by decide)
     simp only[Weight.score] at paid
     simp only[FifthJet.Trial.umu] at hs41
     obtain cut|cut:=le_total (8*zDen+2*degK-4*degU-4*degR) 0
     ·rw[max_eq_left cut] at hs41
      have am:46446755904+68538*zDen+147437*degY+190922*nThree<=35617*degK+87558*degU+46350*degR+200000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
     ·rw[max_eq_right cut] at hs41
      have am:46446755904+34714*zDen+147437*degY+190922*nThree<=44073*degK+70646*degU+29438*degR+200000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
    ·have paid:=allD rfl 3 16 ⟨15272,17768,10804,8839,10427,2768,803,0,0,0,39720,40000,0,3463,67⟩ 0 (by decide) (by clear*-hh hα;split at hα<;>omega) (by simpa [ufo] using hh) (fun h=>by omega) rfl uD0i.fee50 (by decide)
     simp only[Weight.score] at paid
     simp only[FifthJet.Trial.umu] at hs41
     obtain cut|cut:=le_total (8*zDen+2*degK-4*degU-4*degR) 0
     ·rw[max_eq_left cut] at hs41
      have am:1970069770240+2519616*zDen+1186859*degY+7626240*nThree<=1466112*degK+3411456*degU+2074368*degR+7680000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
     ·rw[max_eq_right cut] at hs41
      have am:1970069770240+1078848*zDen+1186859*degY+7626240*nThree<=1826304*degK+2691072*degU+1353984*degR+7680000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
  ·have paid:=all 16 ⟨12380,12380,2893,11800,8852,6489,1012,0,0,3120,29516,64774,32357,0,520⟩ 0 (by decide) (by simpa [ufo] using hh) (fun h=>by omega) rfl uD0j.fee50 (by decide)
   simp only[Weight.score] at paid
   simp only[FifthJet.Trial.umu] at hs41
   have am:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne<=24760*degK+49520*degU+11572*degR+259096*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
   exact .inl (.inl (.aux16m0 (by exact_mod_cast hzeta) (by exact_mod_cast am) ((credits65 hh ks).1 rfl)))
  ·exact (ks rfl).elim
 have h32:32<=H:=by
  clear*-range hh
  cases t<;>simp only[Window.bound] at range<;>omega
 exact .inr ⟨h32,ks⟩
def uj5:FifthJet.Trial->Mode53
 | .psi => .p
 | .aux => .a
 | .skip => .a
theorem uj5.ne (k:FifthJet.Trial):uj5 k≠.even:=by cases k<;>decide
theorem uj5.ng (k:FifthJet.Trial):uj5 k≠.g:=by cases k<;>decide
theorem uj5.nf (k:FifthJet.Trial):uj5 k≠.f:=by cases k<;>decide
theorem uj5.bare (k:FifthJet.Trial) (b:ℤ):(uj5 k).bare b=0:=by cases k<;>rfl
variable {m b ν y z:ℤ}
private theorem uDAd (h:FifthJet.Trial.uny .psi m b ν y)
 (pole:m=0->0< z->min 0 b<=y):Info VSz m b ν y z:=by
 have x:=psiInfo h.1 pole
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,
  fun a b=>(h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=>(h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=>⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=>(h.2.2.1 rfl a b).2⟩
private theorem uBUJ (h:FifthJet.Trial.uny .aux m b ν y):
 Info u1i m b ν y z:=by
 have x:=auxInfo (z:=z) h.1
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
theorem uj5.read {k:FifthJet.Trial} {H G:ℤ} (ks:k≠.skip)
 (w:FifthJet.Trial.uny k (G/H) b ν y)
 (pole:k=.psi->G/H=0->0<z->min 0 b<=y):
 (uj5 k).book H G z b ν y:=by
 cases k with
 | psi=>exact uDAd w (pole rfl)
 | aux=>exact uBUJ w
 | skip=>exact (ks rfl).elim
theorem uj5.fee {k:FifthJet.Trial} {S z y Δ:ℤ} (ks:k≠.skip)
 (h:2*S<=k.umu z (y-4*z) Δ):
 Fee53 (uj5 k) z y Δ S:=by
 cases k with
 | psi=>simp only[Fee53,uj5,FifthJet.Trial.umu] at h ⊢;exact_mod_cast h
 | aux=>simp only[Fee53,uj5,FifthJet.Trial.umu] at h ⊢;exact_mod_cast h
 | skip=>exact (ks rfl).elim
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitSpecE53
section UnitPEMoveE48
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem upl {H G c:ℤ} (hH:16<=H) (hd:H∣G)
 (hc:c=G-H*((G/H)%2)) (hg:4*H<=G):4*H<=c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4<=m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4<=m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem upj {H b t:ℤ} (hH:16<=H) (ht:H*b=4*t)
 (le:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases hb:b<=14
 ·left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
namespace ubf
variable {m b ν y z:ℤ}
private theorem XlL (h:FifthJet.Trial.uny .psi m b ν y)
 (pole:m=0->0< z->min 0 b<=y):Info VSz m b ν y z:=by
 have x:=psiInfo h.1 pole
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,
  fun a b=>(h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=>(h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=>⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=>(h.2.2.1 rfl a b).2⟩
private theorem VKe (h:FifthJet.Trial.uny .aux m b ν y):
 Info u1i m b ν y z:=by
 have x:=auxInfo (z:=z) h.1
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
end ubf
theorem uwW.uBTt {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (a48:uwW db dt kind n) (pr:TerminalPointRows kind n)
 (j:ℕ) (hj:4<=j)
 (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (branch:FifthJet.Branch) (V:ℤ)
 (k:FifthJet.Trial) (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0<=Q) (val:zxI t (u8t k) P Q)
 (plus:0<=P.A/\0<=P.B/\P.C+4*Q<=P.B) (bcz:kind=.zero->bc=0)
 (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.lowAllowance)
 (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
 (hsp:t=-512->n.secondDenominator=0):
 let H:ℤ:=((2^j:ℕ):ℤ)
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 let δ:=kind.lowAllowance
 let v:=kind.threeCredit
 let G:=n.secondNumerator
 let K:=n.determinantRoot
 let e:=n.finalSource
 H∣G->H∣n.secondDenominator->
 c=G-H*((G/H) % 2)->
 H*b=4*(n.secondDenominator+K-r+w)->
 -H<=Λ->(b % 2=0->0<=Λ)->
 -2<=h->(G=0->4∣b->0<=h)->(4∣b->-1<=h)->
 (G=H->0<b->b % 4=1->0<=h)->
 (G=0->b=-1->-1<=h)->
 FifthJet.Local branch (G/H) b 0 (Λ/H) V->
 (0<n.secondDenominator->0<=V)->
 FifthJet.Trial.uny k (G/H) b 0 S->
 (k=.psi->G/H=0->0< n.secondDenominator->min 0 b<=S)->
 (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial->
  b=0/\∃ ν:ℤ,0<ν/\
   4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν/\
   H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)/\
   FifthJet.Local branch (G/H) b ν (Λ/H) V/\FifthJet.Trial.uny k (G/H) b ν S)->
 ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ->
 5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
 urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ->
 0<=P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r₀ w₀ δ v G K₀ e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp old pole fresh strong hnear ρ qn qh bo
 rcases a48 with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 ·simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  exact ubf.uBTs pr j hj b Λ h c t bc branch V k S P pzero Q qp val range bc0 bci so hsp hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp old pole fresh strong hnear ρ qn ⟨qh,fun _ rise =>by
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 ·let spec:=u8t k
  let τ:=S
  have step (ν:ℤ) (_:FifthJet.Local branch (G/H) b ν (Λ/H) V)
   (w0:FifthJet.Trial.uny k (G/H) b ν S):Info spec (G/H) b ν τ n.secondDenominator:=by
   unfold spec τ
   cases k with
   | psi=>exact XlL w0 (strong rfl)
   | aux=>exact VKe w0
   | skip=>exact skipInfo w0.1
  have lp:=step 0 old fresh
  obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
  change K₀-2*db=_ at dK
  change r₀-db=_ at dr
  change w₀+db=_ at dw
  change e=0 at de
  have d0:δ=0:=raw.low
  have v0:v=0:=raw.three
  have g0:G=0:=raw.noG
  have i0:bc=0:=by change bc<=δ at bci;omega
  have h0:=hh0 g0
  rw[g0] at lp hc
  rw[dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.second_denominator_nonneg
  obtain ⟨hH,h16,_,_⟩:=H_properties j hj
  change 16<=H at hH
  change 16∣H at h16
  have c0:c=0:=by simpa using hc
  have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
  have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=zeroCost (0-0+0) hH hzd hzdiv
   (by linarith only[hb,dK,dr,dw]) hL0 h0 (hp g0) lp
  have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
   (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
   (by decide) (by decide) zz 0 (by decide) (by norm_num)
  simp only[Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only[v,mul_nonneg qp qn]
 subst dt
 simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
 let r:=r₀-3*d+d%2
 let w:=w₀-d+d%2
 let K:=K₀-2*d
 let a:=n.leading-4*d+2*(d%2)
 have sh:=raw.normalize pr
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  linarith only[hb]
 obtain ⟨τρ,qn',qh',le⟩:=uAlp K r₀ w₀ δ d Q P.B P.C ρ
  (by have:=raw.pos;omega) plus.2.2 qn qh bo
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
  (if 0< G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let spec:=u8t k
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
  (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
  n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 have step (ν:ℤ) (_:FifthJet.Local branch (G/H) b ν (Λ/H) V)
  (w0:FifthJet.Trial.uny k (G/H) b ν S):Info spec (G/H) b ν τ n.secondDenominator:=by
  unfold spec τ
  cases k with
  | psi=>exact XlL w0 (strong rfl)
  | aux=>exact VKe w0
  | skip=>exact skipInfo w0.1
 have lp:=step 0 old fresh
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have ⟨hr0,hK,hs⟩:=sh.basic pr.second_numerator_nonneg
 have he:e=0\/e=1:=pr.second_source_simple
 have hi:δ=0\/δ=1:=sh.low
 have hi':0<=δ:=by omega
 have hz:0<=n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:Point6435 K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,hi',by clear*-v0 hi;omega,hr0,sh.lead,hK,hs,
   fun h=>(v1 h).elim,fun _=>by have par:=sh.parity;clear*-par he hr0;omega,sh.parity⟩
 have so':4*v-3*δ+bc<=2*K-w:=raw.so pr bc bci bcz
 rcases hGcase with h0|hg
 ·obtain ⟨hw,gap,hn⟩:=sh.atZero h0
  rw[h0] at q lp ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zeroCost (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hp h0) lp
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp mod16 hw gap hn (fun h=>(v1 h).elim) zz τρ qn' qh'
 have gp:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear*-h gp<;>omega
 have hgh:H<=G:=by clear*-hH hg;omega
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=upk hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have ve44:v=1->e=1:=fun h=>(v1 h).elim
 have far:w<=r->(2*G-δ<=r\/2*G+a<=w+r)->
  0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py
   (farCost hH (by linarith only[hb,zz]) lp)
 by_cases hcG:n.secondNumerator<=n.crossPolynomial
 ·obtain ⟨h2g,hw⟩:=sh.atFar gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn')
 have hLs:=(ukb pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear
  obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,one,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.atNear gp (lt_of_not_ge hcG) hkw
  have hwit:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,pr.first_denominator_nonneg,sh.pay,hMin]
  have hhL:0<=Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear*-hs' hH;omega,by clear*-hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (step ν one two) hb0 hν hwit hΛ hx hx4
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=>(v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp qn')
 by_cases hw:w<=r
 ·exact add_nonneg (far hw (Or.inr (by clear*-hLf;omega))) (mul_nonneg qp qn')
 obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0<=K-r+w:=by clear*-hw' hK hi;omega
  have tm:=uve hH ht hL0 hh4
  have m2:2*H<=G->spec.rest*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   have bt:0<=b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  exact val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) τρ qn' qh'.1
end ProximityPrize.SubmissionBinaryLower.ube
end UnitPEMoveE48
section UnitAlphaWallHeight6436
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
section GlobalBridge
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>extend jK
local notation "SL48" =>Finset.subset_union_left
local notation "SR48" =>Finset.subset_union_right
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] uhB ujD Ndom
theorem uCau
 (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
 (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
 (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
  (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
 (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
 (cap:∀ i,D.k i<=3)
 (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
 (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
 (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
 (ratioPow:upA A B j e C₄=root ^ (2 ^ (j-4)))
 (hdr:rationalDerivative root≠0)
 (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
 (t:ubf.Window) (range:t.bound ((2^j:ℕ):ℤ))
 (tnsp:t≠.sp)
 (hrange:t=.h512->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ))
 (zeros45:FifthJet.Trial.uADh (J.map jK) (e.map jK) root):
 let degR:ℚ:=spatialDegree R
 let zDen:ℚ:=(B.den.natDegree:ℤ)
 let degK:ℚ:=spatialDegree (udG p q r)
 let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
 let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
 let nOne:ℚ:=(D.n1:ℤ)
 let nThree:ℚ:=(D.n3:ℤ)
 ((DirectCaps70 degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ))\/
  ubf.zbI (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree)\/
  ubf.uiR .p 16 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B))\/
 ubf.VBx (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=hasseR JL eL P Q
 let log:=rationalDerivative root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJnL:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz =>hdr (by
  rw[hz,<- map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz =>hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,rootPlus⟩:=utr root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 have hHpos:0<H:=by unfold H;positivity
 have henL:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[<- Polynomial.map_mul,derivative_map]
  exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have hg:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap B.den))=_
   rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
  rw[hx,mul_one] at hg
  have nz:(data.pointNumbers x m).secondNumerator≠0:=by rw[hg];exact hHpos.ne'
  have h0:(data.pointNumbers x m).secondDenominator=0:=by
   exact pr.coprime_second.resolve_left nz
  rw[h0] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
 have denL:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[dPow,natDegree_pow,natDegree_map_eq_of_injective hjK,Nat.cast_mul]
 have minY43:2*2^j+4*B.den.natDegree<=(alphaY (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.uAA8 B bn width j J e gPow dPow
  obtain ⟨low,high,ld,_,split⟩:=uABM j hj
  have deg:=A.u0d B j J e gPow dPow low high ld split
  rw[deg]
  exact le_max_left _ _
 have minY:4*B.den.natDegree<=(alphaY (C A.eta) B.num B.den).natDegree:=
  (Nat.le_add_left _ _).trans minY43
 let Y41:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Y41n:0<=Y41:=by clear*-minY Y41;unfold Y41;omega
 have capsL (i:ℕ):
  4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ)<=
  8*(B.den.natDegree:ℤ)+Y41:=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (uBFi A B j J e gPow dPow i minY)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have hdeg39:eL.natDegree<=JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective hjK,natDegree_map_eq_of_injective hjK]
  have dg:=(A.uln B bn width).2
  rw[gPow,dPow,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2 ^ j)
  clear*-dg
  omega
 let YE:=if H=256/\Y41=512/\(B.den.natDegree:ℤ)=0 then 0 else Y41
 have ye:0<=YE/\YE<=Y41:=by
  clear*-YE Y41n
  unfold YE
  split<;>omega
 have capE (i:ℕ):
  4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ)<=
  8*(B.den.natDegree:ℤ)+YE:=by
  have d:=capsL i
  unfold YE
  split
  ·next eq =>
   rw[eq.1,eq.2.1,eq.2.2] at d
   rw[eq.1,eq.2.2]
   clear*-d
   omega
  exact d
 obtain ⟨mode,jet,jetNZ,jetCap0,jetLocal,sel,W,Wn,capW0,atW,seven,V70,cert70,R2,R2nz,cap20,at2⟩:=
  FifthJet.Trial.uCZw JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   YE hHpos denL ye.1 capE hdeg39 zeros45
 let Wd:=if rationalDerivative W=0 then W else rationalDerivative W
 let a0:ℤ:=if rationalDerivative W=0 then 0 else if H=64 then 2 else 3
 have rate:ubf.Rate47 a0:=by
  unfold a0 ubf.Rate47
  split_ifs<;>decide
 have pair:a0=0\/(a0=(if H=64 then 2 else 3)/\H*spatialDegree Wd<=H*spatialDegree W-H):=by
  unfold a0 Wd
  by_cases hz:rationalDerivative W=0
  ·exact .inl (if_pos hz)
  rw[if_neg hz,if_neg hz]
  exact .inr ⟨rfl,by nlinarith only[hHpos,ujh W hz]⟩
 have jetCap:H*spatialDegree jet<=FifthJet.Price mode (B.den.natDegree:ℤ)
  ((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear*-mode Y41 ye
  unfold Y41 at ye
  cases mode<;>simp only[FifthJet.Price]<;>omega
 have cap2:4*H*spatialDegree R2<=3*(8*(B.den.natDegree:ℤ)+
  ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear*-Y41 ye
  unfold Y41 at ye
  omega
 let dp:=ext (planeMap pole)
 let dc:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let lead:=planeMap (D.gj 2)
 let sites:Finset L:=((((((terminalSupport dp ∪ (terminalSupport (ext lead) ∪ ((D.gj 2).map jK).roots.toFinset)) ∪ terminalSupport dc) ∪ terminalSupport ds) ∪ (terminalSupport Wd ∪ terminalSupport V70)) ∪ ((terminalSupport W ∪ terminalSupport zV) ∪ (terminalSupport gV ∪ terminalSupport rV))) ∪ (((terminalSupport kV ∪ terminalSupport dV) ∪ (terminalSupport yV ∪ terminalSupport log)) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ (uil D ∪ (terminalSupport jet ∪ ui8 D)))))
 have hsub_ds:terminalSupport ds ⊆ sites:=((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS:spatialDegree ds=(T₀.natDegree:ℤ):=by
  unfold ds
  rw[uec _ _ (nzK _ tn),spatialDegree_algebraMap]
 have hsub_dp:terminalSupport dp ⊆ sites:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have hdP:spatialDegree dp=(pole.natDegree:ℤ):=by
  unfold dp
  rw[uec _ _ (nzK _ pn),spatialDegree_algebraMap]
 have hsub_dc:terminalSupport dc ⊆ sites:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC:spatialDegree dc=(cut.natDegree:ℤ):=by
  unfold dc
  rw[uec _ _ (nzK _ cn),spatialDegree_algebraMap]
 have hsub_Wd:terminalSupport Wd ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have hsub_V70:terminalSupport V70 ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have hsub_W:terminalSupport W ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have hsub_z:terminalSupport zV ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have hsub_g:terminalSupport gV ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have hsub_r:terminalSupport rV ⊆ sites:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have hsub_k:terminalSupport kV ⊆ sites:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have hsub_d:terminalSupport dV ⊆ sites:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have hsub_y:terminalSupport yV ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have hsub_log:terminalSupport log ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have hsub_R:terminalSupport Rexpr ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have hsub_root:terminalSupport root ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have hsub_th:uil D ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have hsub_jet:terminalSupport jet ⊆ sites:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have hsub_one:ui8 D ⊆ sites:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx;simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj];omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (nzK _ D.ucc)]
  exact spatialDegree_algebraMap _
 have hpoint:∀ x∈sites,
  (sel=.aux->H=16->∀d':ubf.Line53,ubf.wtI 16 d'->
   0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
    (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
    (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
    (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x V70)
    (if 0<ord x gV then ord x yV else 0))/\
  (((sel≠.skip->∀(p':ℤ) (d':ubf.Line53),ubf.ubJ p' H->ubf.ub6 (ubf.uj5 sel) p' d'->
   0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
    (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
    (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
    (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x W)
    (if 0<ord x gV then ord x yV else 0))/\
  (sel≠.skip->∀(p':ℤ) (d':ubf.Line53) (u73:ℤ),ubf.ubJ p' H->0<=d'.n->0<=d'.p->0<=d'.l->ubf.weh (ubf.uj5 sel) p' d' u73->
   0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
    (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
    (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
    (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x W)
    (if 0<ord x gV then ord x yV else 0)+u73*ucl.upo A B x))/\
  (sel≠.skip->∀(p':ℤ) (d':ubf.Line53),ubf.ubJ p' H->ubf.u9U (ubf.uj5 sel) p' d'->
   0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
    (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
    (uem D x) (udQ D x) (ucY D x) ((uhB D cut pole x:ℤ)+25*max (2*ord x ds-2) 0)
    (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x W)
    (if 0<ord x gV then ord x yV else 0)))/\
  (∀ (t':ℤ) (P':ubf.Weight) (Q':ℤ),0<=Q'->ubf.ufo t' H->(t'=-512->(B.den.natDegree:ℤ)=0)->
   P'.V=0->ubf.zxI t' (ubf.u8t sel) P' Q'->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B->
  0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
   (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
   (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (udQ D x)
   (ucY D x) (uem D x) (if 0< ord x gV then ord x yV else 0) (H*ord x W)+Q'*(uhB D cut pole x:ℤ))/\
  (sel=.psi->∀ (t':ℤ) (P':ubf.Weight) (Q':ℤ),0<=Q'->ubf.ufo t' H->(t'=-512->(B.den.natDegree:ℤ)=0)->
   P'.V=0->ubf.ValidD50 t' a0 (ubf.um9 a0) P' Q'->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B->
  0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
   (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
   (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (udQ D x)
   (ucY D x) (uem D x) (if 0< ord x gV then ord x yV else 0)
    (H*((14-a0)*ord x W+a0*ord x Wd))+Q'*(uhB D cut pole x:ℤ))/\
  (sel=.skip->0<=pay60 (ord x kV) (2*ord x dV+ord x yV) (ord x gV-ord x rV)
   (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
   (H*(ord x Rexpr-|ord x root|)) (udQ D x) (ucY D x)):=by
  intro x _
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=uk9 j J Jn x
  have hpowE:=uk9 j e en x
  dsimp only at hpowG hpowE
  rw[<- gPow] at hpowG
  rw[<- dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:uf0 j J x=
   (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x=
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hGdiv':((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds:=uAUJ x hPn hQn hcopPQ hWn
  have hΛ_lo: -H<=H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=hlog_bounds.1;nlinarith only[h1,hHpos]
  have hΛ_ev:ord x root % 2=0->0<=H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=hlog_bounds.2 (by rwa [<- hord_root x]);nlinarith only[h2,hHpos]
  have hh_lo: -2<=ord x Rexpr - |ord x root|:=by
   rw[hord_root x];exact uAFp x hJnL hPn hQn hcopPQ hRn
  have hJmult:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have hh_unit:(data.pointNumbers x m).secondNumerator=0->4∣ord x root->
   0<=ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at h4b ⊢
   exact (u0Q x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole:(data.pointNumbers x m).secondNumerator=0->ord x root=-1->
   -1<=ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at hb ⊢
   exact uAUI x hJnL hPn hQn hcopPQ hRn hJ0 hb
  have hh_4:4∣ord x root->-1<=ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact (u0Q x hJnL hPn hQn hcopPQ hRn h4b).1
  have hh_mod1:(data.pointNumbers x m).secondNumerator=H->0<ord x root->
   ord x root % 4=1->0<=ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact uAFq x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have jloc:FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H)
   (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x jet):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact (jetLocal x).1
  have poleJ:0<(data.pointNumbers x m).secondDenominator->0<=ord x jet:=by
   intro hx
   apply (jetLocal x).2
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear*-ht;omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have wloc:FifthJet.Trial.uny sel ((data.pointNumbers x m).secondNumerator/H)
   (ord x root) (ord x (root+1)) (ord x W):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact (atW x).1
  have strongPole:sel=.psi->(data.pointNumbers x m).secondNumerator/H=0->
   0<(data.pointNumbers x m).secondDenominator->min 0 (ord x root)<=ord x W:=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   intro hsel hz0 hpole
   refine (atW x).2 hsel hz0 ?_
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear*-ht;omega
   rw[ht',mul_zero] at he
   exact hpole.ne' he
  have hnearFull:0<(data.pointNumbers x m).secondNumerator->
   0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
    ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
    (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource)->
   0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
    (data.pointNumbers x m).crossPolynomial->
   ord x root=0/\∃ ν:ℤ,0<ν/\
    4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
     ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
      (data.pointNumbers x m).crossPolynomial)<=H*ν/\
    H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root|/\
    (4<=ν->3<=ord x Rexpr - |ord x root|)/\
    ord x (root+1)=ν/\FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
     ν ((H*ord x log)/H) (ord x jet)/\
    FifthJet.Trial.uny sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro hGpos hLF hLS
   have hz0:(data.pointNumbers x m).secondDenominator=0:=by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain ⟨hb0,hνpos,hHν⟩:=
    uAX3 data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν,?_,?_,?_,?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=uAUK x hWn
    nlinarith only[hne,hHpos]
   ·rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<- hord_root x];exact hb0
    exact (u2H x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<- hord_root x];exact hb0
    exact (u2H x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
   ·rw[rootPlus hr1 x hb0] at jloc wloc
    exact ⟨rootPlus hr1 x hb0,jloc,wloc⟩
  have hnear:0<(data.pointNumbers x m).secondNumerator->
   0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
    ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
    (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource)->
   0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
    (data.pointNumbers x m).crossPolynomial->
   ord x root=0/\∃ ν:ℤ,0<ν/\
    4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
     ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
      (data.pointNumbers x m).crossPolynomial)<=H*ν/\
    H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root|/\
    (4<=ν->3<=ord x Rexpr - |ord x root|)/\
    FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
     ν ((H*ord x log)/H) (ord x jet)/\
    FifthJet.Trial.uny sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro ax bx cx
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,rest⟩:=hnearFull ax bx cx
   exact ⟨w,z,wt,jt,yt,xt,uv,rest⟩
  have one:=uAjF (D:=D) x
  have one0:0<=uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp->(data.pointNumbers x m).secondDenominator=0:=
   fun h =>(tnsp h).elim
  constructor
  ·intro sel70 H70 d' valid
   have solo (u:ℤ) (eq:ord x (root+1)=u):
    ubf.Info ubf.whm ((data.pointNumbers x m).secondNumerator/H) (ord x root)
     u (ord x V70) (data.pointNumbers x m).secondDenominator:=by
    obtain ⟨h1,h2,h3⟩:=(cert70 sel70).2 x
    rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',<-eq]
    exact ubf.uApW h1 h2 h3
   have basic:ubf.Info ubf.whm ((data.pointNumbers x m).secondNumerator/H) (ord x root)
    0 (ord x V70) (data.pointNumbers x m).secondDenominator:=by
    obtain ⟨h1,h2,h3⟩:=(cert70 sel70).2 x
    rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
    exact ubf.uApW h1.forget (by intros;omega) (by intros;omega)
   have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
   have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
   obtain ⟨hH,h16,_,_⟩:=H_properties j level
   have value:=(moved x m kind atSite pr).uDMO (S:=ord x V70) pr
    one0 one (fun eq =>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
    hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
    basic hh_pole
    (by
     intro h1 h2 h3
     obtain ⟨w,z,wt,jt,yt,xt,uv,eq,_⟩:=hnearFull h1 h2 h3
     exact ⟨w,z,wt,jt,yt,xt,uv,solo z eq⟩)
    (by unfold ubf.ubJ;rw[if_neg (by decide)];exact H70) valid
   unfold ubf.Line53.atSite at value
   exact value
  constructor
  ·constructor
   ·constructor
    ·intro ks p' d' lev eligible
     have valid:=eligible.2.2.2
     have ne:((ubf.uj5 sel):ubf.Mode53)≠.even:=ubf.uj5.ne sel
     rw[ite_eq_right ne] at valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
     have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
     obtain ⟨hH,h16,_,_⟩:=H_properties j level
     have value:=(moved x m kind atSite pr).utj (m:=(ubf.uj5 sel)) (S:=ord x W) pr
      one0 one (fun eq =>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
      hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (by rw[ubf.uj5.bare];exact ubf.uj5.read ks wloc.forget strongPole) (fun _ =>hh_pole) (fun h=>False.elim (h.elim (ubf.uj5.nf sel) (ubf.uj5.ng sel)))
      (by
       intro h1 h2 h3
       obtain ⟨w,z,wt,jt,yt,xt,uv,_,fresh⟩:=hnear h1 h2 h3
       exact ⟨w,z,wt,jt,yt,xt,uv,ubf.uj5.read ks fresh strongPole⟩)
      lev valid
     unfold ubf.Line53.atSite at value
     exact value
    ·intro ks p' d' u73 lev hn73 hp73 hl73 valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
     have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
     obtain ⟨hH,h16,_,_⟩:=H_properties j level
     have value:=(moved x m kind atSite pr).uA33 (m:=(ubf.uj5 sel)) (S:=ord x W) pr
      one0 one (fun eq =>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
      hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (by rw[ubf.uj5.bare];exact ubf.uj5.read ks wloc.forget strongPole) (fun _ =>hh_pole) (fun h=>False.elim (h.elim (ubf.uj5.nf sel) (ubf.uj5.ng sel)))
      (by
       intro h1 h2 h3
       obtain ⟨w,z,wt,jt,yt,xt,uv,_,fresh⟩:=hnear h1 h2 h3
       exact ⟨w,z,wt,jt,yt,xt,uv,ubf.uj5.read ks fresh strongPole⟩)
      (by rw[ucj];omega) (by rw[ucj];omega)
      (by rw[ucj];omega) lev valid
     unfold ubf.Line53.atSite at value
     unfold ucl.upo
     rw[hδ_eq,hv_eq]
     exact value
   ·intro ks p' d' lev eligible
    have valid:=eligible.2.2.2
    have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
    have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
    obtain ⟨hH,h16,_,_⟩:=H_properties j level
    have value:=(moved x m kind atSite pr).uA30 (m:=(ubf.uj5 sel)) (S:=ord x W) pr
     one0 one (fun eq =>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
     hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
     (by rw[ubf.uj5.bare];exact ubf.uj5.read ks wloc.forget strongPole) (fun _ =>hh_pole) (fun h=>False.elim (h.elim (ubf.uj5.nf sel) (ubf.uj5.ng sel)))
     (by
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,fresh⟩:=hnear h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,ubf.uj5.read ks fresh strongPole⟩)
     lev valid
    unfold ubf.Line53.atSite at value
    exact value
  constructor
  ·intro t' P' Q' qp rg sp vz val plus
   have zv:t'=-512->(data.pointNumbers x m).secondDenominator=0:=by
    intro h
    exact uAEx x B.den (by exact_mod_cast sp h)
   exact (moved x m kind atSite pr).old.uBTt pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (uf0 j J x) t' (uem D x)
    mode (ord x jet) sel (ord x W) P' vz Q' qp val plus (fun eq =>up1 (eq ▸ atSite)) rg one0 one hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
    hh_lo hh_unit hh_4 hh_mod1 hh_pole jloc.forget poleJ wloc.forget strongPole hnear (uhB D cut pole x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 cut pole x atSite pr)
    (data.uAV5 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
  constructor
  ·intro psi t' P' Q' qp rg sp vz val plus
   have zv:t'=-512->(data.pointNumbers x m).secondDenominator=0:=by
    intro h
    exact uAEx x B.den (by exact_mod_cast sp h)
   have blend (ν:ℤ) (wn:FifthJet.Trial.uny sel ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) ν (ord x W)):
    ubf.uzt a0 ((data.pointNumbers x m).secondNumerator/H)
     (data.pointNumbers x m).secondDenominator (ord x root) ν
     ((14-a0)*ord x W+a0*ord x Wd):=by
    rw[psi] at wn
    refine ⟨ord x W,ord x Wd,rfl,wn,strongPole psi,?_,?_,?_⟩
    ·unfold Wd
     split
     ·clear*-W x;omega
     next nz =>exact ugV x Wn nz
    ·intro z
     have dz:rationalDerivative W=0:=by
      by_contra nu
      unfold a0 at z
      rw[if_neg nu] at z
      split at z<;>clear*-z<;>omega
     by_contra no
     exact (uq2 x Wn (by clear*-no;omega)).1 dz
    ·intro nz hj hb
     have dd:rationalDerivative W≠0:=by
      intro eq
      exact nz (by unfold a0;rw[if_pos eq])
     unfold Wd
     rw[if_neg dd]
     rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne'] at hj
     exact seven psi x hj hb dd
   refine (moved x m kind atSite pr).old.uBTr pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (uf0 j J x) t' (uem D x)
    (ord x jet) a0 rate ((14-a0)*ord x W+a0*ord x Wd) P' vz Q' qp val plus (fun eq =>up1 (eq ▸ atSite)) rg one0 one hs zv
    (ucl.uy8 data x m pr) hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
    hh_lo hh_unit hh_4 hh_mod1 hh_pole (blend 0 wloc.forget) ?_ (uhB D cut pole x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 cut pole x atSite pr)
    (data.uAV5 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,jj⟩:=hnear a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,blend z jj⟩
  intro ks
  refine uBTx pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (uf0 j J x) (uem D x)
   one0 hs hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 ?_ ?_ ?_
  ·rw[ks] at wloc
   exact wloc.1.2
  ·intro eq beq
   have hj:(JL.rootMultiplicity x:ℤ)=1:=by
    rw[hJmult] at eq
    exact mul_left_cancel₀ hHpos.ne' (eq.trans (mul_one H).symm)
   exact FifthJet.Trial.earn60 hJnL henL rn hr1 (at2 ks) hRn x hj (copL x hj) beq
  ·intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,_⟩:=hnear a b c
   exact ⟨w,z,wt,jt,yt,xt,uv⟩
 have hone_sum:=urE D sites hsub_one
 have hth_sum:=uo9 D cap sites hsub_th
 have hlow_sum:=umP D sites
 have hc_cap:=u09 A B j J e Jn en df gPow dPow sites
 have hR_cap:=uAGf A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
 have hlog_deg:spatialDegree log<=-1:=utG rn hdr
 have hlog_le0:H*spatialDegree log<=-H:=by nlinarith only[hlog_deg,hHpos]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have hsum_R_mul:
  4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites,|ord x root|))<=
   8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[<- Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have hroot_sum:
  H*spatialDegree root=4*((B.den.natDegree:ℤ)+spatialDegree kV -
   (2*spatialDegree dV+spatialDegree yV)+(spatialDegree gV-spatialDegree rV)):=by
  have hx:∀ x∈sites,H*ord x root=4*(ord x zV+ord x kV -
   (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain ⟨kind,site⟩:=ujT D cap x
   obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
   exact u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq:=Finset.sum_congr (rfl:sites=sites) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,
   ucW root sites hsub_root,ucW zV sites hsub_z,hdZ,
   ucW kV sites hsub_k,ucW dV sites hsub_d,
   ucW gV sites hsub_g,ucW yV sites hsub_y,
   ucW rV sites hsub_r] using eq
 have numL:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U:ℤ:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have heq:H*(spatialDegree root-4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ)))=
  8*(B.den.natDegree:ℤ)+2*spatialDegree (udG p q r)-4*U-4*spatialDegree R:=by
  unfold U
  unfold kV dV yV gV rV at hroot_sum
  linarith only[hroot_sum,numL,denL,hdK,hdD,hdR,hdY,hdG]
 rw[heq] at capW0
 rw[mul_assoc] at capW0
 let delta:=8*(B.den.natDegree:ℤ)+2*spatialDegree (udG p q r)-4*U-4*spatialDegree R
 have capW:2*(H*spatialDegree W)<=sel.umu (B.den.natDegree:ℤ) Y41 delta:=by
  refine capW0.trans ?_
  unfold delta
  cases sel<;>simp only[FifthJet.Trial.umu]<;>omega
 have hcDiv:H∣∑ x∈sites,uf0 j J x:=by
  apply Finset.dvd_sum
  intro x _
  exact dvd_mul_right _ _
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps44:=ucG.Vnd A B j J e Jn en gPow dPow num43 sites
 have min43:4*(B.den.natDegree:ℤ)+2*H<=((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast minY43
 obtain ⟨mn,dz,dy,dc'⟩:=uAXL A B bn width j J e gPow dPow sites
 have caps:=ucG.usJ A B j J e Jn en gPow dPow num43 sites
 have extraFlat71:=ucG.VZ7
  (fun f h y=>ucG.uADG.VTU (algebraMap BF64 _) f h y)
  A B j J e Jn en df gPow dPow num43 sites
 have rec49:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole sites
 have bsum:(∑x∈sites,(uhB D cut pole x:ℤ))+25*(∑x∈sites,max (2*ord x ds-2) 0)<=
  (ujD D cut pole:ℤ)+(ukG T₀:ℤ):=by
  exact add_le_add rec49 (by rw[Finset.mul_sum];exact uAkK T₀ tn sites)
 let claim65:=fun (ks:sel≠.skip)=>ubf.uAo2 (sp:=ucl.uqW A B) bsum (m:=(ubf.uj5 sel)) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*spatialDegree W) caps extraFlat71 (by positivity) mn hc_cap hsum_R_mul dz dy dc'
  (dvd_mul_right _ _) hdK hlow_sum rec49 hlog_le0 (by
  have cast:=ubf.uj5.fee (y:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) ks capW
  unfold delta at cast
  push_cast at cast ⊢
  exact cast) (by
   intro hf
   exact (ubf.uj5.nf sel hf).elim) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).2.1.1.1 ks p' d' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW W sites hsub_W,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' u73 lev hn73 hp73 hl73 valid
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).2.1.1.2 ks p' d' u73 lev hn73 hp73 hl73 valid)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW W sites hsub_W,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum,ucl.uACI A B sites hsub_g] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).2.1.2 ks p' d' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW W sites hsub_W,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total)
 by_cases use76:ubf.zbI (cut.natDegree:ℤ) (pole.natDegree:ℤ) (ujD D cut pole:ℤ) (T₀.natDegree:ℤ) (spatialDegree R) (B.den.natDegree:ℤ)
  (spatialDegree (udG p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ)
 ·dsimp only
  left;left;right
  unfold U at use76
  push_cast at use76 ⊢
  exact use76
 have paid70 (sel70:sel=.aux) (H70:H=16):u7d (spatialDegree R) (B.den.natDegree:ℤ)
  (spatialDegree (udG p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ):=by
  have fee70:2*(H*spatialDegree V70)<=3*(4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
   have hv:=(cert70 sel70).1
   rw[mul_assoc] at hv
   clear*-hv ye Y41
   unfold Y41 at ye
   omega
  have totalHigh:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.uDbN)
  simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
   ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
   ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
   ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
   hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
   osum,asum] at totalHigh
  rw[hdG,hdY,hdR,hdD] at totalHigh
  have totalJ:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.uDbO)
  simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
   ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
   ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
   ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
   hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
   osum,asum] at totalJ
  rw[hdG,hdY,hdR,hdD] at totalJ
  have totalT:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.jr1)
  simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
   ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
   ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
   ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
   hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
   osum,asum] at totalT
  rw[hdG,hdY,hdR,hdD] at totalT
  by_cases sm:((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=4500
  ·exfalso
   apply use76
   have totalF:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.FoO)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at totalF
   rw[hdG,hdY,hdR,hdD] at totalF
   have totalN:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.jg0)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at totalN
   rw[hdG,hdY,hdR,hdD] at totalN
   have totalG5:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.d_aux_g5_valid)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at totalG5
   rw[hdG,hdY,hdR,hdD] at totalG5
   exact ubf.qSf (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ)) (δ:=(T₀.natDegree:ℤ))
    (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)))
    hc_cap hdK hlow_sum (by exact hlog_le0.trans (by rw[H70]))
    fee70 caps.direct (by rw[H70] at min43;exact min43) sm rec49 totalT totalF totalN
    (ubf.qSf_g5_row (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ)) (δ:=(T₀.natDegree:ℤ))
     (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)))
     hc_cap hdK hlow_sum (by exact hlog_le0.trans (by rw[H70])) fee70 totalG5)
  have auxPair:=ucG.pair76 A B j J e Jn en gPow dPow num43 sites H70
  dsimp only at auxPair
  have band76:17248<=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)\/
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=2000\/
   100*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites<=
    51200+53*((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
   clear*-auxPair sm
   omega
  have pow16:(2:ℕ)^j=2^4:=by unfold H at H70;exact_mod_cast H70
  have band73:=ucG.uA2fStrict A B J e Jn en
   (by rw[<-pow16];exact gPow) (by rw[<-pow16];exact dPow) (by rw[<-pow16];exact num43) sites
  dsimp only at band73
  exact ubf.uDbP (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ)) (δ:=(T₀.natDegree:ℤ))
   (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)))
   hc_cap hsum_R_mul hdK hlow_sum (by exact hlog_le0.trans (by rw[H70]))
   (by positivity) (by positivity) (by positivity) fee70 caps.direct (by clear * - sm;omega)
   (by clear * - band73 band76;omega) band76 totalHigh totalJ totalT
 have paid:=ubf.uBU5 t sel H (spatialDegree R) (B.den.natDegree:ℤ)
  (spatialDegree (udG p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ (cut.natDegree:ℤ) (pole.natDegree:ℤ) (ujD D cut pole:ℤ) (by positivity) (by positivity) hdK hc_cap hlog_le0 hsum_R_mul hlow_sum
  capW (fun ks =>by
   have bill:=Finset.sum_le_sum (fun x hx =>(hpoint x hx).2.2.2.2 ks)
   simp only[pay60,Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW gV sites hsub_g,ucW rV sites hsub_r,ucW kV sites hsub_k,
    ucW dV sites hsub_d,ucW yV sites hsub_y,ucW log sites hsub_log,
    hth_sum] at bill
   rw[hdG,hdY,hdR,hdD] at bill
   unfold U
   linarith only[bill,hdK,hc_cap,hlow_sum,hlog_le0,hsum_R_mul,hHpos])
  range min43 caps44 a0 (H*spatialDegree Wd) pair
  (fun psi a t' P' Q' qp ha rg sp vz val plus =>by
   subst a
   have sum43:=Finset.sum_le_sum (fun x hx =>(hpoint x hx).2.2.2.1 psi t' P' Q' qp rg sp vz val plus)
   simp only[ubf.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW jet sites hsub_jet,ucW log sites hsub_log,ucW W sites hsub_W,
    ucW Wd sites hsub_Wd,ucW dc sites hsub_dc,hdC,ucW dp sites hsub_dp,hdP,hone_sum,hth_sum,hdZ] at sum43
   rw[hdG,hdY,hdR,hdD] at sum43
   have hx:H*((14-a0)*spatialDegree W+a0*spatialDegree Wd)=
    (14-a0)*(H*spatialDegree W)+a0*(H*spatialDegree Wd):=by ring
   rw[hx] at sum43
   have rec49:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
    exact_mod_cast usT D cut pole sites
   exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
  (fun t' P' Q' qp rg sp vz val plus =>by
   have sum43:=Finset.sum_le_sum (fun x hx =>(hpoint x hx).2.2.1 t' P' Q' qp rg sp vz val plus)
   simp only[ubf.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW jet sites hsub_jet,ucW log sites hsub_log,ucW W sites hsub_W,
    ucW dc sites hsub_dc,hdC,ucW dp sites hsub_dp,hdP,hone_sum,hth_sum,hdZ] at sum43
   rw[hdG,hdY,hdR,hdD] at sum43
   have rec49:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
    exact_mod_cast usT D cut pole sites
   exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
  ((((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)):ℚ) (fun hh ks=>by
   have w:=claim65 ks
   have heq:min H 2048=16:=by omega
   rw[heq] at w
   constructor
   ·intro hsel
    rw[hsel] at w
    have uz8:=paid70 hsel hh
    push_cast at uz8 ⊢
    exact uz8
   ·intro hsel
    rw[hsel] at w
    have uz8:=ubf.uCSL w.qy1.plain (by positivity) (by positivity) (by positivity)
    push_cast at uz8 ⊢
    exact uz8)
 dsimp only
 rcases paid with src|⟨lo,ks⟩
 ·left
  rcases src with easy|⟨hh,psi⟩
  ·left;left;unfold U at easy;push_cast at easy ⊢;exact easy
  right
  have w:=claim65 (by rw[psi];intro h;cases h)
  rw[psi] at w
  have heq:min H 2048=16:=by omega
  rw[heq] at w
  unfold U at w
  push_cast at w ⊢
  exact w
 right
 have levels:=(ubf.uASd j H rfl lo).1
 right
 refine ⟨(ubf.uj5 sel),min H 2048,ubf.uj5.ne sel,levels,(fun h=>False.elim (ubf.uj5.nf sel h)),(fun h=>False.elim (ubf.uj5.ng sel h)),?_⟩
 have claim:=claim65 ks
 unfold U at claim
 push_cast at claim ⊢
 exact ⟨claim.qy1.plain,fun _ =>claim⟩
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.ube
end UnitAlphaWallHeight6436
end ProofsAlphaWallHeight6436
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
private theorem uCbX77 (data:A.TerminalData B r) (x:L) (m:ℤ) {kind:TerminalSiteKind}
 (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.secondNumerator->n.finalSource=0->0<n.firstNumerator->n.initialSource=0:=by
 intro n hg hz ha
 have away:kind.isNode=0:=by
  have node:=pr.originY1
  change kind.isNode=1->n.finalSource=(if 0<n.secondNumerator then 1 else 0) at node
  rw[if_pos hg,hz] at node
  have cases0:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
  omega
 have loc:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
 have cp:IsCoprime A.G A.layer.den:=by
  obtain ⟨u,v,h⟩:=A.layer.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine ⟨u*iv,v-u*iv*A.nu,?_⟩
  unfold NativeAlphaData.G alphaG
  calc
   _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
   _=_:=by rw[unit,mul_one,h]
 have mn:Ndom≠0:=by
  intro z
  have h:=ucP.udu
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (planeMap Ndom))=0:=site.site_values.1.trans away
 change 0<ord x (ext (planeMap A.G)) at ha
 change ord x (ext (planeMap A.Y))=0
 rw[ucj] at ha O ⊢
 have gm:(A.G.map jK).eval x=0:=by
  by_contra nx
  rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
  exact lt_irrefl _ ha
 have dm:(A.layer.den.map jK).eval x≠0:=by
  intro en
  obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
  have H:=congrArg (eval x) h
  change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
  simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
  exact zero_ne_one H
 have mm:(Ndom.map jK).eval x≠0:=by
  intro z
  have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
  omega
 have ym:(A.Y.map jK).eval x≠0:=by
  intro z
  have H:=congrArg (fun p:K[X]=>(p.map jK).eval x) loc
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
   z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
  exact mul_ne_zero mm (pow_ne_zero 4 dm) H
 rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
def Tiny77 (x:ℕ->ℚ) (z db dp back:ℚ):Prop:=
 uwR 17 0 22 10 5 0 7 1 2 2 x z (-32*db-15*dp)/\
 uwR 500 0 500 165 120 (-99) 137 59 56 43 x z (7*back-587*db-274*dp)
def u9V77 (x:ℕ->ℚ) (z db dt back δ:ℚ):Prop:=
 (zi8 x z db δ back/\Tiny77 x z db dt back)\/
 ∃P:ℤ,ubf.uwV P/\
  (32<=P/\T60.ji7 P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))/\
  ubf.upH .even P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z)
private theorem uCA677 (data:A.TerminalData B r) (input:NativeInputs A r)
 (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
 (j:ℕ) (level:4<=j) (large:32<=((2^j:ℕ):ℤ))
 (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (hpower:xUC data j) (dr74:rationalDerivative (rho data)=0)
 :u9V77 (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
  (ujD D cut pole) T₀.natDegree:=by
 right
 let H:=((2^j:ℕ):ℤ)
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=planeMap (D.gj 2)
 let db:=ext (planeMap cut)
 let dt:=ext (planeMap pole)
 let ds:=ext (planeMap T₀)
 let sites:Finset L:=((
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset) ∪ terminalSupport db) ∪ (terminalSupport dt ∪ terminalSupport ds) ∪
   (terminalSupport (ext A.layer.next) ∪ terminalSupport (T60.ur9 A))
 let joint:=ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have sds:terminalSupport ds ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgds:spatialDegree ds=T₀.natDegree:=by rw[uec jK _ (plane_ne tn)];exact spatialDegree_algebraMap _
 have sdb:terminalSupport db ⊆ sites:=by intro x hx;simp[sites,hx]
 have sdt:terminalSupport dt ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgdb:spatialDegree db=cut.natDegree:=by rw[uec jK _ (plane_ne cn)];exact spatialDegree_algebraMap _
 have dgdt:spatialDegree dt=pole.natDegree:=by rw[uec jK _ (plane_ne pn)];exact spatialDegree_algebraMap _
 have sg:terminalSupport g ⊆ sites:=by intro x hx;simp[sites,hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx;simp[sites,hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx;simp[sites,hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx;simp[sites,hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx;simp[sites,hx]
 have sv:uil D ⊆ sites:=by intro x hx;simp[sites,hx]
 have sb:ui8 D ⊆ sites:=by intro x hx;simp[sites,hx]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx;simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj];omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (plane_ne D.ucc)]
  exact spatialDegree_algebraMap _
 have bd:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by exact_mod_cast usT D cut pole sites
 have low:=umP D sites
 have charge:=u09 A B j J e Jn en df gPow dPow sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 obtain ⟨mn,dz,dy,dc⟩:=uAXL A B input.bn input.width j J e gPow dPow sites
 have caps:=ucG.usJ A B j J e Jn en gPow dPow num43 sites
 have extraFlat71:=ucG.VZ7
  (fun f h y=>ucG.uADG.VTU (algebraMap BF64 _) f h y)
  A B j J e Jn en df gPow dPow num43 sites
 have levels:=(ubf.uASd j H rfl large).1
 let U:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have later (P:ℤ) (d':ubf.Line53) (lev:ubf.ubJ P H)
  (eligible:ubf.ub6 .even P d') (x:L) (_:x∈sites):
  0<=d'.val (ord x k-2*ord x db-ord x dt) (2*ord x d+ord x y-ord x db-ord x dt-ord x ds)
   (ord x y) (ord x g-ord x rv+ord x db-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dt) (ord x g)
   (uf0 j J x) (uem D x) (udQ D x) (ucY D x)
   (uhB D cut pole x:ℤ) (2*ord x ds) 0 0 0 0 (if 0<ord x g then ord x y else 0):=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=uk9 j J Jn x
  have hz:=uk9 j e en x
  dsimp only at hg hz
  rw[<- gPow] at hg
  rw[<- dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 j J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change uf0 j J x=
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)):=by
   have h:=hpower x m pr
   dsimp only at h
   rw[show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))=
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  rw[ai,av]
  have bcz:kind=.zero->uem D x=0:=by intro h;subst kind;exact up1 atSite
  obtain ⟨hh,h16,_,_⟩:=H_properties j level
  have one:=uAjE (D:=D) x
  rw[ai] at one
  have one0:0<=uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.cap input.primitive x
  rw[ai,av] at hs
  have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite cut pole pr
  have ticket:=data.utH input.p2 input.q2 input.r2 cut pole x atSite pr input.bn input.qn direct
  have valid:=eligible.2.2.2
  rw[ite_eq_left rfl] at valid
  obtain ⟨dz',_,good⟩:=valid
  have val:=(moved x m kind atSite pr).even53 pr one0 one bcz hs (Int.natCast_nonneg _) ticket
   hh h16 hGdiv hc km dz' lev good (uCbX77 data x m atSite pr)
  simp only[ubf.Line53.atSite,ubf.Line53.val,dz',zero_mul] at val ⊢
  exact val
 have claim:=ubf.uBTM (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))
  (S:=0) (x:=0) («L»:=0) caps extraFlat71 (by positivity) mn charge (by simp;positivity) dz dy dc
  (dvd_zero _) hk low bd (Or.inr rfl) (by simp[ubf.Fee53]) (by
   intro P d' lev eligible
   have valid:=eligible.2.2.2
   rw[ite_eq_left rfl] at valid
   have total:=Finset.sum_nonneg (later P d' lev eligible)
   have zero:=valid.1
   simp only[ubf.Line53.val,zero,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW g sites sg,ucW rv sites sr,ucW k sites sk,
    ucW d sites sd,ucW y sites sy,uo9 D input.cap sites sv,
    urE D sites sb,osum,asum,ucW db sites sdb,ucW dt sites sdt,
    ucW ds sites sds,dgdb,dgdt,dgds,Finset.sum_const_zero] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold U at claim
 push_cast at claim
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at claim
 simp only[terminalCoordinates] at claim
 push_cast at claim
 refine ⟨min H 2048,levels,⟨le_min large (by decide),?_⟩,?_⟩
 ·constructor
  ·intro hp
   have hj:j=5:=by
    have val:H=32:=by omega
    have pow:(2:ℕ)^j=2^5:=by exact_mod_cast (show ((2^j:ℕ):ℤ)=((2^5:ℕ):ℤ) from val)
    exact Nat.pow_right_injective (by decide:2>(1:ℕ)) pow
   subst j
   have sf:terminalSupport (ext A.layer.next)⊆sites:=by intro x hx;simp[sites,hx]
   have st:terminalSupport (T60.ur9 A)⊆sites:=by intro x hx;simp[sites,hx]
   have fees:=T60.Fqg data input J e Jn en gPow dPow hpower dr74 sites sg sr sk sd sy sv sb sf st asum osum
   push_cast at fees
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at fees
   rw[u5t (A:=A) (B:=B) (r:=r)] at fees
   refine ⟨_,_,claim.1,?_,claim.2.2⟩
   simp only[terminalCoordinates] at fees ⊢
   push_cast at fees ⊢
   exact fees
  ·intro hp
   have hH:H=64\/H=128:=by omega
   have hj:5<=j:=by
    by_contra! h
    have small:(2:ℕ)^j<=2^4:=Nat.pow_le_pow_right (by decide) (by omega)
    have smallZ:H<=16:=by dsimp only [H];exact_mod_cast small
    omega
   have sf:terminalSupport (ext A.layer.next)⊆sites:=by intro x hx;simp[sites,hx]
   have st:terminalSupport (T60.ur9 A)⊆sites:=by intro x hx;simp[sites,hx]
   have fees:=T60.FBO data input j hj hH J e Jn en gPow dPow hpower dr74 sites sg sr sk sd sy sv sb sf st asum osum
   push_cast at fees
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at fees
   rw[u5t (A:=A) (B:=B) (r:=r)] at fees
   have eq:min H 2048=H:=min_eq_left (by omega)
   refine ⟨_,_,claim.1,?_,claim.2.2⟩
   simp only[terminalCoordinates] at fees ⊢
   push_cast at fees ⊢
   rw[eq]
   exact fees
 simp only[terminalCoordinates]
 push_cast
 exact ⟨_,_,_,_,claim⟩
theorem uDiY77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
 (j:ℕ) (level:4<=j)
 (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (f:EL) (hf:rho data=f^(2^(j-2))) (hdr:rationalDerivative f=0):
 EvenPlus (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)\/
 u9V77 (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
  (ujD D cut pole) T₀.natDegree:=by
 have fn:f≠0:=by
  intro z
  exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have he:xUC data j:=by
  have fe: ∀ x:L,ord x f % 2=0:=
   (utr f fn).2.2.2.2.2.1 hdr
  intro x m kind pr
  dsimp only
  have hr:=rho_order data x m pr
  dsimp only at hr
  have pow:(2:ℕ)^j=2^(j-2)*4:=by
   rw[<- show (2:ℕ)^2=4 by decide,<- pow_add,Nat.sub_add_cancel (by omega)]
  obtain ⟨v,hv⟩:=Int.dvd_iff_emod_eq_zero.mpr (fe x)
  rw[<- hr,hf,ord_pow x fn,pow,hv]
  exact ⟨v,by push_cast;ring⟩
 have ge:16<=((2^j:ℕ):ℤ):=by
  have h:(2:ℕ)^4<=2^j:=Nat.pow_le_pow_right (by decide) level
  exact_mod_cast h
 have old:=uDiY data input cut pole T₀ cn pn tn moved j level J e Jn en df gPow dPow f hf hdr
 by_cases sm:j=4
 ·subst j
  obtain ⟨f₈,sq⟩:=(uh9 f).mp hdr
  have f8n:f₈≠0:=by intro z;apply fn;rw[sq,z];simp
  have hf8:rho data=f₈^8:=by rw[hf,sq,<-pow_mul];rfl
  have pay72:=uCBD data input (Or.inr ge) J e Jn en df gPow dPow he f₈ f8n hf8
  by_cases dz:rationalDerivative f₈=0
  ·left;left
   exact pay72 false (by simp [dz]) 202568 113359 84205 16375 54000 25000 44250 0 18125 0 0 (by decide) (by simp)
    (by decide) (by decide) 0 0 (fun _=>by simp)
    (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero,zero_add] using uCBL st)
  rcases old with early | tiny | packed
  ·exact .inl early
  ·exact .inr (.inl ⟨tiny,T60.strong53_zi8_g5 data input (Or.inr ge) J e Jn en df
    gPow dPow he f₈ f8n hf8 dz cut pole T₀ cn pn tn moved⟩)
  ·exact .inr (.inr packed)
 have lvl:32<=((2^j:ℕ):ℤ):=by
  have hp:(32:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 5<=j by omega)
  exact_mod_cast hp
 have dr74:rationalDerivative (rho data)=0:=by
  have eq:(2:ℕ)^(j-2)=2^(j-3)*2:=by rw[<-pow_succ,show j-3+1=j-2 by omega]
  rw[hf,eq,pow_mul,uhJ]
 exact Or.inr (uCA677 data input cut pole T₀ cn pn tn moved j level lvl J e Jn en df gPow dPow he dr74)
end
end ProximityPrize.SubmissionBinaryLower.ucl
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table
def uAZH77 (x:ℕ->ℚ) (z db dt back δ:ℚ) (boost:ℚ:=0):Prop:=
 ((ufj x/\lossE x/\ubf.VBx db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23))\/
 (upy x/\uo1 x/\u9V77 x z db dt back δ))\/
 (ufj x/\lossE x/\(ubf.uiR .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)\/
  ubf.uiR .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)))
def wcc77 (x:ℕ->ℚ) (z db dt back δ:ℚ) (boost:ℚ:=0):Prop:=
 uAZH77 x z db dt back δ boost\/zbI db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)
theorem wcc77.forget {x:ℕ->ℚ} {z db dp back δ boost:ℚ}
 (p:wcc77 x z db dp back δ boost):wcc x z db dp back δ boost:=by
 rcases p with ((a | ⟨ri,le,h⟩) | b) | c
 ·exact .inl (.inl (.inl a))
 ·exact .inl (.inl (.inr ⟨ri,le,h.imp And.left id⟩))
 ·exact .inl (.inr b)
 ·exact .inr c
section
open Polynomial ubl ubY ucB ubQ ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem nativeEvenScore77 {boost:ℚ}
 (ri:upy (terminalCoordinates A B r)) (le:uo1 (terminalCoordinates A B r))
 (data:A.TerminalData B r) (input:NativeInputs A r)
 (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
 (j:ℕ) (level:4<=j)
 (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (f:EL) (hf:rho data=f^(2^(j-2))) (hdr:rationalDerivative f=0):
 EvenPlus (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)\/
 wcc77 (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
  (ujD D cut pole) T₀.natDegree boost:=by
 exact (uDiY77 data input cut pole T₀ cn pn tn moved j level J e Jn en df gPow dPow f hf hdr).imp_right
  (fun h => .inl (.inl (.inr ⟨ri,le,h⟩)))
end
end ProximityPrize.SubmissionBinaryLower.ucl
