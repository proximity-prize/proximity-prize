import ProximityPrize.SubmissionBinaryLower.ProbeClaim72
import ProximityPrize.SubmissionBinaryLower.ShiftPass73
import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.Charge32Extra71
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.AuxBill70
import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.SKApply60
set_option Elab.async false
set_option linter.all false
section ProofsShiftNative73
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ubl ubY ucB ubQ ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem K9T (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L) (d:ℤ):
  let U:=k3t (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let H:ℤ:=((2^j:ℕ):ℤ)
  2*H<=d->4*z+d<=y →
  (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-d)) →
  (∀k:ℤ,k=512\/k=4096->4*z+k<=y→
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-k))->k<=d)->min H 2048=128->uxY.Shape z y (kz0 (A.secondG B) U sites) d:=by
 intro U y z H early lim cap0 reb hh
 have hj:j=7:=by
  have hp:((2^j:ℕ):ℤ)=128:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^7:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 by_cases big:12032<=y
 ·exact Or.inr (.inl big)
 have ld: (linear emb low7).natDegree=256:=udv emb low7 8 uqC.1 uqC.2
 have hd: (linear emb high7).natDegree=4096:=udv emb high7 12 YMJ.1 YMJ.2
 obtain ⟨S,a,f,ej,_,dy,_,dz,bound⟩:=kz3 A B 7 J e jn en gd ed num sites low7 high7 4096
  (by decide) ld YMt
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change Frame S 512 4096 (linear emb high7) (linear emb low7) a at f
 have de:S.e=e:=by
  have dx:=A.u0d B 7 J e gd ed (linear emb low7) (linear emb high7) ld YMt
  change U.natDegree=max (256+4*B.den.natDegree) (512*(J+linear emb high7*e).natDegree) at dx
  have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  have eq:linear emb high7*(S.e-e)=J+linear emb high7*e-a:=by
   rw[←ej,f.ej]
   linear_combination -(linear emb high7*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb high7≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb high7*e) a)
  rw[←eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y at big
  omega
 have a9:H=128:=by unfold H;norm_num
 have conv (k:ℤ) (ok:k=512\/k=4096) (low:4*z+k<=y)
    (cap:∀i,512*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k)):k<=d:=by
  apply reb k ok low
  intro i
  change 512*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[YRv,natDegree_map_eq_of_injective (algebraMap K L).injective,←ej,←de]
  exact cap i
 apply uxY.pass emb f z y _ d (by unfold z;omega) (by unfold y;omega) (by omega) _
   (fun t ht=>bound t (f.witness ht)) conv
 intro dv
 have py:512∣y:=by unfold y;omega
 have pz:128∣z:=by unfold z;omega
 apply reb 512 (.inl rfl) (by omega)
 intro i
 have h:=cap0 i
 rw[a9] at h ⊢
 omega
end ProximityPrize.SubmissionBinaryLower.ucG.umB
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem K9U (f:ℕ->ℤ) (y z t:ℤ) (nn:0<=t) (bound:4*z+t<=y)
 (cap:∀i,f i<=8*z+(y-4*z-t)):
 ∃d:ℤ,0<=d/\0<=y-4*z-d/\(∀i,f i<=8*z+(y-4*z-d))/\
 (∀k:ℤ,k=1024\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d)/\t<=d/\
 (∀k:ℤ,k=512\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d):=by
 obtain ⟨d,dn,rest,ok,top,ex⟩:=kRR f y z t nn bound cap
 by_cases h:d<512/\4*z+512<=y/\(∀i,f i<=8*z+(y-4*z-512))
 ·refine ⟨512,by decide,by omega,h.2.2,?_,by omega,?_⟩
  ·intro k a b c;exact (top k a b c).trans h.1.le
  ·rintro k (rfl|rfl) b c
   ·exact le_rfl
   ·exact (top _ (.inr rfl) b c).trans h.1.le
 refine ⟨d,dn,rest,ok,top,ex,?_⟩
 rintro k (rfl|rfl) b c
 ·by_contra! bd;exact h ⟨bd,b,c⟩
 ·exact top _ (.inr rfl) b c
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
  have zlo:16<=H:=by clear * - range;omega
  have vre:e+2*v<=r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i<=r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i<=K:=by clear * - hi hK hv hv1 hv3;omega
  have vw:v-i<=K+w:=by
   clear * - hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by
   clear * - hi hv hv3 src he
   by_cases vv:v=1
   ·have:=hv3 vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  have pos:10883*(K-r+w)<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   linarith
  have neg: -13850*(K-r+w)-7258<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   linarith
  have negE:(K-r+w)%2=0-> -13850*(K-r+w)<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   intro tm
   have hk:e+2*v-i<=K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+2*v<=K+w:=by
    clear * - tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)<= -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have a9:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  norm_num[u9Y] at hY
  obtain ⟨va,residual,rG,re⟩:=u0t a9 b0 bi so evenH hG hw hcase
  clear a9
  have lo:16<=H:=by clear * - range;omega
  have aD:H<=16:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    linarith
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have a9:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Near,um9] at hN
  obtain ⟨M,hM,hML,hMX,ai,ab,ao⟩:=hN
  obtain ⟨hre,hir,aC,aB⟩:=u2X a9 src hs3 hv3
  clear a9
  have lo:16<=H:=by clear * - range;omega
  have aD:H<=16:=by clear * - range;omega
  have hf:0<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre aC aB src hv3
   by_cases sm:r<=1
   ·by_cases rr:r=1
    ·have:=aB rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3<=r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=ao h
   clear ab ao ai
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
   ·have wr:3*w<=2*r+3*i-4*v-b:=by linarith
    have ve:i+v<=e:=by
     have vp:=hv3.2
     clear * - hi hv he vp src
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
     clear * - hl hp rh he hi
     omega
    linarith
   ·linarith
  ·have hY:=ab (by clear * - h hH;omega)
   clear ab ao
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=ai big
    linarith
   ·linarith
   ·have hh:=ai big
    linarith
   ·linarith
  ·have hY:=ab (by clear * - h hH;omega)
   clear ab ao
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=ai big
    linarith
   ·linarith
   ·have hh:=ai big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have a9:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Main,um9] at hmt ht
  have rlo:16<=H:=by clear * - range;omega
  have rhi:H<=16:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨aw,hy,hy',py,ap,ext,va,sy,yi,ie⟩:=u0u a9 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear a9
  have cutU:0<=487296*s+509388*a+16383*H-435480*e+178224*v+2422872*i-1454124*b:=by
   clear * - he hi hv b0 bi ie ha va aw sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first|omega|(rcases k4r ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0<= -571500*a+487296*y+59535*H-261288*e-1062576*v+2330856*i-1164852*b:=by
   clear * - he hi hv b0 bi ie ha va hy ap hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first|omega|(rcases k4r ha with av|av|av|av|av|av|av|av<;>omega)
   rcases k4r ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0<=2697*a+26801*y+1984*H-43548*e-46500*v+290529*i-161493*b:=by
   clear * - he hi hv b0 bi ie ha va hy ap hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first|omega|(rcases k4r ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have ak:0<=487296*s+509388*a-2373*H-435480*e+178224*v+2422872*i-1454124*b:=by
     clear * - he hi hv b0 bi ie ha va aw modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first|omega|(rcases k4r ha with av|av|av|av|av|av|av|av<;>omega)
     rcases k4r ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at ak
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have al:0<=487296*s+509388*a-59859*H-435480*e+178224*v+2422872*i-1454124*b:=by
     clear * - he hi hv b0 bi ie ha va aw modL rlo rhi
     clear_value s
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases k4G ha with av|av|av|av|av<;>omega
    unfold s at al
    linarith
   ·linarith
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+32)%3=0:=by clear * - yi h range;omega
     have aq:0<= -571500*a+487296*y-12735*H-261288*e-1062576*v+2330856*i-1164852*b:=by
      clear * - he hi hv b0 bi ie ha va hy ap hy' py modH rlo rhi
      clear_value y
      by_cases vv:v=1
      ·have:=va vv
       omega
      by_cases ii:i=1
      ·by_cases bb:b=1<;>first|omega|(rcases k4r ha with av|av|av|av|av|av|av|av<;>omega)
      rcases k4r ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
     unfold y at aq
     linarith
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·have modH:(y+64)%3=0:=by clear * - yi h range;omega
    have aj:0<= -571500*a+487296*y-10359*H-261288*e-1062576*v+2330856*i-1164852*b:=by
     clear * - he hi hv b0 bi ie ha va hy ap hy' py modH rlo rhi
     clear_value y
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first|omega|(rcases k4r ha with av|av|av|av|av|av|av|av<;>omega)
     rcases k4r ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold y at aj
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
  have zlo:16<=H:=by clear * - range;omega
  have vre:e+2*v<=r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i<=r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i<=K:=by clear * - hi hK hv hv1 hv3;omega
  have vw:v-i<=K+w:=by
   clear * - hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by
   clear * - hi hv hv3 src he
   by_cases vv:v=1
   ·have:=hv3 vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  have pos:12380*(K-r+w)<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   linarith
  have neg: -12380*(K-r+w)-8852<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   linarith
  have negE:(K-r+w)%2=0-> -12380*(K-r+w)<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   intro tm
   have hk:e+2*v-i<=K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+2*v<=K+w:=by
    clear * - tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)<= -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
  have a9:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[u1i,zero_mul,add_zero] at hY
  obtain ⟨va,residual,rG,re⟩:=u0t a9 b0 bi so evenH hG hw hcase
  clear a9
  have lo:16<=H:=by clear * - range;omega
  have aB:H<=16:=by clear * - range;omega
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have a9:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Near,u1i] at hN
  obtain ⟨M,hM,hML,hMX,ai,ab,ak⟩:=hN
  obtain ⟨hre,hir,aw,aq⟩:=u2X a9 src hs3 hv3
  clear a9
  have lo:16<=H:=by clear * - range;omega
  have aB:H<=16:=by clear * - range;omega
  have hf:0<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre aw aq src hv3
   by_cases sm:r<=1
   ·by_cases rr:r=1
    ·have:=aq rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3<=r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=ak h
   clear ab ak ai
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
   ·have wr:3*w<=2*r+3*i-4*v-b:=by linarith
    have ve:i+v<=e:=by
     have vp:=hv3.2
     clear * - hi hv he vp src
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
     clear * - hl hp rh he hi
     omega
    linarith
   ·linarith
  ·have hY:=ab (by clear * - h hH;omega)
   clear ab ak
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=ai big
    linarith
   ·linarith
   ·have hh:=ai big
    linarith
   ·linarith
  ·have hY:=ab (by clear * - h hH;omega)
   clear ab ak
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=ai big
    linarith
   ·linarith
   ·have hh:=ai big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
  have a9:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Main,u1i] at hmt ht
  have rlo:16<=H:=by clear * - range;omega
  have rhi:H<=16:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨ap,hy,hy',py,ao,ext,va,sy,yi,ie⟩:=u0u a9 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear a9
  have cutU:0<=480396*s+524808*a+39198*H-531120*e+150624*v+2445252*i-1461024*b:=by
   clear * - he hi hv b0 bi ie ha va ap sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first|omega|(rcases k4r ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0<= -549828*a+480396*y+67524*H-318672*e-1062576*v+2331864*i-1164852*b:=by
   clear * - he hi hv b0 bi ie ha va hy ao hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first|omega|(rcases k4r ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0<=19782*a+18166*y+157568*H-53112*e-28536*v+277224*i-157002*b:=by
   clear * - he hi hv b0 bi ie ha va hy ao hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first|omega|(rcases k4r ha with av|av|av|av|av|av|av|av<;>omega)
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
     clear * - hp hwr h range u
     omega
    have aj:0<=480396*s+524808*a-53994*H-531120*e+150624*v+2445252*i-1461024*b:=by
     clear * - he hi hv b0 bi ie ha va ap modL rlo rhi
     clear_value s
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases k4G ha with av|av|av|av|av<;>omega
    unfold s at aj
    linarith
   ·have modH:(y+32)%3=0:=by clear * - yi h range;omega
    have al:0<= -549828*a+480396*y-7464*H-318672*e-1062576*v+2331864*i-1164852*b:=by
     clear * - he hi hv b0 bi ie ha va hy ao hy' py modH rlo rhi
     clear_value y
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first|omega|(rcases k4r ha with av|av|av|av|av|av|av|av<;>omega)
     rcases k4r ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold y at al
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
theorem jEB (t:Window) (k:FifthJet.Trial)
  (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ)
  (db dt back:ℤ) (dbn:0<=db) (dtn:0<=dt)
  (hk:2*K=degK)
  (hc:4*c<=4*zDen+degY)
  (hl:Λ <= -H)
  (hx:4*xT<=8*zDen+degY)
  (hi:low<=nLow)
  (a9:2*S<=k.umu zDen (degY-4*zDen) (8*zDen+2*degK-4*degU-4*degR))
  (aj:k=.skip->171966464+244*zDen+134*degY+640*nThree<=118*degK+304*degU+152*degR+640*nLow)
  (range:t.bound H)
  (minY:4*zDen+2*H<=degY)
  (caps:ucG.Caps47 H zDen degY joint)
  (a0 S2:ℤ)
  (pair:a0=0\/(a0=(if H=64 then 2 else 3)/\S2<=S-H))
  (allD:k=.psi-> ∀ (a t':ℤ) (P:Weight) (Q:ℤ),0<=Q->a=a0 →
   ufo t' H->(t'= -512->zDen=0)->P.V=0 →
   ValidD50 t' a (um9 a) P Q->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B->0<=P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db)
    (524288+zDen) degY c Λ xT V zDen nThree low nOne joint ((14-a)*S+a*S2)+Q*back)
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0<=Q->ufo t' H->(t'= -512->zDen=0)->P.V=0 →
   ValidE50 t' (u8t k) P Q->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B->0<=P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back) (ak:ℚ)
  (ab:H=16->k≠.skip->(k=.aux->u7d degR zDen degK degU degY nLow nOne nThree)/\(k=.psi->u7e degR zDen degK degU degY nLow nOne nThree ak)):
  (DirectCaps70 degR zDen degK degU degY nLow nOne nThree ak\/H=16/\k=.psi)\/(32<=H/\k≠.skip):=by
 have hH:16<=H:=by
  clear * - range
  cases t<;>simp only[Window.bound] at range<;>omega
 have ai:4*zDen+32<=degY:=by linarith only[hH,minY]
 by_cases ks:k=.skip
 ·exact .inl (.inl (.skip (by exact_mod_cast ai) (by exact_mod_cast aj ks)))
 by_cases hh:H=16
 ·cases k
  ·rcases pair with hα | ⟨hα,hs2⟩
   ·have paid:=allD rfl 0 16 ⟨10883,13850,4992,9705,7258,635,1572,0,0,0,29516,64746,32357,0,41⟩ 0 (by decide) hα.symm (by simpa [ufo] using hh) (fun h=> by omega) rfl uD0k.fee50 (by decide)
    simp only[Weight.score] at paid
    simp only[FifthJet.Trial.umu] at a9
    obtain cut|cut:=le_total (8*zDen+2*degK-4*degU-4*degR) 0
    ·rw[max_eq_left cut] at a9
     have am:30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne<=21766*degK+55400*degU+19968*degR+258984*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,a9,hh]
     exact .inl (.inr ⟨hh,rfl⟩)
    ·rw[max_eq_right cut] at a9
     have am:30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne<=26358*degK+46216*degU+10784*degR+258984*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,a9,hh]
     exact .inl (.inr ⟨hh,rfl⟩)
   ·rcases caps.level16_64 hh with further|further
    ·have paid:=allD rfl 3 16 ⟨35617,43779,23175,21120,79396,1570,2109,0,0,0,95461,100000,0,0,151⟩ 0 (by decide) (by clear * - hh hα;split at hα<;>omega) (by simpa [ufo] using hh) (fun h=> by omega) rfl uD0o.fee50 (by decide)
     simp only[Weight.score] at paid
     simp only[FifthJet.Trial.umu] at a9
     obtain cut|cut:=le_total (8*zDen+2*degK-4*degU-4*degR) 0
     ·rw[max_eq_left cut] at a9
      have am:46446755904+68538*zDen+147437*degY+190922*nThree<=35617*degK+87558*degU+46350*degR+200000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,a9,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
     ·rw[max_eq_right cut] at a9
      have am:46446755904+34714*zDen+147437*degY+190922*nThree<=44073*degK+70646*degU+29438*degR+200000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,a9,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
    ·have paid:=allD rfl 3 16 ⟨15272,17768,10804,8839,10427,2768,803,0,0,0,39720,40000,0,3463,67⟩ 0 (by decide) (by clear * - hh hα;split at hα<;>omega) (by simpa [ufo] using hh) (fun h=> by omega) rfl uD0i.fee50 (by decide)
     simp only[Weight.score] at paid
     simp only[FifthJet.Trial.umu] at a9
     obtain cut|cut:=le_total (8*zDen+2*degK-4*degU-4*degR) 0
     ·rw[max_eq_left cut] at a9
      have am:1970069770240+2519616*zDen+1186859*degY+7626240*nThree<=1466112*degK+3411456*degU+2074368*degR+7680000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,a9,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
     ·rw[max_eq_right cut] at a9
      have am:1970069770240+1078848*zDen+1186859*degY+7626240*nThree<=1826304*degK+2691072*degU+1353984*degR+7680000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,a9,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
  ·have paid:=all 16 ⟨12380,12380,2893,11800,8852,6489,1012,0,0,3120,29516,64774,32357,0,520⟩ 0 (by decide) (by simpa [ufo] using hh) (fun h=> by omega) rfl uD0j.fee50 (by decide)
   simp only[Weight.score] at paid
   simp only[FifthJet.Trial.umu] at a9
   have am:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne<=24760*degK+49520*degU+11572*degR+259096*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,a9,hh]
   exact .inl (.inl (.aux16m0 (by exact_mod_cast ai) (by exact_mod_cast am) ((ab hh ks).1 rfl)))
  ·exact (ks rfl).elim
 have h32:32<=H:=by
  clear * - range hh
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
private theorem a7 (h:FifthJet.Trial.uny .psi m b ν y)
  (pole:m=0->0< z->min 0 b<=y):Info K0Z m b ν y z:=by
 have x:=k4z h.1 pole
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,
  fun a b=> (h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=> (h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=> ⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=> (h.2.2.1 rfl a b).2⟩
private theorem a8 (h:FifthJet.Trial.uny .aux m b ν y):
  Info u1i m b ν y z:=by
 have x:=k4B (z:=z) h.1
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
theorem uj5.read {k:FifthJet.Trial} {H G:ℤ} (ks:k≠.skip)
  (w:FifthJet.Trial.uny k (G/H) b ν y)
  (pole:k=.psi->G/H=0->0<z->min 0 b<=y) :
  (uj5 k).book H G z b ν y:=by
 cases k with
 | psi=>exact a7 w (pole rfl)
 | aux=>exact a8 w
 | skip=>exact (ks rfl).elim
theorem uj5.fee {k:FifthJet.Trial} {S z y Δ:ℤ} (ks:k≠.skip)
  (h:2*S<=k.umu z (y-4*z) Δ):
  klB (uj5 k) z y Δ S:=by
 cases k with
 | psi=>simp only[klB,uj5,FifthJet.Trial.umu] at h ⊢;exact_mod_cast h
 | aux=>simp only[klB,uj5,FifthJet.Trial.umu] at h ⊢;exact_mod_cast h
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
private theorem uAWY (h:FifthJet.Trial.uny .psi m b ν y)
  (pole:m=0->0< z->min 0 b<=y):Info K0Z m b ν y z:=by
 have x:=k4z h.1 pole
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,
  fun a b=> (h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=> (h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=> ⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=> (h.2.2.1 rfl a b).2⟩
private theorem uAR4 (h:FifthJet.Trial.uny .aux m b ν y):
  Info u1i m b ν y z:=by
 have x:=k4B (z:=z) h.1
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
end ubf
theorem uwW.uBTt {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (aG:uwW db dt kind n) (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (branch:FifthJet.Branch) (V:ℤ)
  (k:FifthJet.Trial) (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0<=Q) (val:ValidE50 t (u8t k) P Q)
  (plus:0<=P.A/\0<=P.B/\P.C+4*Q<=P.B) (bcz:kind=.zero->bc=0)
  (range:ufo t ((2^j:ℕ):ℤ)) (ab:0<=bc) (bci:bc<=kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (ap:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H<=Λ->(b % 2=0->0<=Λ) →
  -2<=h->(G=0->4∣b->0<=h)->(4∣b-> -1<=h) →
  (G=H->0<b->b % 4=1->0<=h) →
  (G=0->b = -1-> -1<=h) →
  FifthJet.Local branch (G/H) b 0 (Λ/H) V →
  (0<n.secondDenominator->0<=V) →
  FifthJet.Trial.uny k (G/H) b 0 S →
  (k=.psi->G/H=0->0< n.secondDenominator->min 0 b<=S) →
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial →
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)/\
    FifthJet.Local branch (G/H) b ν (Λ/H) V/\FifthJet.Trial.uny k (G/H) b ν S) →
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ →
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ →
  0<=P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r₀ w₀ δ v G K₀ e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp old pole fresh strong hnear ρ qn qh bo
 rcases aG with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 ·simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  exact ubf.uBTs pr j hj b Λ h c t bc branch V k S P pzero Q qp val range ab bci so ap hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp old pole fresh strong hnear ρ qn ⟨qh,fun _ rise => by
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 ·let spec:=u8t k
  let τ:=S
  have step (ν:ℤ) (_:FifthJet.Local branch (G/H) b ν (Λ/H) V)
    (w0:FifthJet.Trial.uny k (G/H) b ν S):Info spec (G/H) b ν τ n.secondDenominator:=by
   unfold spec τ
   cases k with
   | psi=> exact uAWY w0 (strong rfl)
   | aux=> exact uAR4 w0
   | skip=> exact k4t w0.1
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
  have aC:=pr.second_denominator_nonneg
  obtain ⟨hH,h16,_,_⟩:=YRf j hj
  change 16<=H at hH
  change 16∣H at h16
  have c0:c=0:=by simpa using hc
  have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
  have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=k4u (0-0+0) hH aC hzdiv
   (by linarith only[hb,dK,dr,dw]) hL0 h0 (hp g0) lp
  have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
   (by decide) aC ap (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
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
 obtain ⟨τρ,qn',qh',le⟩:=Kbi K r₀ w₀ δ d Q P.B P.C ρ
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
  | psi=> exact uAWY w0 (strong rfl)
  | aux=> exact uAR4 w0
  | skip=> exact k4t w0.1
 have lp:=step 0 old fresh
 obtain ⟨hH,h16,_,_⟩:=YRf j hj
 obtain ⟨aJ,ai,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have ⟨hr0,hK,hs⟩:=sh.basic pr.second_numerator_nonneg
 have he:e=0\/e=1:=pr.second_source_simple
 have hi:δ=0\/δ=1:=sh.low
 have hi':0<=δ:=by omega
 have hz:0<=n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:Point6435 K r w e v δ a H G c Λ (H*h):=
  ⟨hH,aJ,hL,hX,by clear * - he;omega,hi',by clear * - v0 hi;omega,hr0,sh.lead,hK,hs,
   fun h=> (v1 h).elim,fun _=> by have par:=sh.parity;clear * - par he hr0;omega,sh.parity⟩
 have so':4*v-3*δ+bc<=2*K-w:=raw.so pr bc bci bcz
 rcases ai with h0|hg
 ·obtain ⟨hw,gap,hn⟩:=sh.atZero h0
  rw[h0] at q lp ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=k4u (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hp h0) lp
  have ao:H%16=0:=Int.emod_eq_zero_of_dvd h16
  exact val.zero q range ab bci so' (sh.zero h0) hz ap ao hw gap hn (fun h=> (v1 h).elim) zz τρ qn' qh'
 have gp:0<G:=by clear * - hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have aj:H<=G:=by clear * - hH hg;omega
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact aj)
 have hm:=upk hH hGdiv hc aj
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have al:v=1->e=1:=fun h=> (v1 h).elim
 have far:w<=r->(2*G-δ<=r\/2*G+a<=w+r) →
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range ab bci so' he' al hz h16 aj hw ca py
   (k4w hH (by linarith only[hb,zz]) lp)
 by_cases hcG:n.secondNumerator<=n.crossPolynomial
 ·obtain ⟨aM,hw⟩:=sh.atFar gp hcG
  exact add_nonneg (far hw (Or.inl aM)) (mul_nonneg qp qn')
 have aL:=(ukb pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear
  obtain ⟨ak,ν,hν,a9,hΛ,hx,aK,one,two⟩:=hnear gp hLf aL
  have aB:K=r-w:=by rw[ak,zz] at hb;linarith only[hb]
  have aN:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.atNear gp (lt_of_not_ge hcG) aB
  have aw:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at a9
    exact Or.inl a9
   rw[h.1] at a9
   right
   linarith only[sh.first,pr.first_denominator_nonneg,sh.pay,a9]
  have aD:0<=Λ:=hL0 (by rw[ak];decide)
  have aF: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[ak];exact dvd_zero 4)]
  have aI:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH;omega,by clear * - hs' hH;omega⟩)
  have nw:=k4p hH hGdiv hg (step ν one two) ak hν aw hΛ hx aK
  exact add_nonneg (val.near q range ab bci so' he' hz aI aB aN ⟨h16,fun h=> (v1 h).elim⟩ aD aF nw) (mul_nonneg qp qn')
 by_cases hw:w<=r
 ·exact add_nonneg (far hw (Or.inr (by clear * - hLf;omega))) (mul_nonneg qp qn')
 obtain ⟨aO,h2r₀,h5⟩:=sh.atMain (hH.trans aj) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have aH:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have aq:0<=K-r+w:=by clear * - hw' hK hi;omega
  have tm:=uve hH ht hL0 hh4
  have m2:2*H<=G->spec.rest*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   have bt:0<=b:=by by_contra! h';nlinarith only[ht,aq,h',hH]
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear * - hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  exact val.main q range ab bci so' he' al hz hm' hw' aO aH h5 m2 (fun _=> tm.1)
   (fun _=> tm.2.imp (fun le=> ⟨le,upj hH ht le⟩) id)
   (fun hq=> k4q hH ht aq hL0 hh4 (hh1 hq) lp hq) τρ qn' qh'.1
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
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "SL48" => Finset.subset_union_left
local notation "SR48" => Finset.subset_union_right
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] uhB ujD Ndom
theorem K9V
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root ^ (2 ^ (j-4)))
  (dF:xmE root≠0)
  (cs:YRr (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:ubf.Window) (range:t.bound ((2^j:ℕ):ℤ))
  (tnsp:t≠.sp)
  (hrange:t=.h512->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ))
  (dD:FifthJet.Trial.uADh (J.map jK) (e.map jK) root) :
  let degR:ℚ:=xdc R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=xdc (udG p q r)
  let degY:ℚ:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(xdc A.P:ℚ)+(xdc B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  (DirectCaps70 degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ))\/
   ubf.uiR .p 16 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B))\/
  ubf.K4u (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=YRr JL eL P Q
 let log:=xmE root/root
 have cy:Function.Injective jK:=(algebraMap K L).injective
 have aX:JL≠0:=(Polynomial.map_ne_zero_iff cy).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz => dF (by
  rw[hz,← map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have dB:root+1≠0:=fun hz => dF (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨cF,cB,aI,a9,dj,_,rootPlus⟩:=utr root rn
 obtain ⟨e9,b9⟩:=dj dF
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 have ab:0<H:=by unfold H;positivity
 have dY:eL≠0:=(Polynomial.map_ne_zero_iff cy).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[← Polynomial.map_mul,derivative_map]
  exact (Polynomial.map_ne_zero_iff cy).mpr df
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
  have nz:(data.pointNumbers x m).secondNumerator≠0:=by rw[hg];exact ab.ne'
  have h0:(data.pointNumbers x m).secondDenominator=0:=by
   exact pr.coprime_second.resolve_left nz
  rw[h0] at he
  exact (mul_eq_zero.mp he.symm).resolve_left ab.ne'
 have denL:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[dPow,natDegree_pow,natDegree_map_eq_of_injective cy,Nat.cast_mul]
 have cU:2*2^j+4*B.den.natDegree<=(k3t (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.uAA8 B bn width j J e gPow dPow
  obtain ⟨low,high,ld,_,split⟩:=kz2 j hj
  have deg:=A.u0d B j J e gPow dPow low high ld split
  rw[deg]
  exact le_max_left _ _
 have minY:4*B.den.natDegree<=(k3t (C A.eta) B.num B.den).natDegree:=
  (Nat.le_add_left _ _).trans cU
 let aW:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have ef:0<=aW:=by clear * - minY aW;unfold aW;omega
 have capsL (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ)<=
   8*(B.den.natDegree:ℤ)+aW:=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[YRv,natDegree_map_eq_of_injective cy]
  have h:=Int.ofNat_le.mpr (K0m A B j J e gPow dPow i minY)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H aW
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have dM:eL.natDegree<=JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective cy,natDegree_map_eq_of_injective cy]
  have dg:=(A.uln B bn width).2
  rw[gPow,dPow,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2 ^ j)
  clear * - dg
  omega
 let YE:=if H=256/\aW=512/\(B.den.natDegree:ℤ)=0 then 0 else aW
 have ye:0<=YE/\YE<=aW:=by
  clear * - YE ef
  unfold YE
  split<;>omega
 have capE (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ)<=
   8*(B.den.natDegree:ℤ)+YE:=by
  have d:=capsL i
  unfold YE
  split
  ·next eq =>
   rw[eq.1,eq.2.1,eq.2.2] at d
   rw[eq.1,eq.2.2]
   clear * - d
   omega
  exact d
 obtain ⟨mode,jet,jetNZ,dC,jetLocal,sel,W,Wn,cP,atW,seven,bH,cm,R2,R2nz,e6,el⟩:=
  FifthJet.Trial.uCZw JL eL aX dY dfL copL root rn dB dF H (B.den.natDegree:ℤ)
   YE ab denL ye.1 capE dM dD
 let Wd:=if xmE W=0 then W else xmE W
 let a0:ℤ:=if xmE W=0 then 0 else if H=64 then 2 else 3
 have rate:ubf.kOQ a0:=by
  unfold a0 ubf.kOQ
  split_ifs<;>decide
 have pair:a0=0\/(a0=(if H=64 then 2 else 3)/\H*xdc Wd<=H*xdc W-H):=by
  unfold a0 Wd
  by_cases hz:xmE W=0
  ·exact .inl (if_pos hz)
  rw[if_neg hz,if_neg hz]
  exact .inr ⟨rfl,by nlinarith only[ab,ujh W hz]⟩
 have jetCap:H*xdc jet<=FifthJet.kp6 mode (B.den.natDegree:ℤ)
   ((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine dC.trans ?_
  clear * - mode aW ye
  unfold aW at ye
  cases mode<;>simp only[FifthJet.kp6]<;>omega
 have cap2:4*H*xdc R2<=3*(8*(B.den.natDegree:ℤ)+
   ((k3t (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine e6.trans ?_
  clear * - aW ye
  unfold aW at ye
  omega
 let dp:=ext (planeMap pole)
 let dc:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let lead:=planeMap (D.gj 2)
 let sites:Finset L:=((((((YKJ dp ∪ (YKJ (ext lead) ∪ ((D.gj 2).map jK).roots.toFinset)) ∪ YKJ dc) ∪ YKJ ds) ∪ (YKJ Wd ∪ YKJ bH)) ∪ ((YKJ W ∪ YKJ zV) ∪ (YKJ gV ∪ YKJ rV))) ∪ (((YKJ kV ∪ YKJ dV) ∪ (YKJ yV ∪ YKJ log)) ∪ ((YKJ Rexpr ∪ YKJ root) ∪ (uil D ∪ (YKJ jet ∪ ui8 D)))))
 have aL:YKJ ds ⊆ sites:=((((SR48).trans SL48).trans SL48).trans SL48)
 have cZ:xdc ds=(T₀.natDegree:ℤ):=by
  unfold ds
  rw[uec _ _ (nzK _ tn),spatialDegree_algebraMap]
 have aC:YKJ dp ⊆ sites:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have cN:xdc dp=(pole.natDegree:ℤ):=by
  unfold dp
  rw[uec _ _ (nzK _ pn),spatialDegree_algebraMap]
 have aD:YKJ dc ⊆ sites:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have cO:xdc dc=(cut.natDegree:ℤ):=by
  unfold dc
  rw[uec _ _ (nzK _ cn),spatialDegree_algebraMap]
 have dJ:YKJ Wd ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have a_:YKJ bH ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have aY:YKJ W ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have aF:YKJ zV ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have ao:YKJ gV ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have aw:YKJ rV ⊆ sites:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have ap:YKJ kV ⊆ sites:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have aB:YKJ dV ⊆ sites:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have aq:YKJ yV ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have aj:YKJ log ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have dN:YKJ Rexpr ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have bj:YKJ root ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have dk:uil D ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have ci:YKJ jet ⊆ sites:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have cW:ui8 D ⊆ sites:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:YKJ (ext lead) ⊆ sites:=by intro x hx;simp[sites,hx]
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
 have aG:∀ x∈sites,
   (sel=.aux->H=16-> ∀d':ubf.Line53,ubf.SoloRules70 16 d' →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x bH)
     (if 0<ord x gV then ord x yV else 0))/\
   (((sel≠.skip-> ∀(p':ℤ) (d':ubf.Line53),ubf.ubJ p' H->ubf.ub6 (ubf.uj5 sel) p' d' →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x W)
     (if 0<ord x gV then ord x yV else 0))/\
   (sel≠.skip-> ∀(p':ℤ) (d':ubf.Line53) (dL:ℤ),ubf.ubJ p' H->0<=d'.n->0<=d'.p->0<=d'.l->ubf.RulesSp73 (ubf.uj5 sel) p' d' dL →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x W)
     (if 0<ord x gV then ord x yV else 0)+dL*ucl.upo A B x))/\
   (sel≠.skip-> ∀(p':ℤ) (d':ubf.Line53),ubf.ubJ p' H->ubf.u9U (ubf.uj5 sel) p' d' →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) ((uhB D cut pole x:ℤ)+25*max (2*ord x ds-2) 0)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x W)
     (if 0<ord x gV then ord x yV else 0)))/\
   (∀ (t':ℤ) (P':ubf.Weight) (Q':ℤ),0<=Q'->ubf.ufo t' H->(t'= -512->(B.den.natDegree:ℤ)=0) →
    P'.V=0->ubf.ValidE50 t' (ubf.u8t sel) P' Q'->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B →
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (udQ D x)
    (ucY D x) (uem D x) (if 0< ord x gV then ord x yV else 0) (H*ord x W)+Q'*(uhB D cut pole x:ℤ))/\
   (sel=.psi-> ∀ (t':ℤ) (P':ubf.Weight) (Q':ℤ),0<=Q'->ubf.ufo t' H->(t'= -512->(B.den.natDegree:ℤ)=0) →
    P'.V=0->ubf.ValidD50 t' a0 (ubf.um9 a0) P' Q'->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B →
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
  obtain ⟨_,hδ_eq,cQ⟩:=atSite.site_values
  rw[hδ_eq,cQ]
  have cq:=uk9 j J Jn x
  have cT:=uk9 j e en x
  dsimp only at cq cT
  rw[← gPow] at cq
  rw[← dPow] at cT
  have aK:H∣(data.pointNumbers x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr cq.2.1
  have aU:H∣(data.pointNumbers x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr cT.2.1
  have aT:uf0 j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have aK':((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=aK
   dsimp only[H]
   rw[cq.2.2.1,mul_sub,Int.mul_ediv_cancel' aK']
  have aS:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have aZ:=YRI x cF cB aI e9
  have hΛ_lo : -H<=H*ord x log:=by
   rw[b9 x,a9 x]
   have h1:=aZ.1;nlinarith only[h1,ab]
  have hΛ_ev:ord x root % 2=0->0<=H*ord x log:=by
   intro hev
   rw[b9 x,a9 x]
   have h2:=aZ.2 (by rwa [← a9 x]);nlinarith only[h2,ab]
  have aR : -2<=ord x Rexpr - |ord x root|:=by
   rw[a9 x];exact YRD x aX cF cB aI cs
  have ai:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have aH:(data.pointNumbers x m).secondNumerator=0->4∣ord x root →
    0<=ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have e8:JL.rootMultiplicity x=0:=by
    rw[hG0] at ai
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[ai,ab]
    clear * - this
    omega
   rw[a9 x] at h4b ⊢
   exact (u0Q x aX cF cB aI cs h4b).2 e8
  have aN:(data.pointNumbers x m).secondNumerator=0->ord x root = -1 →
    -1<=ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have e8:JL.rootMultiplicity x=0:=by
    rw[hG0] at ai
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[ai,ab]
    clear * - this
    omega
   rw[a9 x] at hb ⊢
   exact K0j x aX cF cB aI cs e8 hb
  have bD:4∣ord x root-> -1<=ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[a9 x] at h4b ⊢
   exact (u0Q x aX cF cB aI cs h4b).1
  have aM:(data.pointNumbers x m).secondNumerator=H->0<ord x root →
    ord x root % 4=1->0<=ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have eh:JL.rootMultiplicity x=1:=by
    rw[hGH] at ai
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[ai,ab]
    clear * - this
    omega
   rw[a9 x] at hbpos hbmod1 ⊢
   exact YRE x aX cF cB aI cs eh hbpos hbmod1
  have jloc:FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x jet):=by
   rw[ai,Int.mul_ediv_cancel_left _ ab.ne',Int.mul_ediv_cancel_left _ ab.ne']
   exact (jetLocal x).1
  have poleJ:0<(data.pointNumbers x m).secondDenominator->0<=ord x jet:=by
   intro hx
   apply (jetLocal x).2
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht;omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have wloc:FifthJet.Trial.uny sel ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[ai,Int.mul_ediv_cancel_left _ ab.ne']
   exact (atW x).1
  have strongPole:sel=.psi->(data.pointNumbers x m).secondNumerator/H=0 →
    0<(data.pointNumbers x m).secondDenominator->min 0 (ord x root)<=ord x W:=by
   rw[ai,Int.mul_ediv_cancel_left _ ab.ne']
   intro hsel e5 hpole
   refine (atW x).2 hsel e5 ?_
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht;omega
   rw[ht',mul_zero] at he
   exact hpole.ne' he
  have bm:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν ->3<=ord x Rexpr - |ord x root|)/\
     ord x (root+1)=ν /\FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet)/\
     FifthJet.Trial.uny sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro hGpos hLF hLS
   have e5:(data.pointNumbers x m).secondDenominator=0:=by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain ⟨be,hνpos,hHν⟩:=
    YRL data j level e en dPow C₄ root cPow ratioPow rn dB x m e5 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨be,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν,?_,?_,?_,?_⟩
   ·rw[b9 x,be,abs_zero,sub_zero]
    have eo:=YRJ x e9
    nlinarith only[eo,ab]
   ·rw[be,abs_zero,sub_zero]
    have be':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← a9 x];exact be
    exact (u2H x aX cF cB aI cs be').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[be,abs_zero,sub_zero]
    have be':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← a9 x];exact be
    exact (u2H x aX cF cB aI cs be').2 (by exact_mod_cast hν4)
   ·rw[rootPlus dB x be] at jloc wloc
    exact ⟨rootPlus dB x be,jloc,wloc⟩
  have ba:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν ->3<=ord x Rexpr - |ord x root|)/\
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet)/\
     FifthJet.Trial.uny sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro ax bx cx
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,rest⟩:=bm ax bx cx
   exact ⟨w,z,wt,jt,yt,xt,uv,rest⟩
  have one:=kz8 (D:=D) x
  have bu:0<=uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw[hδ_eq] at one
  rw[hδ_eq,cQ] at hs
  have zd:t=.sp->(data.pointNumbers x m).secondDenominator=0:=
   fun h => (tnsp h).elim
  constructor
  ·intro aV cH d' valid
   have solo (u:ℤ) (eq:ord x (root+1)=u):
     ubf.Info ubf.solo70 ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      u (ord x bH) (data.pointNumbers x m).secondDenominator:=by
    obtain ⟨h1,h2,h3⟩:=(cm aV).2 x
    rw[ai,Int.mul_ediv_cancel_left _ ab.ne',←eq]
    exact ubf.Ka1 h1 h2 h3
   have basic:ubf.Info ubf.solo70 ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      0 (ord x bH) (data.pointNumbers x m).secondDenominator:=by
    obtain ⟨h1,h2,h3⟩:=(cm aV).2 x
    rw[ai,Int.mul_ediv_cancel_left _ ab.ne']
    exact ubf.Ka1 h1.forget (by intros;omega) (by intros;omega)
   have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
   have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
   obtain ⟨hH,h16,_,_⟩:=YRf j level
   have value:=(moved x m kind atSite pr).uDMO (S:=ord x bH) pr
    bu one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
    hH h16 aK aU aT aS hΛ_lo hΛ_ev aR aH bD aM
    basic aN
    (by
     intro h1 h2 h3
     obtain ⟨w,z,wt,jt,yt,xt,uv,eq,_⟩:=bm h1 h2 h3
     exact ⟨w,z,wt,jt,yt,xt,uv,solo z eq⟩)
    (by unfold ubf.ubJ;rw[if_neg (by decide)];exact cH) valid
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
     obtain ⟨hH,h16,_,_⟩:=YRf j level
     have value:=(moved x m kind atSite pr).utj (m:=(ubf.uj5 sel)) (S:=ord x W) pr
      bu one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
      hH h16 aK aU aT aS hΛ_lo hΛ_ev aR aH bD aM
      (by rw[ubf.uj5.bare];exact ubf.uj5.read ks wloc.forget strongPole) (fun _ => aN) (fun h=>False.elim (h.elim (ubf.uj5.nf sel) (ubf.uj5.ng sel)))
      (by
       intro h1 h2 h3
       obtain ⟨w,z,wt,jt,yt,xt,uv,_,fresh⟩:=ba h1 h2 h3
       exact ⟨w,z,wt,jt,yt,xt,uv,ubf.uj5.read ks fresh strongPole⟩)
      lev valid
     unfold ubf.Line53.atSite at value
     exact value
    ·intro ks p' d' dL lev hn73 hp73 hl73 valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
     have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
     obtain ⟨hH,h16,_,_⟩:=YRf j level
     have value:=(moved x m kind atSite pr).uA33 (m:=(ubf.uj5 sel)) (S:=ord x W) pr
      bu one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
      hH h16 aK aU aT aS hΛ_lo hΛ_ev aR aH bD aM
      (by rw[ubf.uj5.bare];exact ubf.uj5.read ks wloc.forget strongPole) (fun _ => aN) (fun h=>False.elim (h.elim (ubf.uj5.nf sel) (ubf.uj5.ng sel)))
      (by
       intro h1 h2 h3
       obtain ⟨w,z,wt,jt,yt,xt,uv,_,fresh⟩:=ba h1 h2 h3
       exact ⟨w,z,wt,jt,yt,xt,uv,ubf.uj5.read ks fresh strongPole⟩)
      (by rw[ucj];omega) (by rw[ucj];omega)
      (by rw[ucj];omega) lev valid
     unfold ubf.Line53.atSite at value
     unfold ucl.upo
     rw[hδ_eq,cQ]
     exact value
   ·intro ks p' d' lev eligible
    have valid:=eligible.2.2.2
    have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
    have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
    obtain ⟨hH,h16,_,_⟩:=YRf j level
    have value:=(moved x m kind atSite pr).uA30 (m:=(ubf.uj5 sel)) (S:=ord x W) pr
     bu one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
     hH h16 aK aU aT aS hΛ_lo hΛ_ev aR aH bD aM
     (by rw[ubf.uj5.bare];exact ubf.uj5.read ks wloc.forget strongPole) (fun _ => aN) (fun h=>False.elim (h.elim (ubf.uj5.nf sel) (ubf.uj5.ng sel)))
     (by
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,fresh⟩:=ba h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,ubf.uj5.read ks fresh strongPole⟩)
     lev valid
    unfold ubf.Line53.atSite at value
    exact value
  constructor
  ·intro t' P' Q' qp rg sp vz val plus
   have zv:t'= -512->(data.pointNumbers x m).secondDenominator=0:=by
    intro h
    exact kz5 x B.den (by exact_mod_cast sp h)
   exact (moved x m kind atSite pr).old.uBTt pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (uf0 j J x) t' (uem D x)
    mode (ord x jet) sel (ord x W) P' vz Q' qp val plus (fun eq => up1 (eq ▸ atSite)) rg bu one hs zv aK aU aT aS hΛ_lo hΛ_ev
    aR aH bD aM aN jloc.forget poleJ wloc.forget strongPole ba (uhB D cut pole x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 cut pole x atSite pr)
    (data.uAV5 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
  constructor
  ·intro psi t' P' Q' qp rg sp vz val plus
   have zv:t'= -512->(data.pointNumbers x m).secondDenominator=0:=by
    intro h
    exact kz5 x B.den (by exact_mod_cast sp h)
   have blend (ν:ℤ) (wn:FifthJet.Trial.uny sel ((data.pointNumbers x m).secondNumerator/H)
     (ord x root) ν (ord x W)) :
     ubf.uzt a0 ((data.pointNumbers x m).secondNumerator/H)
      (data.pointNumbers x m).secondDenominator (ord x root) ν
      ((14-a0)*ord x W+a0*ord x Wd):=by
    rw[psi] at wn
    refine ⟨ord x W,ord x Wd,rfl,wn,strongPole psi,?_,?_,?_⟩
    ·unfold Wd
     split
     ·clear * - W x;omega
     next nz => exact ugV x Wn nz
    ·intro z
     have dz:xmE W=0:=by
      by_contra nu
      unfold a0 at z
      rw[if_neg nu] at z
      split at z<;>clear * - z<;>omega
     by_contra no
     exact (uq2 x Wn (by clear * - no;omega)).1 dz
    ·intro nz hj hb
     have dd:xmE W≠0:=by
      intro eq
      exact nz (by unfold a0;rw[if_pos eq])
     unfold Wd
     rw[if_neg dd]
     rw[ai,Int.mul_ediv_cancel_left _ ab.ne'] at hj
     exact seven psi x hj hb dd
   refine (moved x m kind atSite pr).old.uBTr pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (uf0 j J x) t' (uem D x)
    (ord x jet) a0 rate ((14-a0)*ord x W+a0*ord x Wd) P' vz Q' qp val plus (fun eq => up1 (eq ▸ atSite)) rg bu one hs zv
    (ucl.uy8 data x m pr) aK aU aT aS hΛ_lo hΛ_ev
    aR aH bD aM aN (blend 0 wloc.forget) ?_ (uhB D cut pole x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 cut pole x atSite pr)
    (data.uAV5 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,jj⟩:=ba a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,blend z jj⟩
  intro ks
  refine Kfq pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (uf0 j J x) (uem D x)
   bu hs aK aU aT aS hΛ_lo hΛ_ev aR aH bD ?_ ?_ ?_
  ·rw[ks] at wloc
   exact wloc.1.2
  ·intro eq beq
   have hj:(JL.rootMultiplicity x:ℤ)=1:=by
    rw[ai] at eq
    exact mul_left_cancel₀ ab.ne' (eq.trans (mul_one H).symm)
   exact FifthJet.Trial.earn60 aX dY rn dB (el ks) cs x hj (copL x hj) beq
  ·intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,_⟩:=ba a b c
   exact ⟨w,z,wt,jt,yt,xt,uv⟩
 have ak:=urE D sites cW
 have al:=uo9 D cap sites dk
 have aP:=umP D sites
 have bf:=u09 A B j J e Jn en df gPow dPow sites
 have dQ:=YRy A B j J e Jn gPow dPow root rn cs sites dN bj
 have di:xdc log<= -1:=utG rn dF
 have aQ:H*xdc log<= -H:=by nlinarith only[di,ab]
 obtain ⟨bZ,dI,cg,bN,c9⟩:=utx data bn qn q2 width
 have aJ :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites,|ord x root|))<=
    8*(B.den.natDegree:ℤ)+((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using dQ
 have cv:xdc zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have bl :
   H*xdc root=4*((B.den.natDegree:ℤ)+xdc kV -
    (2*xdc dV+xdc yV)+(xdc gV-xdc rV)):=by
  have hx:∀ x∈sites,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain ⟨kind,site⟩:=ujT D cap x
   obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
   exact u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq:=Finset.sum_congr (rfl:sites=sites) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
   ucW root sites bj,ucW zV sites aF,cv,
   ucW kV sites ap,ucW dV sites aB,
   ucW gV sites ao,ucW yV sites aq,
   ucW rV sites aw] using eq
 have numL:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective cy]
  exact_mod_cast dg
 let U:ℤ:=xdc A.P+xdc B.next+((k3t (C A.eta) B.num B.den).natDegree:ℤ)
 have dH:H*(xdc root-4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ))) =
   8*(B.den.natDegree:ℤ)+2*xdc (udG p q r)-4*U-4*xdc R:=by
  unfold U
  unfold kV dV yV gV rV at bl
  linarith only[bl,numL,denL,dI,c9,bN,cg,bZ]
 rw[dH] at cP
 rw[mul_assoc] at cP
 let delta:=8*(B.den.natDegree:ℤ)+2*xdc (udG p q r)-4*U-4*xdc R
 have capW:2*(H*xdc W)<=sel.umu (B.den.natDegree:ℤ) aW delta:=by
  refine cP.trans ?_
  unfold delta
  cases sel<;>simp only[FifthJet.Trial.umu]<;>omega
 have hcDiv:H ∣ ∑ x∈sites,uf0 j J x:=by
  apply Finset.dvd_sum
  intro x _
  exact dvd_mul_right _ _
 have cj:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have dW:=ucG.K6f A B j J e Jn en gPow dPow cj sites
 have e7:4*(B.den.natDegree:ℤ)+2*H<=((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast cU
 obtain ⟨mn,dz,dy,dc'⟩:=klN A B bn width j J e gPow dPow sites
 have caps:=ucG.usJ A B j J e Jn en gPow dPow cj sites
 have cw:=ucG.Ka4
   (fun f h y=>ucG.uADG.Ka9 (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow cj sites
 have b7:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole sites
 have bsum:(∑x∈sites,(uhB D cut pole x:ℤ))+25*(∑x∈sites,max (2*ord x ds-2) 0)<=
    (ujD D cut pole:ℤ)+(ukG T₀:ℤ):=by
  exact add_le_add b7 (by rw[Finset.mul_sum];exact K6t T₀ tn sites)
 let bA:=fun (ks:sel≠.skip)=>ubf.K4w (sp:=ucl.uqW A B) bsum (m:=(ubf.uj5 sel)) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=xdc R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*xdc W) caps cw (by positivity) mn bf aJ dz dy dc'
  (dvd_mul_right _ _) dI aP b7 aQ (by
  have cast:=ubf.uj5.fee (y:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)) ks capW
  unfold delta at cast
  push_cast at cast ⊢
  exact cast) (by
   intro hf
   exact (ubf.uj5.nf sel hf).elim) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aG x hx).2.1.1.1 ks p' d' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites aF,ucW gV sites ao,ucW rV sites aw,
    ucW kV sites ap,ucW dV sites aB,ucW yV sites aq,
    ucW log sites aj,ucW W sites aY,ucW dc sites aD,
    cO,ucW dp sites aC,cN,ucW ds sites aL,cZ,ak,al,cv,
    osum,asum] at total
   rw[bZ,cg,bN,c9] at total
   exact total) (by
   intro p' d' dL lev hn73 hp73 hl73 valid
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aG x hx).2.1.1.2 ks p' d' dL lev hn73 hp73 hl73 valid)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites aF,ucW gV sites ao,ucW rV sites aw,
    ucW kV sites ap,ucW dV sites aB,ucW yV sites aq,
    ucW log sites aj,ucW W sites aY,ucW dc sites aD,
    cO,ucW dp sites aC,cN,ucW ds sites aL,cZ,ak,al,cv,
    osum,asum,ucl.VSE A B sites ao] at total
   rw[bZ,cg,bN,c9] at total
   exact total) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aG x hx).2.1.2 ks p' d' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites aF,ucW gV sites ao,ucW rV sites aw,
    ucW kV sites ap,ucW dV sites aB,ucW yV sites aq,
    ucW log sites aj,ucW W sites aY,ucW dc sites aD,
    cO,ucW dp sites aC,cN,ucW ds sites aL,cZ,ak,al,cv,
    osum,asum] at total
   rw[bZ,cg,bN,c9] at total
   exact total)
 have paid70 (aV:sel=.aux) (cH:H=16):u7d (xdc R) (B.den.natDegree:ℤ)
   (xdc (udG p q r)) U ((k3t (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ):=by
  have dZ:2*(H*xdc bH)<=3*(4*(B.den.natDegree:ℤ)+((k3t (C A.eta) B.num B.den).natDegree:ℤ)):=by
   have hv:=(cm aV).1
   rw[mul_assoc] at hv
   clear * - hv ye aW
   unfold aW at ye
   omega
  have totalHigh:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aG x hx).1 aV cH _ ubf.K4E)
  simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
   ucW zV sites aF,ucW gV sites ao,ucW rV sites aw,
   ucW kV sites ap,ucW dV sites aB,ucW yV sites aq,
   ucW log sites aj,ucW bH sites a_,ucW dc sites aD,
   cO,ucW dp sites aC,cN,ucW ds sites aL,cZ,ak,al,cv,
   osum,asum] at totalHigh
  rw[bZ,cg,bN,c9] at totalHigh
  have totalJ:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aG x hx).1 aV cH _ ubf.K4F)
  simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
   ucW zV sites aF,ucW gV sites ao,ucW rV sites aw,
   ucW kV sites ap,ucW dV sites aB,ucW yV sites aq,
   ucW log sites aj,ucW bH sites a_,ucW dc sites aD,
   cO,ucW dp sites aC,cN,ucW ds sites aL,cZ,ak,al,cv,
   osum,asum] at totalJ
  rw[bZ,cg,bN,c9] at totalJ
  have bq:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aG x hx).1 aV cH _ ubf.K4B)
  simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
   ucW zV sites aF,ucW gV sites ao,ucW rV sites aw,
   ucW kV sites ap,ucW dV sites aB,ucW yV sites aq,
   ucW log sites aj,ucW bH sites a_,ucW dc sites aD,
   cO,ucW dp sites aC,cN,ucW ds sites aL,cZ,ak,al,cv,
   osum,asum] at bq
  rw[bZ,cg,bN,c9] at bq
  have dU:kYR (((k3t (C A.eta) B.num B.den).natDegree:ℤ):ℚ)
     ((ucG.kz0 (A.secondG B) (k3t (C A.eta) B.num B.den) sites):ℚ):=by
   have jj:j=4:=Nat.pow_right_injective (by decide:2>(1:ℕ)) (show (2:ℕ)^j=2^4 by unfold H at cH;norm_num;omega)
   have gp:=gPow
   have dp:=dPow
   have nn:=cj
   rw[jj] at gp dp nn
   rcases ucG.kNC A B J e Jn en gp dp nn sites with big|sm
   ·exact .inr (.inr (.inr (.inr (.inr (.inr (by exact_mod_cast big))))))
   have le:=Int.cast_le (R:=ℚ) |>.mpr sm
   push_cast at le ⊢
   rcases ucG.kNB (k3t (C A.eta) B.num B.den).natDegree with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
   ·exact .inl ⟨a,by linarith only[b,le]⟩
   ·exact .inr (.inl ⟨a,by linarith only[b,le]⟩)
   ·exact .inr (.inr (.inl ⟨a,by linarith only[b,le]⟩))
   ·exact .inr (.inr (.inr (.inl ⟨a,by linarith only[b,le]⟩)))
   ·exact .inr (.inr (.inr (.inr (.inl ⟨a,by linarith only[b,le]⟩))))
   ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,by linarith only[b,le]⟩)))))
  have dP:=(caps.pair1671 cH).1.imp_left (fun h=>le_trans (by decide:(32255:ℤ)<=32767) h)
  have uAl1:=dP.imp_right (fun h=>h.1)
  exact ubf.Ka2 (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ)) (δ:=(T₀.natDegree:ℤ))
   (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)))
   bf aJ dI aP (by exact aQ.trans (by rw[cH]))
   (by positivity) (by positivity) (by positivity) dZ caps.direct uAl1 dU totalHigh totalJ bq
 have paid:=ubf.jEB t sel H (xdc R) (B.den.natDegree:ℤ)
   (xdc (udG p q r)) U ((k3t (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ (cut.natDegree:ℤ) (pole.natDegree:ℤ) (ujD D cut pole:ℤ) (by positivity) (by positivity) dI bf aQ aJ aP
   capW (fun ks => by
    have bill:=Finset.sum_le_sum (fun x hx => (aG x hx).2.2.2.2 ks)
    simp only[pay60,Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
     ucW gV sites ao,ucW rV sites aw,ucW kV sites ap,
     ucW dV sites aB,ucW yV sites aq,ucW log sites aj,
     al] at bill
    rw[bZ,cg,bN,c9] at bill
    unfold U
    linarith only[bill,dI,bf,aP,aQ,aJ,ab])
   range e7 dW a0 (H*xdc Wd) pair
   (fun psi a t' P' Q' qp ha rg sp vz val plus => by
    subst a
    have aO:=Finset.sum_le_sum (fun x hx => (aG x hx).2.2.2.1 psi t' P' Q' qp rg sp vz val plus)
    simp only[ubf.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     ucW zV sites aF,ucW gV sites ao,ucW rV sites aw,
     ucW kV sites ap,ucW dV sites aB,ucW yV sites aq,
     ucW jet sites ci,ucW log sites aj,ucW W sites aY,
     ucW Wd sites dJ,ucW dc sites aD,cO,ucW dp sites aC,cN,ak,al,cv] at aO
    rw[bZ,cg,bN,c9] at aO
    have hx:H*((14-a0)*xdc W+a0*xdc Wd) =
      (14-a0)*(H*xdc W)+a0*(H*xdc Wd):=by ring
    rw[hx] at aO
    have b7:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
     exact_mod_cast usT D cut pole sites
    exact aO.trans (add_le_add_right (mul_le_mul_of_nonneg_left b7 qp) _))
   (fun t' P' Q' qp rg sp vz val plus => by
    have aO:=Finset.sum_le_sum (fun x hx => (aG x hx).2.2.1 t' P' Q' qp rg sp vz val plus)
    simp only[ubf.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     ucW zV sites aF,ucW gV sites ao,ucW rV sites aw,
     ucW kV sites ap,ucW dV sites aB,ucW yV sites aq,
     ucW jet sites ci,ucW log sites aj,ucW W sites aY,
     ucW dc sites aD,cO,ucW dp sites aC,cN,ak,al,cv] at aO
    rw[bZ,cg,bN,c9] at aO
    have b7:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
     exact_mod_cast usT D cut pole sites
    exact aO.trans (add_le_add_right (mul_le_mul_of_nonneg_left b7 qp) _))
   ((((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)):ℚ) (fun hh ks=>by
    have w:=bA ks
    have dH:min H 2048=16:=by omega
    rw[dH] at w
    constructor
    ·intro hsel
     rw[hsel] at w
     have uz8:=paid70 hsel hh
     push_cast at uz8 ⊢
     exact uz8
    ·intro hsel
     rw[hsel] at w
     have uz8:=ubf.Kbb w.plainB.plain (by positivity) (by positivity) (by positivity)
     push_cast at uz8 ⊢
     exact uz8)
 dsimp only
 rcases paid with src|⟨lo,ks⟩
 ·left
  rcases src with easy|⟨hh,psi⟩
  ·left;unfold U at easy;push_cast at easy ⊢;exact easy
  right
  have w:=bA (by rw[psi];intro h;cases h)
  rw[psi] at w
  have dH:min H 2048=16:=by omega
  rw[dH] at w
  unfold U at w
  push_cast at w ⊢
  exact w
 right
 have levels:=(ubf.klM j H rfl lo).1
 right
 refine ⟨(ubf.uj5 sel),min H 2048,ubf.uj5.ne sel,levels,(fun h=>False.elim (ubf.uj5.nf sel h)),(fun h=>False.elim (ubf.uj5.ng sel h)),?_⟩
 have claim:=bA ks
 unfold U at claim
 push_cast at claim ⊢
 exact ⟨claim.plainB.plain,fun _ => claim⟩
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.ube
end UnitAlphaWallHeight6436
end ProofsAlphaWallHeight6436
