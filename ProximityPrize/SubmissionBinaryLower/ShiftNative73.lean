import ProximityPrize.SubmissionBinaryLower.Layer74
import ProximityPrize.SubmissionBinaryLower.ProbeClaim72
import ProximityPrize.SubmissionBinaryLower.ShiftPass73
import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.Charge32Extra71
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.AuxBill70
import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.SKApply60
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg => (by clear * - a b c;omega)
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
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem SR7 (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (ON:Finset L) (d:ℤ):
  let U:=ACN (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let H:ℤ:=((2^j:ℕ):ℤ)
  2*H<=d ->4*z+d<=y ->
  (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-d)) ->
  (∀k:ℤ,k=512\/k=4096->4*z+k<=y->
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-k))->k<=d)->min H 2048=128->uxY.Shape z y (AM7 (A.WT B) U ON) d:=by
 intro U y z H AWy lim cap0 reb hh
 have hj:j=7:=by
  have hp:((2^j:ℕ):ℤ)=128:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^7:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 by_cases Qm:12032<=y
 .exact Or.inr (.inl Qm)
 have ld:(linear emb AHr).natDegree=256:=udv emb AHr 8 uqC.1 uqC.2
 have hd:(linear emb AG6).natDegree=4096:=udv emb AG6 12 EOh.1 EOh.2
 obtain ⟨S,a,f,ej,_,dy,_,dz,bound⟩:=GBI A B 7 J e jn en gd ed num ON AHr AG6 4096
  (by decide) ld C6x
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change Frame S 512 4096 (linear emb AG6) (linear emb AHr) a at f
 have de:S.e=e:=by
  have dx:=A.u0d B 7 J e gd ed (linear emb AHr) (linear emb AG6) ld C6x
  change U.natDegree=max (256+4*B.den.natDegree) (512*(J+linear emb AG6*e).natDegree) at dx
  have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  have eq:linear emb AG6*(S.e-e)=J+linear emb AG6*e-a:=by
   rw[<-ej,f.ej]
   linear_combination -(linear emb AG6*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb AG6≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb AG6*e) a)
  rw[<-eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y at Qm
  omega
 have Tj:H=128:=by unfold H;norm_num
 have conv (k:ℤ) (ok:k=512\/k=4096) (low:4*z+k<=y)
    (Kw:∀i,512*((AFK i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k)):k<=d:=by
  apply reb k ok low
  intro i
  change 512*((AFK i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[Dmb,natDegree_map_eq_of_injective (algebraMap K L).injective,<-ej,<-de]
  exact Kw i
 apply uxY.pass emb f z y _ d (by unfold z;omega) (by unfold y;omega) (by omega) _
   (fun t ht=>bound t (f.witness ht)) conv
 intro dv
 have py:512∣y:=by unfold y;omega
 have pz:128∣z:=by unfold z;omega
 apply reb 512 (.inl rfl) (by omega)
 intro i
 have h:=cap0 i
 rw[Tj] at h ⊢
 omega
end ProximityPrize.SubmissionBinaryLower.ucG.umB
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
theorem Sdy (f:ℕ->ℤ) (y z t:ℤ) (nn:0<=t) (bound:4*z+t<=y)
 (Kw:∀i,f i<=8*z+(y-4*z-t)):
 ∃d:ℤ,0<=d/\ 0<=y-4*z-d/\ (∀i,f i<=8*z+(y-4*z-d))/\
 (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d)/\ t<=d/\
 (∀k:ℤ,k=512\/k=4096\/k=6144->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d):=by
 obtain ⟨d,dn,ADd,ok,top,ex⟩:=O29 f y z t nn bound Kw
 by_cases hh:d<6144/\ 4*z+6144<=y/\ (∀i,f i<=8*z+(y-4*z-6144))
 .refine ⟨6144,by decide,by omega,hh.2.2,?_,by omega,?_⟩
  .intro k a b c;exact (top k a b c).trans hh.1.le
  .intro k a;omega
 by_cases h:d<512/\ 4*z+512<=y/\ (∀i,f i<=8*z+(y-4*z-512))
 .refine ⟨512,by decide,by omega,h.2.2,?_,by omega,?_⟩
  .intro k a b c;exact (top k a b c).trans h.1.le
  .rintro k (rfl|rfl|rfl) b c
   .exact le_rfl
   .exact (top _ (.inr (.inr rfl)) b c).trans h.1.le
   .exfalso;exact hh ⟨by omega,b,c⟩
 refine ⟨d,dn,ADd,ok,top,ex,?_⟩
 rintro k (rfl|rfl|rfl) b c
 .by_contra! bd;exact h ⟨bd,b,c⟩
 .exact top _ (.inr (.inr rfl)) b c
 .by_contra! bd;exact hh ⟨bd,b,c⟩
end ProximityPrize.SubmissionBinaryLower.ube.MY
end ProofsShiftNative73
section ProofsAlphaWallHeight6436
section UnitSpecE53
section
namespace ProximityPrize.SubmissionBinaryLower.ube
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open MY
theorem MY.uD0k:GTQ 16 0 (um9 0) ⟨10883,13850,4992,9705,7258,635,1572,0,0,0,29516,64746,32357,0,41⟩:=by
 constructor
 .intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp BbF hw O1 hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  norm_num[u6D,uzA] at cost
  clear hsp
  have zlo:16<=H:=OC range
  have vre:e+2*v<=r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i<=r-w:=by clear * - hi hv hw hv3 O1 he;by_cases h:v=1<;>omega
  have vk:2*v-i<=K:=by clear * - hi hK hv hv1 hv3;omega
  have vw:v-i<=K+w:=by
   clear * - hi hK hn hv hv3 vk
   by_cases vv:v=1
   .have:=hv3 vv
    by_cases neg:w<0
    .have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by
   clear * - hi hv hv3 src he
   by_cases vv:v=1
   .have:=hv3 vv;omega
   by_cases ii:i=1
   .have:=src ii;omega
   omega
  have pos:10883*(K-r+w)<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   linarith
  have neg: -13850*(K-r+w)-7258<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   linarith
  have K3:(K-r+w)%2=0 -> -13850*(K-r+w)<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   intro tm
   have hk:e+2*v-i<=K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    .have:=hv3 h;omega
    by_cases h:i=1
    .have:=src h;omega
    omega
   have hu:e+2*v<=K+w:=by
    clear * - tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h
  .have bg:=K3 (OD h BbF)
   linarith
  .linarith
  .linarith
  .have bg:=K3 (OD h BbF)
   linarith
  .have bg:=K3 (OD h BbF)
   linarith
  .by_cases eq:4*(K-r+w)= -2*H
   .have bg:=K3 (by clear * - eq BbF;lia)
    linarith
   have ABc:4*(K-r+w)<= -2*H-4:=OE h eq BbF
   linarith
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz CqY hG hw ATR AE6 hfar hY
  have A9a:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  norm_num[u9Y] at hY
  obtain ⟨va,residual,rG,re⟩:=u0t A9a b0 bi so CqY hG hw ATR
  clear A9a
  have lo:16<=H:=OC range
  have hiH:H<=16:=OC range
  rcases hY with hY|hY
  .have hq:=hfar (OD hH hY)
   rcases hq with xf|xf<;>rcases ATR with h|h<;>
    linarith
  rcases ATR with h|h
  .linarith
  .rcases AE6 with pa|pa|pa<;>linarith
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have A9a:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[BHH,um9] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=u2X A9a src hs3 hv3
  clear A9a
  have lo:16<=H:=OC range
  have hiH:H<=16:=OC range
  have hf:0<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r<=1
   .by_cases rr:r=1
    .have:=hw1 rr
     lia
    omega
   by_cases odd:e=1
   .have ge:3<=r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  .have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   .rcases hM with hm|hm<;>linarith
   .rcases hM with hm|hm<;>linarith
   .have wr:3*w<=2*r+3*i-4*v-b:=by linarith
    have ve:i+v<=e:=by
     have vp:=hv3.2
     clear * - hi hv he vp src
     by_cases h:v=1
     .have:=vp h;omega
     by_cases h:i=1
     .have:=src h;omega
     omega
    have rh:H<=2*(r+i):=by
     rcases hM with hm|hm
     .linarith
     .linarith
    have ev:H+2*e<=2*r+4*i:=by
     obtain ⟨l,hl⟩:=hv3.1
     clear * - hl hp rh he hi
     lia
    linarith
   .linarith
  .have hY:=hY0 (OD h hH)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases Qm:4*G-H<M
   .have hh:=hhi Qm
    linarith
   .linarith
   .have hh:=hhi Qm
    linarith
   .linarith
  .have hY:=hY0 (OD h hH)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases Qm:4*G-H<M
   .have hh:=hhi Qm
    linarith
   .linarith
   .have hh:=hhi Qm
    linarith
   .linarith
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have A9a:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Main,um9] at hmt ht
  have rlo:16<=H:=OC range
  have rhi:H<=16:=OC range
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=u0u A9a b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear A9a
  have GlU:0<=487296*s+509388*a+16383*H-435480*e+178224*v+2422872*i-1454124*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   .have:=va vv
    lia
   by_cases ii:i=1
   .by_cases bb:b=1<;>first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>lia
  unfold s at GlU
  have GlV:0<=-571500*a+487296*y+59535*H-261288*e-1062576*v+2330856*i-1164852*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   .have:=va vv
    lia
   by_cases ii:i=1
   .by_cases bb:b=1<;>first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
   rcases CR0 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>lia
  unfold y at GlV
  have GlW:0<=2697*a+26801*y+1984*H-43548*e-46500*v+290529*i-161493*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   .have:=va vv
    lia
   by_cases ii:i=1
   .by_cases bb:b=1<;>first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>lia
  unfold y at GlW
  rcases hmc with h|h|h|h
  .obtain u|u|u|u|u|u|u|u:=ht h
   .linarith
   .linarith
   .linarith
   .have FV4:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     lia
    have Lg:0<=487296*s+509388*a-2373*H-435480*e+178224*v+2422872*i-1454124*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 FV4 rlo rhi
     clear_value s
     by_cases vv:v=1
     .have:=va vv
      lia
     by_cases ii:i=1
     .by_cases bb:b=1<;>first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases CR0 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at Lg
    linarith
   .linarith
   .have FV4:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     lia
    have GX2:0<=487296*s+509388*a-59859*H-435480*e+178224*v+2422872*i-1454124*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 FV4 rlo rhi
     clear_value s
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     .omega
     all_goals
      rcases IvV ha with av|av|av|av|av<;>omega
    unfold s at GX2
    linarith
   .linarith
   .rcases h7 h u.1 with h7|h7
    .have Efv:(y+32)%3=0:=OE yi h range
     have FHe:0<=-571500*a+487296*y-12735*H-261288*e-1062576*v+2330856*i-1164852*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py Efv rlo rhi
      clear_value y
      by_cases vv:v=1
      .have:=va vv
       lia
      by_cases ii:i=1
      .by_cases bb:b=1<;>first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
      rcases CR0 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>lia
     unfold y at FHe
     linarith
    .linarith
  .have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   .linarith
   .linarith
   .have Efv:(y+64)%3=0:=OE yi h range
    have Ln:0<=-571500*a+487296*y-10359*H-261288*e-1062576*v+2330856*i-1164852*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py Efv rlo rhi
     clear_value y
     by_cases vv:v=1
     .have:=va vv
      lia
     by_cases ii:i=1
     .by_cases bb:b=1<;>first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases CR0 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>lia
    unfold y at Ln
    linarith
  .have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   .linarith
   .linarith
   .linarith
  .have vm:=hmt (by linarith)
   by_cases lg:G<=5*H
   all_goals linarith
end
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open MY
theorem MY.uD0j:Ihs 16 u1i ⟨12380,12380,2893,11800,8852,6489,1012,0,0,3120,29516,64774,32357,0,520⟩:=by
 constructor
 .intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp BbF hw O1 hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[MY.Zero,u1i,zero_mul] at cost
  clear hsp
  have zlo:16<=H:=OC range
  have vre:e+2*v<=r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i<=r-w:=by clear * - hi hv hw hv3 O1 he;by_cases h:v=1<;>omega
  have vk:2*v-i<=K:=by clear * - hi hK hv hv1 hv3;omega
  have vw:v-i<=K+w:=by
   clear * - hi hK hn hv hv3 vk
   by_cases vv:v=1
   .have:=hv3 vv
    by_cases neg:w<0
    .have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by
   clear * - hi hv hv3 src he
   by_cases vv:v=1
   .have:=hv3 vv;omega
   by_cases ii:i=1
   .have:=src ii;omega
   omega
  have pos:12380*(K-r+w)<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   linarith
  have neg: -12380*(K-r+w)-8852<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   linarith
  have K3:(K-r+w)%2=0 -> -12380*(K-r+w)<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   intro tm
   have hk:e+2*v-i<=K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    .have:=hv3 h;omega
    by_cases h:i=1
    .have:=src h;omega
    omega
   have hu:e+2*v<=K+w:=by
    clear * - tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h|h|h
  .have bg:=K3 (OD h BbF)
   linarith
  .have bg:=K3 (OD h BbF)
   linarith
  .linarith
  .linarith
  .linarith
  .have bg:=K3 (OD h BbF)
   linarith
  .have bg:=K3 (OD h BbF)
   linarith
  .by_cases eq:4*(K-r+w)= -2*H
   .have bg:=K3 (OD eq BbF)
    linarith
   have ABc:4*(K-r+w)<= -2*H-4:=OE h eq BbF
   linarith
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz CqY hG hw ATR AE6 hY
  have A9a:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[u1i,zero_mul,add_zero] at hY
  obtain ⟨va,residual,rG,re⟩:=u0t A9a b0 bi so CqY hG hw ATR
  clear A9a
  have lo:16<=H:=OC range
  have hiH:H<=16:=OC range
  rcases ATR with h|h
  .linarith
  .rcases AE6 with pa|pa|pa<;>linarith
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have A9a:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[BHH,u1i] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=u2X A9a src hs3 hv3
  clear A9a
  have lo:16<=H:=OC range
  have hiH:H<=16:=OC range
  have hf:0<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r<=1
   .by_cases rr:r=1
    .have:=hw1 rr
     lia
    omega
   by_cases odd:e=1
   .have ge:3<=r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  .have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   .rcases hM with hm|hm<;>linarith
   .rcases hM with hm|hm<;>linarith
   .have wr:3*w<=2*r+3*i-4*v-b:=by linarith
    have ve:i+v<=e:=by
     have vp:=hv3.2
     clear * - hi hv he vp src
     by_cases h:v=1
     .have:=vp h;omega
     by_cases h:i=1
     .have:=src h;omega
     omega
    have rh:H<=2*(r+i):=by
     rcases hM with hm|hm
     .linarith
     .linarith
    have ev:H+2*e<=2*r+4*i:=by
     obtain ⟨l,hl⟩:=hv3.1
     clear * - hl hp rh he hi
     omega
    linarith
   .linarith
  .have hY:=hY0 (OD h hH)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases Qm:4*G-H<M
   .have hh:=hhi Qm
    linarith
   .linarith
   .have hh:=hhi Qm
    linarith
   .linarith
  .have hY:=hY0 (OD h hH)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases Qm:4*G-H<M
   .have hh:=hhi Qm
    linarith
   .linarith
   .have hh:=hhi Qm
    linarith
   .linarith
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
  have A9a:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Main,u1i] at hmt ht
  have rlo:16<=H:=OC range
  have rhi:H<=16:=OC range
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=u0u A9a b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear A9a
  have GlU:0<=480396*s+524808*a+39198*H-531120*e+150624*v+2445252*i-1461024*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   .have:=va vv
    lia
   by_cases ii:i=1
   .by_cases bb:b=1<;>first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>lia
  unfold s at GlU
  have GlV:0<=-549828*a+480396*y+67524*H-318672*e-1062576*v+2331864*i-1164852*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   .have:=va vv
    lia
   by_cases ii:i=1
   .by_cases bb:b=1<;>first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>lia
  unfold y at GlV
  have GlW:0<=19782*a+18166*y+157568*H-53112*e-28536*v+277224*i-157002*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   .have:=va vv
    lia
   by_cases ii:i=1
   .by_cases bb:b=1<;>first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>lia
  unfold y at GlW
  rcases hmc with h|h|h|h
  .obtain u|u|u|u|u|u|u|u:=ht h
   .linarith
   .linarith
   .linarith
   .linarith
   .linarith
   .have FV4:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     lia
    have GX2:0<=480396*s+524808*a-53994*H-531120*e+150624*v+2445252*i-1461024*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 FV4 rlo rhi
     clear_value s
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     .omega
     all_goals
      rcases IvV ha with av|av|av|av|av<;>omega
    unfold s at GX2
    linarith
   .have Efv:(y+32)%3=0:=OE yi h range
    have FHe:0<=-549828*a+480396*y-7464*H-318672*e-1062576*v+2331864*i-1164852*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py Efv rlo rhi
     clear_value y
     by_cases vv:v=1
     .have:=va vv
      lia
     by_cases ii:i=1
     .by_cases bb:b=1<;>first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases CR0 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>lia
    unfold y at FHe
    linarith
   .linarith
  .have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   .linarith
   .linarith
   .linarith
  .have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   .linarith
   .linarith
   .linarith
  .have vm:=hmt (by linarith)
   by_cases lg:G<=5*H
   all_goals linarith
end
end ProximityPrize.SubmissionBinaryLower.ube
end
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
set_option maxHeartbeats 3600000
set_option maxRecDepth 5400
theorem RiX (t:BXH) (k:FifthJet.ABt)
  (H AEy lU AE7 AEq mY AHD AJi ADw K c Λ xT V low joint S:ℤ)
  (db dt back:ℤ) (dbn:0<=db) (dtn:0<=dt)
  (hk:2*K=AE7)
  (hc:4*c<=4*lU+mY)
  (hl:Λ<= -H)
  (hx:4*xT<=8*lU+mY)
  (hi:low<=AHD)
  (BiX:2*S<=k.umu lU (mY-4*lU) (8*lU+2*AE7-4*AEq-4*AEy))
  (Lo:k=.skip->171966464+244*lU+134*mY+640*ADw<=118*AE7+304*AEq+152*AEy+640*AHD)
  (range:t.bound H)
  (Dta:4*lU+2*H<=mY)
  (Aa9:ucG.LTO H lU mY joint)
  (a0 S2:ℤ)
  (pair:a0=0\/(a0=(if H=64 then 2 else 3)/\S2<=S-H))
  (L6:k=.WV ->∀ (a t':ℤ) (P:Weight) (Q:ℤ),0<=Q→a=a0 ->
   ufo t' H->(t'= -512->lU=0)->P.V=0 ->
   GT4 t' a (um9 a) P Q->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B->0<=P.score (K-2*db-dt) (AEq-db-dt) (524288+lU-AEy+db)
    (524288+lU) mY c Λ xT V lU ADw low AJi joint ((14-a)*S+a*S2)+Q*back)
  (all:∀ (t':ℤ) (P:Weight) (Q:ℤ),0<=Q->ufo t' H->(t'= -512->lU=0)->P.V=0 ->
   GT5 t' (u8t k) P Q->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B->0<=P.score (K-2*db-dt) (AEq-db-dt) (524288+lU-AEy+db) (524288+lU) mY c Λ xT V lU ADw low AJi joint S+Q*back) (a65:ℚ)
  (LI:H=16->k≠.skip->(k=.aux->u7d AEy lU AE7 AEq mY AHD AJi ADw)/\ (k=.WV->u7e AEy lU AE7 AEq mY AHD AJi ADw a65)):
  (FkT AEy lU AE7 AEq mY AHD AJi ADw a65 \/H=16/\ k=.WV) \/(32<=H/\k≠.skip):=by
 have hH:16<=H:=by
  clear * - range
  cases t<;>simp only[BXH.bound] at range<;>omega
 have LC:4*lU+32<=mY:=by linarith only[hH,Dta]
 by_cases ks:k=.skip
 .exact .inl (.inl (.skip (by exact_mod_cast LC) (by exact_mod_cast Lo ks)))
 by_cases hh:H=16
 .cases k
  .rcases pair with hα | ⟨hα,hs2⟩
   .have RA:=L6 rfl 0 16 ⟨10883,13850,4992,9705,7258,635,1572,0,0,0,29516,64746,32357,0,41⟩ 0 (by decide) hα.symm (by simpa [ufo] using hh) (fun h=>by omega) rfl uD0k.fee50 (by decide)
    simp only[Weight.score] at RA
    simp only[FifthJet.ABt.umu] at BiX
    obtain MG|MG:=le_total (8*lU+2*AE7-4*AEq-4*AEy) 0
    .rw[max_eq_left MG] at BiX
     have am:30821943552+47064*lU+22657*mY+118064*ADw+129428*AJi<=21766*AE7+55400*AEq+19968*AEy+258984*AHD:=by linarith only[hk,hc,hl,hx,hi,RA,dbn,dtn,BiX,hh]
     exact .inl (.inr ⟨hh,rfl⟩)
    .rw[max_eq_right MG] at BiX
     have am:30821943552+28696*lU+22657*mY+118064*ADw+129428*AJi<=26358*AE7+46216*AEq+10784*AEy+258984*AHD:=by linarith only[hk,hc,hl,hx,hi,RA,dbn,dtn,BiX,hh]
     exact .inl (.inr ⟨hh,rfl⟩)
   .rcases Aa9.Oek hh with further | further
    .have RA:=L6 rfl 3 16 ⟨35617,43779,23175,21120,79396,1570,2109,0,0,0,95461,100000,0,0,151⟩ 0 (by decide) (by clear * - hh hα;split at hα<;>omega) (by simpa [ufo] using hh) (fun h=> by omega) rfl uD0o.fee50 (by decide)
     simp only[Weight.score] at RA
     simp only[FifthJet.ABt.umu] at BiX
     obtain MG|MG:=le_total (8*lU+2*AE7-4*AEq-4*AEy) 0
     .rw[max_eq_left MG] at BiX
      have am:46446755904+68538*lU+147437*mY+190922*ADw<=35617*AE7+87558*AEq+46350*AEy+200000*AHD:=by linarith only[further,hs2,hk,hc,hl,hx,hi,RA,dbn,dtn,BiX,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
     .rw[max_eq_right MG] at BiX
      have am:46446755904+34714*lU+147437*mY+190922*ADw<=44073*AE7+70646*AEq+29438*AEy+200000*AHD:=by linarith only[further,hs2,hk,hc,hl,hx,hi,RA,dbn,dtn,BiX,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
    .have RA:=L6 rfl 3 16 ⟨15272,17768,10804,8839,10427,2768,803,0,0,0,39720,40000,0,3463,67⟩ 0 (by decide) (by clear * - hh hα;split at hα<;>omega) (by simpa [ufo] using hh) (fun h=> by omega) rfl uD0i.fee50 (by decide)
     simp only[Weight.score] at RA
     simp only[FifthJet.ABt.umu] at BiX
     obtain MG|MG:=le_total (8*lU+2*AE7-4*AEq-4*AEy) 0
     .rw[max_eq_left MG] at BiX
      have am:1970069770240+2519616*lU+1186859*mY+7626240*ADw<=1466112*AE7+3411456*AEq+2074368*AEy+7680000*AHD:=by linarith only[further,hs2,hk,hc,hl,hx,hi,RA,dbn,dtn,BiX,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
     .rw[max_eq_right MG] at BiX
      have am:1970069770240+1078848*lU+1186859*mY+7626240*ADw<=1826304*AE7+2691072*AEq+1353984*AEy+7680000*AHD:=by linarith only[further,hs2,hk,hc,hl,hx,hi,RA,dbn,dtn,BiX,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
  .have RA:=all 16 ⟨12380,12380,2893,11800,8852,6489,1012,0,0,3120,29516,64774,32357,0,520⟩ 0 (by decide) (by simpa [ufo] using hh) (fun h=>by omega) rfl uD0j.fee50 (by decide)
   simp only[Weight.score] at RA
   simp only[FifthJet.ABt.umu] at BiX
   have am:30813519104+3696*lU+23719*mY+118064*ADw+129428*AJi<=24760*AE7+49520*AEq+11572*AEy+259096*AHD:=by linarith only[hk,hc,hl,hx,hi,RA,dbn,dtn,BiX,hh]
   exact .inl (.inl (.aux16m0 (by exact_mod_cast LC) (by exact_mod_cast am) ((LI hh ks).1 rfl)))
  .exact (ks rfl).elim
 have h32:32<=H:=by
  clear * - range hh
  cases t<;>simp only[BXH.bound] at range<;>omega
 exact .inr ⟨h32,ks⟩
def uj5:FifthJet.ABt ->ALz
 | .WV=> .p
 | .aux=> .a
 | .skip=> .a
theorem uj5.ne (k:FifthJet.ABt):uj5 k≠.even:=by cases k<;>decide
theorem uj5.ng (k:FifthJet.ABt):uj5 k≠.g:=by cases k<;>decide
theorem uj5.nf (k:FifthJet.ABt):uj5 k≠.f:=by cases k<;>decide
theorem uj5.CEB (k:FifthJet.ABt) (b:ℤ):(uj5 k).CEB b=0:=by cases k<;>rfl
variable {m b ν y z:ℤ}
private theorem Ls (h:FifthJet.ABt.uny .WV m b ν y)
  (Qw:m=0->0<z->min 0 b<=y):Info IDK m b ν y z:=by
 have x:=FnY h.1 Qw
 exact ⟨x.floor,x.mult,x.plain,x.Qw,x.left,x.right,x.n1,
  fun a b=>(h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=>(h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=>⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=>(h.2.2.1 rfl a b).2⟩
private theorem Lq (h:FifthJet.ABt.uny .aux m b ν y):
  Info u1i m b ν y z:=by
 have x:=HWl (z:=z) h.1
 exact ⟨x.floor,x.mult,x.plain,x.Qw,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
theorem uj5.read {k:FifthJet.ABt} {H G:ℤ} (ks:k≠.skip)
  (w:FifthJet.ABt.uny k (G/H) b ν y)
  (Qw:k=.WV->G/H=0->0<z->min 0 b<=y):
  (uj5 k).Afc H G z b ν y:=by
 cases k with
 | WV=>exact Ls w (Qw rfl)
 | aux=>exact Lq w
 | skip=>exact (ks rfl).elim
theorem uj5.MO {k:FifthJet.ABt} {S z y Δ:ℤ} (ks:k≠.skip)
  (h:2*S<=k.umu z (y-4*z) Δ):
  CXC (uj5 k) z y Δ S:=by
 cases k with
 | WV=>simp only[CXC,uj5,FifthJet.ABt.umu] at h ⊢;exact_mod_cast h
 | aux=>simp only[CXC,uj5,FifthJet.ABt.umu] at h ⊢;exact_mod_cast h
 | skip=>exact (ks rfl).elim
end ProximityPrize.SubmissionBinaryLower.ube.MY
end UnitSpecE53
section UnitPEMoveE48
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open MY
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
 .left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
namespace MY
variable {m b ν y z:ℤ}
private theorem IDJ (h:FifthJet.ABt.uny .WV m b ν y)
  (Qw:m=0->0<z->min 0 b<=y):Info IDK m b ν y z:=by
 have x:=FnY h.1 Qw
 exact ⟨x.floor,x.mult,x.plain,x.Qw,x.left,x.right,x.n1,
  fun a b=>(h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=>(h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=>⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=>(h.2.2.1 rfl a b).2⟩
private theorem H9s (h:FifthJet.ABt.uny .aux m b ν y):
  Info u1i m b ν y z:=by
 have x:=HWl (z:=z) h.1
 exact ⟨x.floor,x.mult,x.plain,x.Qw,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
end MY
theorem uwW.uBTt {db dt:ℤ} {kind:ZR} {n:lI}
  (vQ:uwW db dt kind n) (pr:AIk kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (branch:FifthJet.Branch) (V:ℤ)
  (k:FifthJet.ABt) (S:ℤ) (P:Weight) (BLD:P.V=0) (Q:ℤ) (qp:0<=Q) (val:GT5 t (u8t k) P Q)
  (plus:0<=P.A/\0<=P.B/\P.C+4*Q<=P.B) (bcz:kind=.zero->bc=0)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.Akp)
  (hsp:t= -512→n.kU=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.Np
  let K:=n.tE
  let e:=n.RE
  H∣G->H∣n.kU ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.kU+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b→b % 4=1->0<=h) ->
  (G=0→b= -1 -> -1<=h) ->
  FifthJet.Local branch (G/H) b 0 (Λ/H) V ->
  (0<n.kU->0<=V) ->
  FifthJet.ABt.uny k (G/H) b 0 S ->
  (k=.WV->G/H=0->0<n.kU->min 0 b<=S) ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.AOs-n.ABa ->
   b=0/\∃ ν:ℤ,0<ν/\
    4*min (n.leading+2*G-w-r) (G+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)/\
    FifthJet.Local branch (G/H) b ν (Λ/H) V/\FifthJet.ABt.uny k (G/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.kU v δ bc (if 0<G then e else 0) (H*S)+Q*ρ:=by
 intro H AE9 AQi δ v G AS7 e AQT Ab2 hc hb hL hL0 hh Tj SX mZ hp yL Qw AP9 AA0 A8T ρ qn qh bo
 rcases vQ with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 .simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  exact MY.uBTs pr j hj b Λ h c t bc branch V k S P BLD Q qp val range bc0 bci so hsp AQT Ab2 hc hb hL hL0 hh Tj SX mZ hp yL Qw AP9 AA0 A8T ρ qn ⟨qh,fun _ BqO=>by
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 .let spec:=u8t k
  let τ:=S
  have step (ν:ℤ) (_:FifthJet.Local branch (G/H) b ν (Λ/H) V)
    (w0:FifthJet.ABt.uny k (G/H) b ν S):Info spec (G/H) b ν τ n.kU:=by
   unfold spec τ
   cases k with
   | WV=>exact IDJ w0 (AA0 rfl)
   | aux=>exact H9s w0
   | skip=>exact Dm9 w0.1
  have lp:=step 0 yL AP9
  obtain ⟨dK,dr,dw,de⟩:=raw.RA pr
  change AS7-2*db=_ at dK
  change AE9-db=_ at dr
  change AQi+db=_ at dw
  change e=0 at de
  have d0:δ=0:=raw.low
  have v0:v=0:=raw.three
  have g0:G=0:=raw.noG
  have i0:bc=0:=by change bc<=δ at bci;omega
  have h0:=Tj g0
  rw[g0] at lp hc
  rw[dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.BFv
  obtain ⟨hH,YF,_,_⟩:=BhO j hj
  change 16<=H at hH
  change 16∣H at YF
  have c0:c=0:=by simpa using hc
  have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
  have q:AtH 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=DnE (0-0+0) hH hzd Ab2
   (by linarith only[hb,dK,dr,dw]) hL0 h0 (hp g0) lp
  have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
   (by decide) hzd hsp (Int.emod_eq_zero_of_dvd YF) (by decide) (by decide)
   (by decide) (by decide) zz 0 (by decide) (by norm_num)
  simp only[Weight.score,Weight.localPrice,BLD,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only[v,mul_nonneg qp qn]
 subst dt
 simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
 let r:=AE9-3*d+d%2
 let w:=AQi-d+d%2
 let K:=AS7-2*d
 let a:=n.leading-4*d+2*(d%2)
 have sh:=raw.normalize pr
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.kU+K-r+w):=by
  unfold K r w
  linarith only[hb]
 obtain ⟨τρ,qn',qh',le⟩:=Jrj K AE9 AQi δ d Q P.B P.C ρ
  (by have:=raw.pos;omega) plus.2.2 qn qh bo
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.kU v δ bc
   (if 0<G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let spec:=u8t k
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.kU v δ bc
   (if 0<G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.kU v δ bc (if 0<G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[BLD]
  ring
 rw[eq]
 have step (ν:ℤ) (_:FifthJet.Local branch (G/H) b ν (Λ/H) V)
   (w0:FifthJet.ABt.uny k (G/H) b ν S):Info spec (G/H) b ν τ n.kU:=by
  unfold spec τ
  cases k with
  | WV=>exact IDJ w0 (AA0 rfl)
  | aux=>exact H9s w0
  | skip=>exact Dm9 w0.1
 have lp:=step 0 yL AP9
 obtain ⟨hH,YF,_,_⟩:=BhO j hj
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.Awx AQT hc
 have ⟨hr0,hK,hs⟩:=sh.basic pr.Awx
 have he:e=0\/e=1:=pr.A7M
 have hi:δ=0\/δ=1:=sh.low
 have hi':0<=δ:=by omega
 have hz:0<=n.kU:=pr.BFv
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:AtH K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,OC he,hi',OD v0 hi,hr0,sh.ADK,hK,hs,
   fun h=> (v1 h).elim,fun _=> by have par:=sh.AE6;clear * - par he hr0;omega,sh.AE6⟩
 have so':4*v-3*δ+bc<=2*K-w:=raw.so pr bc bci bcz
 rcases hGcase with h0|hg
 .obtain ⟨hw,O1,hn⟩:=sh.CWt h0
  rw[h0] at q lp ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=DnE (K-r+w) hH hz Ab2
   (by linarith only[hb]) hL0 (Tj h0) (hp h0) lp
  have BbF:H%16=0:=Int.emod_eq_zero_of_dvd YF
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp BbF hw O1 hn (fun h=>(v1 h).elim) zz τρ qn' qh'
 have gp:0<G:=OD hH hg
 have zz:n.kU=0:=by rcases pr.A3N with h|h<;>clear * - h gp<;>omega
 have hgh:H<=G:=OD hH hg
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hgh)
 have hm:=upk hH AQT hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have Bzx:v=1→e=1:=fun h=>(v1 h).elim
 have X4:w<=r->(2*G-δ<=r\/2*G+a<=w+r) ->
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.kU v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.X4 q range bc0 bci so' he' Bzx hz YF hgh hw ca py
   (EHN hH (by linarith only[hb,zz]) lp)
 by_cases hcG:n.Np<=n.ABa
 .obtain ⟨h2g,hw⟩:=sh.DFc gp hcG
  exact add_nonneg (X4 hw (Or.inl h2g)) (mul_nonneg qp qn')
 have hLs:=(ukb pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 .have eq:n.leading+2*G-AQi-AE9=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at A8T
  obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,one,two⟩:=A8T gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.D1q gp (lt_of_not_ge hcG) hkw
  have CZP:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.AmB
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.AOs-n.ABa) with h|h
   .rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,pr.AmB,sh.KX,hMin]
  have hhL:0<=Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H<=H*h:=by nlinarith only[hH,SX (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   .exact .inr (.inr ⟨OD hs' hH,OD hs' hH⟩)
  have nw:=CG4 hH AQT hg (step ν one two) hb0 hν CZP hΛ hx hx4
  exact add_nonneg (val.Wu q range bc0 bci so' he' hz haG hkw h3w ⟨YF,fun h=>(v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp qn')
 by_cases hw:w<=r
 .exact add_nonneg (X4 hw (Or.inr (by clear * - hLf;lia))) (mul_nonneg qp qn')
 obtain ⟨hwr,h2r₀,h5⟩:=sh.EYD (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 .have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0<=K-r+w:=OE hw' hK hi
  have tm:=uve hH ht hL0 SX
  have m2:2*H<=G->spec.ADd*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   have bt:0<=b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=OC hH
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr (.inl hs'))
   .exact .inr (.inr (.inr ⟨hs'.1,upl hH AQT hc hs'.1,ch⟩))
  exact val.main q range bc0 bci so' he' Bzx hz hm' hw' hwr h2r h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>Cp0 hH ht ht0 hL0 SX (mZ hq) lp hq) τρ qn' qh'.1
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
private lemma nzK (f:K[X]) (h:f≠0):KT f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
attribute [local irreducible] uhB ujD LY
theorem STG
  (data:A.AFC B r) (MG Qw tP:K[X]) (tn:tP≠0) (cn:MG≠0) (pn:Qw≠0) (AT3:um0 data MG Qw tP) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J ^ (2 ^ j)) (Zm:B.den=e ^ (2 ^ j))
  (AeR root:EL) (BFC:AeR ^ 4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root ^ (2 ^ (j-4)))
  (hdr:Ou root≠0)
  (hRn:Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:MY.BXH) (range:t.bound ((2^j:ℕ):ℤ))
  (EOa:t≠.sp)
  (FHy:t=.C9e ->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ))
  (LP:FifthJet.ABt.uADh (J.map jK) (e.map jK) root):
  let AEy:ℚ:=Mb R
  let lU:ℚ:=(B.den.natDegree:ℤ)
  let AE7:ℚ:=Mb (udG p q r)
  let mY:ℚ:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
  let AEq:ℚ:=(Mb A.P:ℚ)+(Mb B.next:ℚ)+mY
  let AHD:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let AJi:ℚ:=(D.n1:ℤ)
  let ADw:ℚ:=(D.n3:ℤ)
  ((FkT AEy lU AE7 AEq mY AHD AJi ADw (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) \/
    MY.FEU (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) AEy lU AE7 AEq mY AHD AJi ADw) \/
   MY.uiR .p 16 (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) AEy lU AE7 AEq mY AHD AJi ADw (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) (ukG tP) (ucl.uqW A B)) \/
  MY.G1I (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) AEy lU AE7 AEq mY AHD AJi ADw (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) (ukG tP) (ucl.uqW A B):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Awz:=Axb JL eL P Q
 let log:=Ou root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have BUG:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz=>hdr (by
  rw[hz,<-map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz=>hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,rootPlus⟩:=utr root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (KT (A.WT B))
 let rV:=ext R
 let kV:=ext A.AY2
 let dV:=ext (A.AZE B)
 let yV:=ext (A.AHp B)
 let zV:=ext (KT B.den)
 have AiW:0<H:=by unfold H;positivity
 have EzY:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[<-Polynomial.map_mul,derivative_map]
  exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain ⟨kind,AGx⟩:=ujT D Kw x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx
  have hg:(data.pointNumbers x m).Np=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (KT (A.WT B)))=_
   rw[lB,map_pow,map_pow,Vj x (lift _ (nzK _ Jn)),ucj]
  have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (KT B.den))=_
   rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
  rw[hx,mul_one] at hg
  have nz:(data.pointNumbers x m).Np≠0:=by rw[hg];exact AiW.ne'
  have h0:(data.pointNumbers x m).kU=0:=by
   exact pr.A3N.resolve_left nz
  rw[h0] at he
  exact (mul_eq_zero.mp he.symm).resolve_left AiW.ne'
 have Eds:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[Zm,natDegree_pow,natDegree_map_eq_of_injective hjK,Nat.cast_mul]
 have Dn4:2*2^j+4*B.den.natDegree<=(ACN (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.EOb B bn width j J e lB Zm
  obtain ⟨low,high,ld,_,split⟩:=EOd j hj
  have deg:=A.u0d B j J e lB Zm low high ld split
  rw[deg]
  exact le_max_left _ _
 have Dta:4*B.den.natDegree<=(ACN (C A.eta) B.num B.den).natDegree:=
  (Nat.le_add_left _ _).trans Dn4
 let Y41:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Hm9:0<=Y41:=by clear * - Dta Y41;unfold Y41;omega
 have capsL (i:ℕ):
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ)<=
   8*(B.den.natDegree:ℤ)+Y41:=by
  change 4*H*((AFK i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[Dmb,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (M41 A B j J e lB Zm i Dta)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have FHv:eL.natDegree<=JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective hjK,natDegree_map_eq_of_injective hjK]
  have dg:=(A.uln B bn width).2
  rw[lB,Zm,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2 ^ j)
  clear * - dg
  omega
 let YE:=if H=256/\Y41=512/\(B.den.natDegree:ℤ)=0 then 0 else Y41
 have ye:0<=YE/\YE<=Y41:=by
  clear * - YE Hm9
  unfold YE
  split<;>omega
 have MDL (i:ℕ):
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ)<=
   8*(B.den.natDegree:ℤ)+YE:=by
  have d:=capsL i
  unfold YE
  split
  .next eq=>
   rw[eq.1,eq.2.1,eq.2.2] at d
   rw[eq.1,eq.2.2]
   clear * - d
   omega
  exact d
 obtain ⟨mode,oI,jetNZ,jetCap0,jetLocal,sel,W,Wn,capW0,atW,Bhp,V70,cert70,R2,R2nz,cap20,at2⟩:=
  FifthJet.ABt.uCZw JL eL BUG EzY dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   YE AiW Eds ye.1 MDL FHv LP
 let Wd:=if Ou W=0 then W else Ou W
 let a0:ℤ:=if Ou W=0 then 0 else if H=64 then 2 else 3
 have rate:MY.EYA a0:=by
  unfold a0 MY.EYA
  split_ifs<;>decide
 have pair:a0=0\/(a0=(if H=64 then 2 else 3)/\H*Mb Wd<=H*Mb W-H):=by
  unfold a0 Wd
  by_cases hz:Ou W=0
  .exact .inl (if_pos hz)
  rw[if_neg hz,if_neg hz]
  exact .inr ⟨rfl,by nlinarith only[AiW,ujh W hz]⟩
 have DP0:H*Mb oI<=FifthJet.CyG mode (B.den.natDegree:ℤ)
   ((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear * - mode Y41 ye
  unfold Y41 at ye
  cases mode<;>simp only[FifthJet.CyG]<;>omega
 have ELx:4*H*Mb R2<=3*(8*(B.den.natDegree:ℤ)+
   ((ACN (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear * - Y41 ye
  unfold Y41 at ye
  omega
 let dp:=ext (KT Qw)
 let dc:=ext (KT MG)
 let ds:=ext (KT tP)
 let ADK:=KT (D.gj 2)
 let ON:Finset L:=((((((AAa dp ∪ (AAa (ext ADK) ∪ ((D.gj 2).map jK).roots.toFinset)) ∪ AAa dc) ∪ AAa ds) ∪ (AAa Wd ∪ AAa V70)) ∪ ((AAa W ∪ AAa zV) ∪ (AAa gV ∪ AAa rV))) ∪ (((AAa kV ∪ AAa dV) ∪ (AAa yV ∪ AAa log)) ∪ ((AAa Awz ∪ AAa root) ∪ (uil D ∪ (AAa oI ∪ ui8 D)))))
 have Ccp:AAa ds ⊆ ON:=((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS:Mb ds=(tP.natDegree:ℤ):=by
  unfold ds
  rw[uec _ _ (nzK _ tn),AAJ]
 have CHB:AAa dp ⊆ ON:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have hdP:Mb dp=(Qw.natDegree:ℤ):=by
  unfold dp
  rw[uec _ _ (nzK _ pn),AAJ]
 have CHA:AAa dc ⊆ ON:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC:Mb dc=(MG.natDegree:ℤ):=by
  unfold dc
  rw[uec _ _ (nzK _ cn),AAJ]
 have LL:AAa Wd ⊆ ON:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have K5:AAa V70 ⊆ ON:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have Dny:AAa W ⊆ ON:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have Brm:AAa zV ⊆ ON:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have BYw:AAa gV ⊆ ON:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have Bfc:AAa rV ⊆ ON:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have Bfb:AAa kV ⊆ ON:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have Bfa:AAa dV ⊆ ON:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have Bfd:AAa yV ⊆ ON:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have B4z:AAa log ⊆ ON:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have FH0:AAa Awz ⊆ ON:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have EGm:AAa root ⊆ ON:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have DaY:uil D ⊆ ON:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have EW5:AAa oI ⊆ ON:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have GVB:ui8 D ⊆ ON:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:AAa (ext ADK) ⊆ ON:=by intro x hx;simp[ON,hx]
 let odd (x:L):=ord x (ext ADK)%2
 have Ar7:(∑ x∈ON,odd x)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc ON (by intro x hx;simp[ON,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,ADK]
  rw[ucj];omega
 have Ay7:(∑ x∈ON,ord x (ext ADK))=((D.gj 2).natDegree:ℤ):=by
  rw[yA (ext ADK) ON sa,uec jK ADK (nzK _ D.ucc)]
  exact AAJ _
 have BXJ:∀ x∈ON,
   (sel=.aux ->H=16 ->∀d':MY.Ka,MY.FDb 16 d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) (uhB D MG Qw x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x V70)
     (if 0<ord x gV then ord x yV else 0))/\
   (((sel≠.skip ->∀(p':ℤ) (d':MY.Ka),MY.ubJ p' H ->MY.TE (MY.uj5 sel) p' d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) (uhB D MG Qw x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x W)
     (if 0<ord x gV then ord x yV else 0))/\
   (sel≠.skip ->∀(p':ℤ) (d':MY.Ka) (u73:ℤ),MY.ubJ p' H ->0<=d'.n ->0<=d'.p ->0<=d'.l ->MY.Aub (MY.uj5 sel) p' d' u73 ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) (uhB D MG Qw x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x W)
     (if 0<ord x gV then ord x yV else 0)+u73*ucl.upo A B x))/\
   (sel≠.skip ->∀(p':ℤ) (d':MY.Ka),MY.ubJ p' H ->MY.u9U (MY.uj5 sel) p' d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) ((uhB D MG Qw x:ℤ)+25*max (2*ord x ds-2) 0)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x W)
     (if 0<ord x gV then ord x yV else 0)))/\
   (∀ (t':ℤ) (P':MY.Weight) (Q':ℤ),0<=Q' ->MY.ufo t' H ->(t'= -512 ->(B.den.natDegree:ℤ)=0) ->
    P'.V=0 ->MY.GT5 t' (MY.u8t sel) P' Q' ->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B ->
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Awz - |ord x root|)) (H*ord x oI) (ord x zV) (udQ D x)
    (oM D x) (uem D x) (if 0<ord x gV then ord x yV else 0) (H*ord x W)+Q'*(uhB D MG Qw x:ℤ))/\
   (sel=.WV ->∀ (t':ℤ) (P':MY.Weight) (Q':ℤ),0<=Q' ->MY.ufo t' H ->(t'= -512 ->(B.den.natDegree:ℤ)=0) ->
    P'.V=0 ->MY.GT4 t' a0 (MY.um9 a0) P' Q' ->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B ->
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Awz - |ord x root|)) (H*ord x oI) (ord x zV) (udQ D x)
    (oM D x) (uem D x) (if 0<ord x gV then ord x yV else 0)
     (H*((14-a0)*ord x W+a0*ord x Wd))+Q'*(uhB D MG Qw x:ℤ))/\
   (sel=.skip ->0<=Cqk (ord x kV) (2*ord x dV+ord x yV) (ord x gV-ord x rV)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Awz-|ord x root|)) (udQ D x) (oM D x)):=by
  intro x _
  obtain ⟨kind,AGx⟩:=ujT D Kw x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx
  obtain ⟨_,hδ_eq,hv_eq⟩:=AGx.site_values
  rw[hδ_eq,hv_eq]
  have BbE:=uk9 j J Jn x
  have Brx:=uk9 j e en x
  dsimp only at BbE Brx
  rw[<-lB] at BbE
  rw[<-Zm] at Brx
  have AQT:H∣(data.pointNumbers x m).Np:=
   Int.dvd_iff_emod_eq_zero.mpr BbE.2.1
  have Ab2:H∣(data.pointNumbers x m).kU:=
   Int.dvd_iff_emod_eq_zero.mpr Brx.2.1
  have BLB:uf0 j J x=
    (data.pointNumbers x m).Np-H*((data.pointNumbers x m).Np/H % 2):=by
   change uf0 j J x=
    ord x (ext (KT (A.WT B)))-H*(ord x (ext (KT (A.WT B)))/H % 2)
   have Da4:((2 ^ j:ℕ):ℤ)∣ord x (ext (KT (A.WT B))):=AQT
   dsimp only[H]
   rw[BbE.2.2.1,mul_sub,Int.mul_ediv_cancel' Da4]
  have BYz:=u1K data j level e en Zm AeR root BFC BG0 rn x m pr
  have DzP:=IBt x hPn hQn hcopPQ hWn
  have CMI: -H<=H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=DzP.1;nlinarith only[h1,AiW]
  have CMH:ord x root % 2=0 ->0<=H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=DzP.2 (by rwa [<-hord_root x]);nlinarith only[h2,AiW]
  have CMh: -2<=ord x Awz - |ord x root|:=by
   rw[hord_root x];exact G2j x BUG hPn hQn hcopPQ hRn
  have BBr:(data.pointNumbers x m).Np=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (KT (A.WT B)))=_
   rw[lB,map_pow,map_pow,Vj x (lift _ (nzK _ Jn)),ucj]
  have CL9:(data.pointNumbers x m).Np=0 ->4∣ord x root ->
    0<=ord x Awz - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at BBr
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[BBr,AiW]
    clear * - this
    omega
   rw[hord_root x] at h4b ⊢
   exact (u0Q x BUG hPn hQn hcopPQ hRn h4b).2 hJ0
  have Cim:(data.pointNumbers x m).Np=0 ->ord x root= -1 ->
    -1<=ord x Awz - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at BBr
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[BBr,AiW]
    clear * - this
    omega
   rw[hord_root x] at hb ⊢
   exact IBs x BUG hPn hQn hcopPQ hRn hJ0 hb
  have COj:4∣ord x root -> -1<=ord x Awz - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact (u0Q x BUG hPn hQn hcopPQ hRn h4b).1
  have CRS:(data.pointNumbers x m).Np=H ->0<ord x root ->
    ord x root % 4=1 ->0<=ord x Awz - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at BBr
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[BBr,AiW]
    clear * - this
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact G2k x BUG hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have DgL:FifthJet.Local mode ((data.pointNumbers x m).Np/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x oI):=by
   rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne',Int.mul_ediv_cancel_left _ AiW.ne']
   exact (jetLocal x).1
  have FLa:0<(data.pointNumbers x m).kU ->0<=ord x oI:=by
   intro hx
   apply (jetLocal x).2
   have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (KT B.den))=_
    rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=OC ht
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have Cfx:FifthJet.ABt.uny sel ((data.pointNumbers x m).Np/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne']
   exact (atW x).1
  have Cch:sel=.WV ->(data.pointNumbers x m).Np/H=0 ->
    0<(data.pointNumbers x m).kU ->min 0 (ord x root)<=ord x W:=by
   rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne']
   intro hsel hz0 DFj
   refine (atW x).2 hsel hz0 ?_
   have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (KT B.den))=_
    rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=OC ht
   rw[ht',mul_zero] at he
   exact DFj.ne' he
  have L7:0<(data.pointNumbers x m).Np ->
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
     ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
     (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE) ->
    0<(data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
     (data.pointNumbers x m).ABa ->
    ord x root=0/\∃ ν:ℤ,0<ν/\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
       ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
       (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE))
      ((data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
       (data.pointNumbers x m).ABa)<=H*ν/\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Awz - |ord x root| /\
     (4<=ν ->3<=ord x Awz - |ord x root|)/\
     ord x (root+1)=ν/\ FifthJet.Local mode ((data.pointNumbers x m).Np/H) (ord x root)
      ν ((H*ord x log)/H) (ord x oI)/\
     FifthJet.ABt.uny sel ((data.pointNumbers x m).Np/H) (ord x root) ν (ord x W):=by
   intro CyY hLF hLS
   have hz0:(data.pointNumbers x m).kU=0:=by
    exact pr.A3N.resolve_left CyY.ne'
   obtain ⟨hb0,hνpos,hHν⟩:=
    IDe data j level e en Zm AeR root BFC BG0 rn hr1 x m hz0 hLF hLS
   have D1L:0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast D1L,hHν,?_,?_,?_,?_⟩
   .rw[hord_log x,hb0,abs_zero,sub_zero]
    have UA:=IBu x hWn
    nlinarith only[UA,AiW]
   .rw[hb0,abs_zero,sub_zero]
    have C1M:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<-hord_root x];exact hb0
    exact (u2H x BUG hPn hQn hcopPQ hRn C1M).1 (Nat.succ_le_of_lt D1L)
   .intro hν4
    rw[hb0,abs_zero,sub_zero]
    have C1M:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<-hord_root x];exact hb0
    exact (u2H x BUG hPn hQn hcopPQ hRn C1M).2 (by exact_mod_cast hν4)
   .rw[rootPlus hr1 x hb0] at DgL Cfx
    exact ⟨rootPlus hr1 x hb0,DgL,Cfx⟩
  have A8T:0<(data.pointNumbers x m).Np ->
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
     ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
     (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE) ->
    0<(data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
     (data.pointNumbers x m).ABa ->
    ord x root=0/\∃ ν:ℤ,0<ν/\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
       ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
       (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE))
      ((data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
       (data.pointNumbers x m).ABa)<=H*ν/\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Awz - |ord x root| /\
     (4<=ν ->3<=ord x Awz - |ord x root|)/\
     FifthJet.Local mode ((data.pointNumbers x m).Np/H) (ord x root)
      ν ((H*ord x log)/H) (ord x oI)/\
     FifthJet.ABt.uny sel ((data.pointNumbers x m).Np/H) (ord x root) ν (ord x W):=by
   intro ax bx cx
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,ADd⟩:=L7 ax bx cx
   exact ⟨w,z,wt,jt,yt,xt,uv,ADd⟩
  have one:=Jp2 (D:=D) x
  have BtH:0<=uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm Kw ADn x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp ->(data.pointNumbers x m).kU=0:=
   fun h=>(EOa h).elim
  constructor
  .intro K4 K2 d' valid
   have solo (u:ℤ) (eq:ord x (root+1)=u):
     MY.Info MY.BDr ((data.pointNumbers x m).Np/H) (ord x root)
      u (ord x V70) (data.pointNumbers x m).kU:=by
    obtain ⟨h1,h2,h3⟩:=(cert70 K4).2 x
    rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne',<-eq]
    exact MY.Mth h1 h2 h3
   have basic:MY.Info MY.BDr ((data.pointNumbers x m).Np/H) (ord x root)
      0 (ord x V70) (data.pointNumbers x m).kU:=by
    obtain ⟨h1,h2,h3⟩:=(cert70 K4).2 x
    rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne']
    exact MY.Mth h1.forget (by intros;omega) (by intros;omega)
   have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
   have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
   obtain ⟨hH,YF,_,_⟩:=BhO j level
   have value:=(AT3 x m kind AGx pr).uDMO (S:=ord x V70) pr
    BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
    hH YF AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
    basic Cim
    (by
     intro h1 h2 h3
     obtain ⟨w,z,wt,jt,yt,xt,uv,eq,_⟩:=L7 h1 h2 h3
     exact ⟨w,z,wt,jt,yt,xt,uv,solo z eq⟩)
    (by unfold MY.ubJ;rw[if_neg (by decide)];exact K2) valid
   unfold MY.Ka.AGx at value
   exact value
  constructor
  .constructor
   .constructor
    .intro ks p' d' OA eligible
     have valid:=eligible.2.2.2
     have ne:((MY.uj5 sel):MY.ALz)≠.even:=MY.uj5.ne sel
     rw[ite_eq_right ne] at valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
     have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
     obtain ⟨hH,YF,_,_⟩:=BhO j level
     have value:=(AT3 x m kind AGx pr).utj (m:=(MY.uj5 sel)) (S:=ord x W) pr
      BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
      hH YF AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
      (by rw[MY.uj5.CEB];exact MY.uj5.read ks Cfx.forget Cch) (fun _=>Cim) (fun h=>False.elim (h.elim (MY.uj5.nf sel) (MY.uj5.ng sel)))
      (by
       intro h1 h2 h3
       obtain ⟨w,z,wt,jt,yt,xt,uv,_,AP9⟩:=A8T h1 h2 h3
       exact ⟨w,z,wt,jt,yt,xt,uv,MY.uj5.read ks AP9 Cch⟩)
      OA valid
     unfold MY.Ka.AGx at value
     exact value
    .intro ks p' d' u73 OA hn73 hp73 hl73 valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
     have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
     obtain ⟨hH,YF,_,_⟩:=BhO j level
     have value:=(AT3 x m kind AGx pr).uA33 (m:=(MY.uj5 sel)) (S:=ord x W) pr
      BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
      hH YF AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
      (by rw[MY.uj5.CEB];exact MY.uj5.read ks Cfx.forget Cch) (fun _=>Cim) (fun h=>False.elim (h.elim (MY.uj5.nf sel) (MY.uj5.ng sel)))
      (by
       intro h1 h2 h3
       obtain ⟨w,z,wt,jt,yt,xt,uv,_,AP9⟩:=A8T h1 h2 h3
       exact ⟨w,z,wt,jt,yt,xt,uv,MY.uj5.read ks AP9 Cch⟩)
      (by rw[ucj];omega) (by rw[ucj];omega)
      (by rw[ucj];omega) OA valid
     unfold MY.Ka.AGx at value
     unfold ucl.upo
     rw[hδ_eq,hv_eq]
     exact value
   .intro ks p' d' OA eligible
    have valid:=eligible.2.2.2
    have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
    have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
    obtain ⟨hH,YF,_,_⟩:=BhO j level
    have value:=(AT3 x m kind AGx pr).uA30 (m:=(MY.uj5 sel)) (S:=ord x W) pr
     BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
     hH YF AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
     (by rw[MY.uj5.CEB];exact MY.uj5.read ks Cfx.forget Cch) (fun _=>Cim) (fun h=>False.elim (h.elim (MY.uj5.nf sel) (MY.uj5.ng sel)))
     (by
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,AP9⟩:=A8T h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,MY.uj5.read ks AP9 Cch⟩)
     OA valid
    unfold MY.Ka.AGx at value
    exact value
  constructor
  .intro t' P' Q' qp rg sp vz val plus
   have zv:t'= -512 ->(data.pointNumbers x m).kU=0:=by
    intro h
    exact G2R x B.den (by exact_mod_cast sp h)
   exact (AT3 x m kind AGx pr).yL.uBTt pr j level (ord x root) (H*ord x log)
    (ord x Awz - |ord x root|) (uf0 j J x) t' (uem D x)
    mode (ord x oI) sel (ord x W) P' vz Q' qp val plus (fun eq=>up1 (eq ▸ AGx)) rg BtH one hs zv AQT Ab2 BLB BYz CMI CMH
    CMh CL9 COj CRS Cim DgL.forget FLa Cfx.forget Cch A8T (uhB D MG Qw x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 MG Qw x AGx pr)
    (data.uAV5 p2 q2 r2 MG Qw x AGx pr bn (AT3 x m kind AGx pr).yL)
  constructor
  .intro WV t' P' Q' qp rg sp vz val plus
   have zv:t'= -512 ->(data.pointNumbers x m).kU=0:=by
    intro h
    exact G2R x B.den (by exact_mod_cast sp h)
   have Bme (ν:ℤ) (wn:FifthJet.ABt.uny sel ((data.pointNumbers x m).Np/H)
     (ord x root) ν (ord x W)):
     MY.uzt a0 ((data.pointNumbers x m).Np/H)
      (data.pointNumbers x m).kU (ord x root) ν
      ((14-a0)*ord x W+a0*ord x Wd):=by
    rw[WV] at wn
    refine ⟨ord x W,ord x Wd,rfl,wn,Cch WV,?_,?_,?_⟩
    .unfold Wd
     split
     .exact OD W x
     next nz=>exact ugV x Wn nz
    .intro z
     have dz:Ou W=0:=by
      by_contra nu
      unfold a0 at z
      rw[if_neg nu] at z
      split at z<;>clear * - z<;>omega
     by_contra no
     exact (uq2 x Wn (OC no)).1 dz
    .intro nz hj hb
     have dd:Ou W≠0:=by
      intro eq
      exact nz (by unfold a0;rw[if_pos eq])
     unfold Wd
     rw[if_neg dd]
     rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne'] at hj
     exact Bhp WV x hj hb dd
   refine (AT3 x m kind AGx pr).yL.uBTr pr j level (ord x root) (H*ord x log)
    (ord x Awz - |ord x root|) (uf0 j J x) t' (uem D x)
    (ord x oI) a0 rate ((14-a0)*ord x W+a0*ord x Wd) P' vz Q' qp val plus (fun eq=>up1 (eq ▸ AGx)) rg BtH one hs zv
    (ucl.uy8 data x m pr) AQT Ab2 BLB BYz CMI CMH
    CMh CL9 COj CRS Cim (Bme 0 Cfx.forget) ?_ (uhB D MG Qw x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 MG Qw x AGx pr)
    (data.uAV5 p2 q2 r2 MG Qw x AGx pr bn (AT3 x m kind AGx pr).yL)
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,jj⟩:=A8T a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,Bme z jj⟩
  intro ks
  refine RiU pr j level (ord x root) (H*ord x log)
   (ord x Awz - |ord x root|) (uf0 j J x) (uem D x)
   BtH hs AQT Ab2 BLB BYz CMI CMH CMh CL9 COj ?_ ?_ ?_
  .rw[ks] at Cfx
   exact Cfx.1.2
  .intro eq beq
   have hj:(JL.rootMultiplicity x:ℤ)=1:=by
    rw[BBr] at eq
    exact mul_left_cancel₀ AiW.ne' (eq.trans (mul_one H).symm)
   exact FifthJet.ABt.Fop BUG EzY rn hr1 (at2 ks) hRn x hj (copL x hj) beq
  .intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,_⟩:=A8T a b c
   exact ⟨w,z,wt,jt,yt,xt,uv⟩
 have CG3:=urE D ON GVB
 have BmS:=uo9 D Kw ON DaY
 have CiY:=umP D ON
 have Cxz:=u09 A B j J e Jn en df lB Zm ON
 have FHs:=G3K A B j J e Jn lB Zm root rn hRn ON FH0 EGm
 have FFg:Mb log<= -1:=utG rn hdr
 have DaC:H*Mb log<= -H:=by nlinarith only[FFg,AiW]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have Dmc:
   4*(H*(∑ x∈ON,ord x Awz -∑ x∈ON, |ord x root|))<=
    8*(B.den.natDegree:ℤ)+((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[<-Finset.sum_sub_distrib]
  simpa only [mul_assoc] using FHs
 have hdZ:Mb zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.ASI),AAJ]
 have FlS:
   H*Mb root=4*((B.den.natDegree:ℤ)+Mb kV -
    (2*Mb dV+Mb yV)+(Mb gV-Mb rV)):=by
  have hx:∀ x∈ON,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain ⟨kind,site⟩:=ujT D Kw x
   obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x site
   exact u1K data j level e en Zm AeR root BFC BG0 rn x m pr
  have eq:=Finset.sum_congr (rfl:ON=ON) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,
   yA root ON EGm,yA zV ON Brm,hdZ,
   yA kV ON Bfb,yA dV ON Bfa,
   yA gV ON BYw,yA yV ON Bfd,
   yA rV ON Bfc] using eq
 have H88:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.uln B bn width).2
  rw[lB,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U:ℤ:=Mb A.P+Mb B.next+((ACN (C A.eta) B.num B.den).natDegree:ℤ)
 have heq:H*(Mb root-4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ)))=
   8*(B.den.natDegree:ℤ)+2*Mb (udG p q r)-4*U-4*Mb R:=by
  unfold U
  unfold kV dV yV gV rV at FlS
  linarith only[FlS,H88,Eds,hdK,hdD,hdR,hdY,hdG]
 rw[heq] at capW0
 rw[mul_assoc] at capW0
 let delta:=8*(B.den.natDegree:ℤ)+2*Mb (udG p q r)-4*U-4*Mb R
 have AW3:2*(H*Mb W)<=sel.umu (B.den.natDegree:ℤ) Y41 delta:=by
  refine capW0.trans ?_
  unfold delta
  cases sel<;>simp only[FifthJet.ABt.umu]<;>omega
 have Lw:H∣∑ x∈ON,uf0 j J x:=by
  apply Finset.dvd_sum
  intro x _
  exact dvd_mul_right _ _
 have CXM:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[lB,natDegree_pow] at d
  exact d
 have Ikq:=ucG.Oyc A B j J e Jn en lB Zm CXM ON
 have FKk:4*(B.den.natDegree:ℤ)+2*H<=((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast Dn4
 obtain ⟨mn,dz,dy,dc'⟩:=IDs A B bn width j J e lB Zm ON
 have Aa9:=ucG.usJ A B j J e Jn en lB Zm CXM ON
 have FDh:=ucG.IAq
   (fun f h y=>ucG.uADG.IBZ (algebraMap BF64 _) f h y)
   A B j J e Jn en df lB Zm CXM ON
 have Cjc:(∑x∈ON,(uhB D MG Qw x:ℤ))<=(ujD D MG Qw:ℤ):=by
  exact_mod_cast usT D MG Qw ON
 have GlS:(∑x∈ON,(uhB D MG Qw x:ℤ))+25*(∑x∈ON,max (2*ord x ds-2) 0)<=
    (ujD D MG Qw:ℤ)+(ukG tP:ℤ):=by
  exact add_le_add Cjc (by rw[Finset.mul_sum];exact Jqg tP tn ON)
 let K8:=fun (ks:sel≠.skip)=>MY.Msw (sp:=ucl.uqW A B) GlS (m:=(MY.uj5 sel)) (db:=(MG.natDegree:ℤ)) (dt:=(Qw.natDegree:ℤ))
  (δ:=(tP.natDegree:ℤ)) (R:=Mb R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((uby.Px (D.gj 2)).natDegree:ℤ))) (S:=H*Mb W) Aa9 FDh (by positivity) mn Cxz Dmc dz dy dc'
  (dvd_mul_right _ _) hdK CiY Cjc DaC (by
  have cast:=MY.uj5.MO (y:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)) ks AW3
  unfold delta at cast
  push_cast at cast ⊢
  exact cast) (by
   intro hf
   exact (MY.uj5.nf sel hf).elim) (by
   intro p' d' OA eligible
   have total:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).2.1.1.1 ks p' d' OA eligible)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA W ON Dny,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' u73 OA hn73 hp73 hl73 valid
   have total:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).2.1.1.2 ks p' d' u73 OA hn73 hp73 hl73 valid)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA W ON Dny,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7,ucl.GAl A B ON BYw] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' OA eligible
   have total:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).2.1.2 ks p' d' OA eligible)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA W ON Dny,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total)
 by_cases use76:MY.FEU (MG.natDegree:ℤ) (Qw.natDegree:ℤ) (ujD D MG Qw:ℤ) (tP.natDegree:ℤ) (Mb R) (B.den.natDegree:ℤ)
   (Mb (udG p q r)) U ((ACN (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ)
 .dsimp only
  left;left;right
  unfold U at use76
  push_cast at use76 ⊢
  exact use76
 have paid70 (K4:sel=.aux) (K2:H=16):u7d (Mb R) (B.den.natDegree:ℤ)
   (Mb (udG p q r)) U ((ACN (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ):=by
  have L9:2*(H*Mb V70)<=3*(4*(B.den.natDegree:ℤ)+((ACN (C A.eta) B.num B.den).natDegree:ℤ)):=by
   have hv:=(cert70 K4).1
   rw[mul_assoc] at hv
   clear * - hv ye Y41
   unfold Y41 at ye
   omega
  have K7:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1 K4 K2 _ MY.Sxk)
  simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
   yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
   yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
   yA log ON B4z,yA V70 ON K5,yA dc ON CHA,
   hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
   Ar7,Ay7] at K7
  rw[hdG,hdY,hdR,hdD] at K7
  have Kj:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1 K4 K2 _ MY.Sxl)
  simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
   yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
   yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
   yA log ON B4z,yA V70 ON K5,yA dc ON CHA,
   hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
   Ar7,Ay7] at Kj
  rw[hdG,hdY,hdR,hdD] at Kj
  have K6:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1 K4 K2 _ MY.OwP)
  simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
   yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
   yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
   yA log ON B4z,yA V70 ON K5,yA dc ON CHA,
   hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
   Ar7,Ay7] at K6
  rw[hdG,hdY,hdR,hdD] at K6
  by_cases sm:((ACN (C A.eta) B.num B.den).natDegree:ℤ)<=6550
  .exfalso
   apply use76
   have K9:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1 K4 K2 _ MY.O5n)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA V70 ON K5,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7] at K9
   rw[hdG,hdY,hdR,hdD] at K9
   have L5:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1 K4 K2 _ MY.Ouo)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA V70 ON K5,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7] at L5
   rw[hdG,hdY,hdR,hdD] at L5
   exact MY.Oey (db:=(MG.natDegree:ℤ)) (dt:=(Qw.natDegree:ℤ)) (δ:=(tP.natDegree:ℤ))
    (a:=(((D.gj 2).natDegree:ℤ)-((uby.Px (D.gj 2)).natDegree:ℤ)))
    Cxz hdK CiY (by exact DaC.trans (by rw[K2]))
    L9 Aa9.direct (by rw[K2] at FKk;exact FKk) sm Cjc K6 K9 L5
  have L8:=ucG.ImM A B j J e Jn en lB Zm CXM ON K2
  dsimp only at L8
  have LR:    let y:ℤ:=(ACN (C A.eta) B.num B.den).natDegree
              let w:=ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) ON
              32255<=y \/320*w<=2097152+133*y/\ 6550<=y/\ ((17248<=y/\ 576*w<=2097152+265*y) \/4096*w<=2097152+2131*y):=by
   have x:(2:ℕ)^j=2^4:=by exact_mod_cast (show ((2^j:ℕ):ℤ)=16 from K2)
   have eq:=Nat.pow_right_injective (by decide:2>(1:ℕ)) x
   rw[eq] at lB Zm CXM
   have WW:=ucG.Icb A B J e Jn en lB Zm CXM ON
   clear * - L8 sm WW
   dsimp only at WW ⊢
   omega
  exact MY.Sxm (db:=(MG.natDegree:ℤ)) (dt:=(Qw.natDegree:ℤ)) (δ:=(tP.natDegree:ℤ))
   (a:=(((D.gj 2).natDegree:ℤ)-((uby.Px (D.gj 2)).natDegree:ℤ)))
   Cxz Dmc hdK CiY (by exact DaC.trans (by rw[K2]))
   (by positivity) (by positivity) (by positivity) L9 Aa9.direct LR K7 Kj K6
 have RA:=MY.RiX t sel H (Mb R) (B.den.natDegree:ℤ)
   (Mb (udG p q r)) U ((ACN (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ (MG.natDegree:ℤ) (Qw.natDegree:ℤ) (ujD D MG Qw:ℤ) (by positivity) (by positivity) hdK Cxz DaC Dmc CiY
   AW3 (fun ks=>by
    have AAO:=Finset.sum_le_sum (fun x hx=>(BXJ x hx).2.2.2.2 ks)
    simp only[Cqk,Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
     yA gV ON BYw,yA rV ON Bfc,yA kV ON Bfb,
     yA dV ON Bfa,yA yV ON Bfd,yA log ON B4z,
     BmS] at AAO
    rw[hdG,hdY,hdR,hdD] at AAO
    unfold U
    linarith only[AAO,hdK,Cxz,CiY,DaC,Dmc,AiW])
   range FKk Ikq a0 (H*Mb Wd) pair
   (fun WV a t' P' Q' qp ha rg sp vz val plus=>by
    subst a
    have CdW:=Finset.sum_le_sum (fun x hx=>(BXJ x hx).2.2.2.1 WV t' P' Q' qp rg sp vz val plus)
    simp only[MY.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,<-Finset.mul_sum,
     yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
     yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
     yA oI ON EW5,yA log ON B4z,yA W ON Dny,
     yA Wd ON LL,yA dc ON CHA,hdC,yA dp ON CHB,hdP,CG3,BmS,hdZ] at CdW
    rw[hdG,hdY,hdR,hdD] at CdW
    have hx:H*((14-a0)*Mb W+a0*Mb Wd)=
      (14-a0)*(H*Mb W)+a0*(H*Mb Wd):=by ring
    rw[hx] at CdW
    have Cjc:(∑x∈ON,(uhB D MG Qw x:ℤ))<=(ujD D MG Qw:ℤ):=by
     exact_mod_cast usT D MG Qw ON
    exact CdW.trans (add_le_add_right (mul_le_mul_of_nonneg_left Cjc qp) _))
   (fun t' P' Q' qp rg sp vz val plus=>by
    have CdW:=Finset.sum_le_sum (fun x hx=>(BXJ x hx).2.2.1 t' P' Q' qp rg sp vz val plus)
    simp only[MY.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,<-Finset.mul_sum,
     yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
     yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
     yA oI ON EW5,yA log ON B4z,yA W ON Dny,
     yA dc ON CHA,hdC,yA dp ON CHB,hdP,CG3,BmS,hdZ] at CdW
    rw[hdG,hdY,hdR,hdD] at CdW
    have Cjc:(∑x∈ON,(uhB D MG Qw x:ℤ))<=(ujD D MG Qw:ℤ):=by
     exact_mod_cast usT D MG Qw ON
    exact CdW.trans (add_le_add_right (mul_le_mul_of_nonneg_left Cjc qp) _))
   ((((D.gj 2).natDegree:ℤ)-((uby.Px (D.gj 2)).natDegree:ℤ)):ℚ) (fun hh ks=>by
    have w:=K8 ks
    have heq:min H 2048=16:=by omega
    rw[heq] at w
    constructor
    .intro hsel
     rw[hsel] at w
     have uz8:=paid70 hsel hh
     push_cast at uz8 ⊢
     exact uz8
    .intro hsel
     rw[hsel] at w
     have uz8:=MY.SN6 w.plainB.plain (by positivity) (by positivity) (by positivity)
     push_cast at uz8 ⊢
     exact uz8)
 dsimp only
 rcases RA with src|⟨lo,ks⟩
 .left
  rcases src with BKK|⟨hh,WV⟩
  .left;left;unfold U at BKK;push_cast at BKK ⊢;exact BKK
  right
  have w:=K8 (by rw[WV];intro h;cases h)
  rw[WV] at w
  have heq:min H 2048=16:=by omega
  rw[heq] at w
  unfold U at w
  push_cast at w ⊢
  exact w
 right
 have levels:=(MY.IAz j H rfl lo).1
 right
 refine ⟨(MY.uj5 sel),min H 2048,MY.uj5.ne sel,levels,(fun h=>False.elim (MY.uj5.nf sel h)),(fun h=>False.elim (MY.uj5.ng sel h)),?_⟩
 have BF5:=K8 ks
 unfold U at BF5
 push_cast at BF5 ⊢
 exact ⟨BF5.plainB.plain,fun _=>BF5⟩
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.ube
end UnitAlphaWallHeight6436
end ProofsAlphaWallHeight6436
