import ProximityPrize.SubmissionBinaryLower.SpRateF73
import ProximityPrize.SubmissionBinaryLower.Extra53
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open MY
theorem MY.uD0h:Iht 16 ubL ⟨1043499360,1483606285,727803222,764886300,859292725,135533047,101667410,0,0,0,3080560000,6448000000,3194642842,0,39801855⟩:=by
 constructor
 .intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp BbF hw O1 hn hv3 cost
  have A9a:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  unfold MY.CRY at cost
  clear hsp
  have zlo:16<=H:=OB range
  obtain ⟨vre,vrw,vk,vw⟩:=u7u A9a hw O1 hn hv3
  clear A9a
  have pos:1043499360*(K-r+w)<=1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   linarith
  have neg: -1483606285*(K-r+w)-859292725<=1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   by_cases vv:v=1
   .have:=hv3 vv
    linarith
   by_cases ii:i=1
   .have:=src ii
    linarith
   have ii0:=show i=0 by omega
   have vv0:=show v=0 by omega
   linarith
  rcases cost with h|h|h|h|h
  all_goals linarith
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz CqY hG A96 hw ATR AE6 hY
  have A9a:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  clear A96
  unfold MY.DoO at hY
  obtain ⟨va,residual,rG,re⟩:=u0t A9a b0 bi so CqY hG hw ATR
  clear A9a
  have lo:16<=H:=OB range
  have hiH:H<=16:=OB range
  rcases hY with hY|hY|hY|hY|hY<;>rcases ATR with h|h
  .first | linarith | omega
  .first | linarith | omega
  .first | linarith | omega
  .have hR:11*H+6*v-6*i+2*b+8*v<=10*r:=by linarith
   have hW:6*w<=4*r+H+6*i-2*b-8*v:=by linarith
   have hvv:v+i<=e:=by
    clear * - src sv hi he hv
    by_cases vv:v=1
    .have:=sv vv;omega
    by_cases ii:i=1
    .have:=src ii;omega
    omega
   first | linarith | (by_cases ee:e=1<;>by_cases ii:i=1<;>by_cases vv:v=1<;>omega)
  .first | linarith | omega
  .rcases AE6 with pa|pa|pa<;>first | linarith | omega
  all_goals first | linarith | omega
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have A9a:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[BHH,ubL] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=u2X A9a src hs3 hv3
  clear A9a
  have lo:16<=H:=OB range
  have hiH:H<=16:=OB range
  have hf:0<=1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r<=1
   .by_cases rr:r=1
    .have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   .have ge:3<=r:=by omega
    by_cases vv:v=1
    .have nop:i=0/\b=0:=by omega
     by_cases sm3:r=3
     .have wd:w<=0:=by omega
      linarith
     have K7:5<=r:=by omega
     linarith
    have vv0:v=0:=by omega
    linarith
   have even:e=0:=by omega
   first | linarith | omega
  rcases hG with h|h|h
  .have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   .rcases hM with hm|hm<;>first | linarith | omega
   .rcases hM with hm|hm<;>first | linarith | omega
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
  .have hY:=hY0 (OC h hH)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases Qm:4*G-H<M
   .have hh:=hhi Qm
    first | linarith | omega
   .first | linarith | omega
   .have hh:=hhi Qm
    first | linarith | omega
   .first | linarith | omega
  .have hY:=hY0 (OC h hH)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases Qm:4*G-H<M
   .have hh:=hhi Qm
    first | linarith | omega
   .first | linarith | omega
   .have hh:=hhi Qm
    first | linarith | omega
   .first | linarith | omega
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have A9a:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Main,ubL] at hmt ht
  have rlo:16<=H:=OB range
  have rhi:H<=16:=OB range
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=u0u A9a b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear A9a
  have GlU:0<=504636*s+474588*a+3702*H-499800*e+247584*v+2354892*i-1436784*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   .have:=va vv
    omega
   by_cases ii:i=1
   .by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at GlU
  have GlV:0<=-623592*a+504636*y+15432*H-299880*e-1062576*v+2321280*i-1164852*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
   .omega
   all_goals
    rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega
  unfold y at GlV
  have GlW:0<=-12060*a+33066*y+5094*H-49980*e-54600*v+295008*i-163518*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   .have:=va vv
    omega
   by_cases ii:i=1
   .by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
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
     omega
    have GX2:0<=504636*s+474588*a-55374*H-499800*e+247584*v+2354892*i-1436784*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 FV4 rlo rhi
     clear_value s
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     .omega
     all_goals
      rcases IvV ha with av|av|av|av|av<;>omega
    unfold s at GX2
    clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u
    rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
   .have Efv:(y+32)%3=0:=OD yi h range
    have FHe:0<=-623592*a+504636*y-11436*H-299880*e-1062576*v+2321280*i-1164852*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py Efv rlo rhi
     clear_value y
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     .omega
     all_goals
      rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at FHe
    clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u
    rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
   .rcases h7 h u.1 with h7|h7
    .have Efv:(y+32)%3=0:=OD yi h range
     have FHe:0<=-623592*a+504636*y-11436*H-299880*e-1062576*v+2321280*i-1164852*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py Efv rlo rhi
      clear_value y
      rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      .omega
      all_goals
       rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at FHe
     clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u h7
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     all_goals first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
    .linarith
  .have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   .linarith
   .linarith
   .linarith
  .have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   .linarith
   .clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u vm
    rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | lia | (rcases CR0 ha with av|av|av|av|av|av|av|av<;>omega)
   .linarith
  .have vm:=hmt (by linarith)
   by_cases lg:G<=5*H
   all_goals linarith
end ProximityPrize.SubmissionBinaryLower.ube
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
set_option maxHeartbeats 2900000
set_option maxRecDepth 5100
variable {K r w e v i a H G c L xT u ρ:ℤ}
theorem uxD (p:AtH K r w e v i a H G c L xT) (d:Dmf K r w a v i u ρ):
  0<=u/\u<=1/\u+v<=1/\3*u<=a/\u<=K+i/\2*u<=r+i/\
  v+3*u<=a/\e+u<=r+i:=by
 obtain ⟨_,_,_,_,he,hi,hv,hr,ha,hK,_,hv1,_,hp⟩:=p
 have va:v<=a:=by
  by_cases h:v=1
  .have:=hv1 h;omega
  omega
 rcases d.Qw with h|h<;>omega
theorem Jqi (p:AtH K r w e v i a H 0 c L xT) (d:Dmf K r w a v i u ρ)
  (src:i=1 ->e=0) (hv3:v=1 ->e=0/\2<=r/\w<=0/\(w<0 ->1-w<=K)):
  e+i<=1/\e+2*u+2*v<=r:=by
 obtain ⟨_,_,_,_,he,hi,hv,hr,_,_,_,_,_,hp⟩:=p
 have ui:e+i<=1:=by
  by_cases h:i=1
  .have:=src h;omega
  omega
 by_cases h:v=1
 .have:=hv3 h
  rcases d.Qw with h|h<;>omega
 rcases d.Qw with q|q<;>omega
theorem Jqh (d:Dmf K r w a v i u ρ) (hr:2<=r):
  5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ:=by
 by_cases h:0<8*K-4*w-34-31*i
 .exact d.ZU h
 have:=d.pos
 omega
theorem M2N (p:AtH K r w e v i a H 0 c L xT) (d:Dmf K r w a v i u ρ)
  (hw:w<=r+i) (tq:4*(K-r+w)=H) (high:64<=H):
  10*H-60*w-104-155*i<=3*ρ:=by
 have:=p.hv
 by_cases h:0<8*K-4*w-34-31*i
 .have:=d.ZU h;omega
 have:=d.pos
 omega
theorem R9m (p:AtH K r w e v i a H 0 c L xT) (d:Dmf K r w a v i u ρ)
  (hw:w<=r+i) (vrw:e+2*v-i<=r-w) (ui:e+i<=1) (tq:4*(K-r+w)=H) (hh:H=32):
  72-72*i<=ρ+20*w/\72-72*i+20*e<=ρ+20*r:=by
 have:=p.hv
 have:=p.hi
 have:=p.he
 have:=p.hr
 have:=d.pos
 by_cases h:0<8*K-4*w-34-31*i
 .have:=d.ZU h;omega
 omega
end ProximityPrize.SubmissionBinaryLower.ube.MY
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open MY
section
theorem MY.uD0l:Eqr 32 ubL ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571:=by
 constructor
 .intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp BbF hw O1 hn hv3 cost u ρ RA
  have A9a:=q
  have pd:=RA
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q RA
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases RA with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  have hh:=range
  obtain ⟨vre,vrw,vk,vw⟩:=u7u A9a hw O1 hn hv3
  obtain ⟨ui,ue⟩:=Jqi A9a pd src hv3
  unfold MY.CRY at cost
  rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  .linarith only[hc,hi,hv0,hs,bi,rp,vre,vrw,tq,tl,tx,ty,ue]
  .obtain ⟨K4,rf2⟩:=R9m A9a pd hw vrw ui tq hh
   linarith only[hh,hc,hL,hX,hi,hv0,bi,hw,vre,vrw,tq,ty,ue,K4]
  .linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,hw,vre,vrw,tq,ty,ue]
  .linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,hw,vre,vrw,tq,ty,ue]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz CqY hG A96 hw ATR AE6 hY u ρ RA
  have A9a:=q
  have pd:=RA
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q RA
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases RA with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  have hh:=range
  obtain ⟨va,re,rG,rh⟩:=u0t A9a b0 bi so CqY hG hw ATR
  have iv:i+v<=e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have K6:=Jqh pd (OD hH rh he0)
  unfold MY.DoO at hY
  rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases ATR with ATR|ATR
  .linarith only[hh,hc,hL,hX,he1a,hi,hK,bi,rp,rf,uu,uv,hG,ty,ATR]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv0,b0,so,rp,hG,va,tq,ty,ATR,va0]
  .linarith only[hh,hc,hL,hX,he1a,hv1a,b0,so,rp,um,uv,hG,tq,ty,ATR]
  .have K2:0<=K-2*v+i-15:=by clear * - ATR hh hv1a va hG tq so b0;lia
   linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,rp,hG,va,tq,ty,ATR,va0,K2]
  .have px: -9*H<=yT+L:=OF hH hL tq ty AE6
   linarith only[hh,hc,hL,hX,he1a,hv1a,b0,so,rp,um,uv,hG,ty,ATR,px]
  .have px: -9*H<=yT+L:=OF hH hL tq ty AE6
   linarith only[hh,hc,hL,hX,he1a,hi,hv1a,b0,so,rp,uu,re,rh,ATR,va0,px]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uv,hG,hw,tq,ty,ATR]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,ATR,va0]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uv,hG,hw,tq,ty,ATR]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,ATR,va0]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ RA
  have A9a:=q
  have pd:=RA
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q RA
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases RA with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  have hh:=range
  simp only[BHH,ubL] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨vre,hir,hrv,hw1⟩:=u2X A9a src hs3 hv3
  have iv:i+v<=e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v<=K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  .rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with ATR|ATR
   .linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,ATR,va0]
   .linarith only[hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hL0,hX0,hg,tm,ty,ATR]
   .linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,ATR,va0]
   .linarith only[hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hg,tm,tl,tx,ty,ATR]
   .linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,ATR,va0]
   .linarith only[hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hg,tm,tl,tx,ty,ATR]
   .linarith only[hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,vre,hML,hMX,hg,ty,ATR,ku,va0]
   .linarith only[hh,hc,hi,hv0,hs,bi,rp,hkw,vre,hg,tl,tx,ty,ku,ue]
  .have ty:=hY0 (OC hH hg)
   rcases hM with ATR|ATR
   .linarith only[hh,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,ATR,va0]
   .linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,ATR,ku,ue]
  .have ty:=hY0 (OC hH hg)
   rcases hM with ATR|ATR
   .linarith only[hh,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,ATR,va0]
   .linarith only[hh,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,ATR,ku,ue]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ RA
  have A9a:=q
  have pd:=RA
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q RA
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases RA with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  have hh:=range
  simp only[Main,ubL] at hmt ht
  obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=u0u A9a b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v<=a:=OC va0 uu
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  .rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   .linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   .linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   .linarith only[hh,hc,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,tq,ty,tl,va0]
   .have K2:0<=K-3*v+i-u-18:=by clear * - ua hp hwr src hv1a hv0 hv1 so uv iv hg b0 tq um hh he1a hi;lia
    linarith only[hh,hc,hL,hX,he1a,hi,hv0,ha,bi,rp,uu,hwr,hg,tq,ty,K2]
   .linarith only[hh,hc,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   .have K2:0<=K-4*v+i-u-21:=by clear * - uv hv1 sv hh hg iv hi hv1a so ua tq hp hwr b0 he1a;lia
    have aux1:0<=r+e-2*v-2*u-24:=by clear * - uv ua so hg hp tq b0 hv1 ha iv hwr hv1a hv0 hi he1a src um he0 hh;lia
    linarith only[hh,hc,hL,he1a,hi,hv0,bi,rp,uu,hg,tq,ty,tx,K2,aux1]
   .have K2:0<=K-2*v+i-27:=by clear * - hh hg hwr h2r hy3 iv he1a hi tq hv1;lia
    have aux1:0<=K+r-e-2*v+3*i-49:=by clear * - ha h2r hp hy3 hwr tq hg hv0 hi he1a he0 hh;lia
    have K5:0<=2*w-2*e-20*v+10*i+ρ-92:=by clear * - h5 hv1 tq iv h2r hwr hg ha hv1a hy3 hi rf rp he1a he0 hh;lia
    linarith only[hh,hc,hX,he1a,hi,hv0,bi,hy3,hg,tq,ty,tl,va0,K2,aux1,K5]
   .rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    .have K2:0<=K-2*v+i-35:=by clear * - hv1 h2r hwr he1a hh hi hy3 iv hg tq;lia
     have aux1:0<=r-e+2*i-22:=by clear * - h2r ha hg hwr hp hv0 hi he1a hh hy hy3;lia
     linarith only[hh,hc,hL,hX,he1a,hv0,bi,rf,hy,hy3,hg,tq,ty,va0,K2,aux1]
    .have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  .have ty:=hmt (OB hg)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   .linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[hh,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   .have K2:0<=K-3*v+i-46:=by clear * - uv hp hv1a h2r limit va iv hg hy3 hh hv1 uu he1a hwr hi;lia
    have aux1:0<=K+r+e-5*v+i-2*u-90:=by clear * - bi um b0 h5 hv1 hg ha h2r hp ua hv1a hy3 hv0 hwr iv src hi he1a limit he0 uu hh uv hy;lia
    have aux2:0<=r-w-3*v+i+42:=by clear * - h5 hp hv1 h2r va hy3 iv ha hv1a hi he1a hwr hg hh;lia
    linarith only[hh,hL,hX,he1a,hi,hv0,bi,rp,uu,hg,cg,ty,K2,aux1,aux2]
  .have ty:=hmt (OC hH hg)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   .linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   .linarith only[hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  .have ty:=hmt (OC hH hg)
   linarith only[hh,hL,hX,he1a,hi,b0,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
section
theorem MY.uD0m:Eqr 64 ubL ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745:=by
 constructor
 .intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp BbF hw O1 hn hv3 cost u ρ RA
  have A9a:=q
  have pd:=RA
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q RA
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases RA with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  have hh:=range
  obtain ⟨vre,vrw,vk,vw⟩:=u7u A9a hw O1 hn hv3
  obtain ⟨ui,ue⟩:=Jqi A9a pd src hv3
  unfold MY.CRY at cost
  rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  .linarith only[hc,hi,hv0,bi,so,rp,vre,vrw,tq,tl,tx,ty,ue]
  .have rf0:=M2N A9a pd hw tq (OB hh)
   have K4:179-52*i<=ρ+20*w:=OF hh hi hv0 hv1a rf0
   linarith only[hh,hc,hL,hX,hv0,bi,ur,hw,vre,vrw,tq,ty,ue,K4]
  .linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,ur,vre,vrw,tq,ty,ue]
  .linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,ur,vre,vrw,tq,ty,ue]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz CqY hG A96 hw ATR AE6 hY u ρ RA
  have A9a:=q
  have pd:=RA
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q RA
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases RA with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  have hh:=range
  obtain ⟨va,re,rG,rh⟩:=u0t A9a b0 bi so CqY hG hw ATR
  have iv:i+v<=e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have K6:=Jqh pd (OD hH rh he0)
  unfold MY.DoO at hY
  rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases ATR with ATR|ATR
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,hK,bi,rp,rf,uv,hG,ty,ATR]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,ua,hG,tq,ty,ATR]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,tq,ty,ATR]
  .have K2:0<=r+e-2*v-2*u-72:=by clear * - uv hG he1a ua va ATR src hp so iv tq hv0 ha he0 hh hi hv1a b0 um;lia
   have aux1:0<=r+e-G-2*v-2*u-8:=by clear * - tq hG um so b0 hv1 iv ha uv ua hp hv1a hv0 hi he1a src he0 A96 ATR hh;lia
   linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,tq,ty,K2,aux1]
  .have px: -9*H<=yT+L:=OF hH hL tq ty AE6
   linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,ty,ATR,px]
  .have px: -9*H<=yT+L:=OF hH hL tq ty AE6
   linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uu,hG,re,rh,iv,ATR,va0,px]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,ATR]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,hw,va,rh,iv,tq,ty,ATR,va0]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,ATR]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,ATR,va0]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ RA
  have A9a:=q
  have pd:=RA
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q RA
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases RA with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  have hh:=range
  simp only[BHH,ubL] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨vre,hir,hrv,hw1⟩:=u2X A9a src hs3 hv3
  have iv:i+v<=e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v<=K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  .rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with ATR|ATR
   .linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,ATR,va0]
   .linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hL0,hX0,hg,tm,ty,ATR]
   .linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,ATR,va0]
   .linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,ATR]
   .linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,ATR,va0]
   .linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,ATR]
   .linarith only[hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,hML,hMX,hg,ty,ATR,ku,ue,va0]
   .linarith only[hh,hc,hi,hv0,hs,bi,rp,uu,hkw,hg,tl,tx,ty,ku,ue]
  .have ty:=hY0 (OC hH hg)
   rcases hM with ATR|ATR
   .linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,ATR,va0]
   .linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,ATR,ku,ue]
  .have ty:=hY0 (OC hH hg)
   rcases hM with ATR|ATR
   .linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,ATR,va0]
   .linarith only[hh,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,ATR,ku,ue]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ RA
  have A9a:=q
  have pd:=RA
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q RA
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases RA with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  have hh:=range
  simp only[Main,ubL] at hmt ht
  obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=u0u A9a b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v<=a:=OC va0 uu
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  .rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   .linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   .linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   .linarith only[hh,hc,hX,he1a,hv0,b0,so,rp,hw,hwr,ext,hg,tq,ty,tl,va0]
   .have K2:0<=K+r-2*e-v+4*i-3*u-93:=by clear * - hi ua hv0 b0 hwr ext va ha hp tq he1a um so hh hg uu;lia
    linarith only[hh,hc,hL,hX,he1a,hv0,hv1a,so,rp,uu,hwr,ext,hg,tq,ty,K2]
   .linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   .have K2:0<=K-3*v+i-u-42:=by clear * - hh hi tq hg um hv0 hv1 ua iv uv so hp hv1a he1a src b0 hwr;lia
    have aux1:0<=r+e-2*v-2*u-46:=by clear * - hg iv so b0 hp ext ha tq hv0 hi he1a hwr he0 va hh uv um ua;lia
    linarith only[hh,hc,hL,he1a,hi,hv0,b0,rp,hwr,ext,hg,tq,ty,tx,K2,aux1]
   .have K2:0<=K-3*v+i-54:=by clear * - hi iv hv1 tq va hy3 hg h2r hwr hh he1a;lia
    have aux1:0<=r+e-2*v-2*u-44:=by clear * - ru hy3 ha hwr iv um hv0 ua hi he1a uv h2r he0 va hg hh hp;lia
    linarith only[hh,hc,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,tq,ty,tl,K2,aux1]
   .rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    .have K2:0<=K-3*v+i-70:=by clear * - he1a hv1 hh va hwr hy3 h2r hg iv tq hi;lia
     have aux1:0<=r+e-2*v-2*u-44:=by clear * - ru hy3 um ha uv hp ua hv0 hi hwr h2r iv va he1a he0 hg hh;lia
     linarith only[hh,hc,hL,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,tq,ty,K2,aux1]
    .have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  .have ty:=hmt (OB hg)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   .linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[hh,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   .have aux1:0<=K+r-e-2*v+4*i-b-177:=by clear * - h2r hy3 ha hwr hp bi hv0 limit hi h5 he1a he0 hh hg iv;lia
    have aux2:0<=K+r+e-4*v+2*i-b-2*u-177:=by clear * - hwr hp h2r uv bi hy3 hy um hg ha iv h5 hv0 hi he0 ua limit hh;lia
    have aux3:0<=r-w-2*v+2*i-b+85:=by clear * - hwr hv1 h5 bi hg iv hv1a h2r hi hh;lia
    have K5:0<=2*r-2*e-24*v+10*i+ρ-178:=by clear * - limit bi h5 b0 h2r ha hwr uv uu hv1a hv1 hg he1a rf he0 hy3 rp hh;lia
    linarith only[hh,hL,hX,he1a,hv0,rp,hwr,hy3,hg,cg,ty,limit,aux1,aux2,aux3,K5]
  .have ty:=hmt (OC hH hg)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   .linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
   .linarith only[hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   .linarith only[hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  .have ty:=hmt (OC hH hg)
   linarith only[hh,hL,hX,he1a,hi,bi,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
section
theorem MY.uD0n:Eqr 128 ubL ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907:=by
 constructor
 .intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp BbF hw O1 hn hv3 cost u ρ RA
  have A9a:=q
  have pd:=RA
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q RA
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases RA with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  have hh:=range
  obtain ⟨vre,vrw,vk,vw⟩:=u7u A9a hw O1 hn hv3
  obtain ⟨ui,ue⟩:=Jqi A9a pd src hv3
  unfold MY.CRY at cost
  rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  .linarith only[hc,hi,hv0,bi,so,rp,vre,vrw,tq,tl,tx,ty,ue]
  .have rf0:=M2N A9a pd hw tq (OB hh)
   have K4:392-51*i<=ρ+20*w:=OF hh hi hv0 hv1a rf0
   linarith only[hh,hc,hL,hX,hi,hv0,hr,bi,vre,vrw,tq,ty,ue,K4]
  .linarith only[hh,hc,hL,hX,hv0,hr,bi,rb,vre,vrw,tq,ty,ui,ue]
  .linarith only[hh,hc,hL,hX,hv0,hr,bi,rb,vre,vrw,tq,ty,ui,ue]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz CqY hG A96 hw ATR AE6 hY u ρ RA
  have A9a:=q
  have pd:=RA
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q RA
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases RA with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  have hh:=range
  obtain ⟨va,re,rG,rh⟩:=u0t A9a b0 bi so CqY hG hw ATR
  have iv:i+v<=e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have K6:=Jqh pd (OD hH rh he0)
  unfold MY.DoO at hY
  rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases ATR with ATR|ATR
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,hK,bi,so,rp,uv,hG,ty,ATR]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,ua,hG,tq,ty,ATR]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,tq,ty,ATR]
  .have K2:0<=K-2*v+i-u-58:=by clear * - hv1a um hG b0 hp hh iv ua hv0 uv ATR tq he1a so;lia
   linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,rp,uu,hG,va,tq,ty,ATR,K2]
  .have px: -9*H<=yT+L:=OF hH hL tq ty AE6
   linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,ty,ATR,px]
  .have px: -9*H<=yT+L:=OF hH hL tq ty AE6
   linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rp,uu,hG,re,rh,ATR,va0,px]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,ATR]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,rf,hw,va,iv,tq,ty,ATR,va0]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,ATR]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,rf,uu,hw,iv,tq,ty,ATR,va0]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ RA
  have A9a:=q
  have pd:=RA
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q RA
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases RA with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  have hh:=range
  simp only[BHH,ubL] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨vre,hir,hrv,hw1⟩:=u2X A9a src hs3 hv3
  have iv:i+v<=e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v<=K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  .rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with ATR|ATR
   .linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,ATR,va0]
   .linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hL0,hX0,hg,tm,ty,ATR]
   .linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,ATR,va0]
   .linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,ATR]
   .linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,ATR,va0]
   .linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,ATR]
   .linarith only[hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,hML,hMX,hg,ty,ATR,ku,ue,va0]
   .linarith only[hh,hc,hi,hv0,hs,bi,rp,uu,hkw,hg,tl,tx,ty,ku,ue]
  .have ty:=hY0 (OC hH hg)
   rcases hM with ATR|ATR
   .linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,ATR,va0]
   .linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,ATR,ku,ue]
  .have ty:=hY0 (OC hH hg)
   rcases hM with ATR|ATR
   .linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,ATR,va0]
   .linarith only[hh,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,ATR,ku,ue]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ RA
  have A9a:=q
  have pd:=RA
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q RA
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases RA with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  have hh:=range
  simp only[Main,ubL] at hmt ht
  obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=u0u A9a b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v<=a:=OC va0 uu
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  .rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   .linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   .linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   .linarith only[hh,hc,hX,he1a,hv0,b0,so,rp,hw,hwr,ext,hg,tq,ty,tl,va0]
   .have K2:0<=K-2*v+i-71:=by clear * - tq he1a hh iv hwr so ext b0 hg;lia
    have aux1:0<=r-e+2*i-116:=by clear * - hwr ha hp tq hv0 hi b0 uu he1a ext ua hg hh so;lia
    linarith only[hh,hc,hL,hX,he1a,hv0,bi,so,rp,hwr,hg,tq,ty,va0,K2,aux1]
   .linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   .have K2:0<=K-e-v+2*i-u-83:=by clear * - hp ua hh um b0 hg tq hv0 he1a hwr so hi;lia
    have aux1:0<=r-e+2*i-2*u-90:=by clear * - b0 hwr so ha hp hg hv0 tq hi he1a um hh ua;lia
    linarith only[hh,hc,hL,he1a,hv0,rp,uu,hwr,ext,iv,hg,tq,ty,tx,K2,aux1]
   .have K2:0<=K-2*v+i-107:=by clear * - tq iv he1a hi hwr hh hg h2r hv1 hy3;lia
    linarith only[hh,hc,hX,he1a,hv1a,ha,bi,rf,ua,hwr,hy3,hg,tq,ty,tl,K2]
   .rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    .have K2:0<=K-2*v+i-139:=by clear * - iv he1a h2r tq hv1 hh hy3 hwr hg hi;lia
     linarith only[hh,hc,hL,hX,he1a,ha,bi,rf,ua,hwr,hy3,iv,hg,tq,ty,K2]
    .have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  .have ty:=hmt (OB hg)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   .linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[hh,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   .have aux1:0<=r+e-2*v-2*u-172:=by clear * - iv ru uv hwr h2r h5 va ha um hp hy3 hg ua hv0 hi he1a he0 hh;lia
    have aux2:0<=r-w-3*v+i+170:=by clear * - hv1 h2r h5 hy3 hv1a hwr hi hp hg he1a iv hh;lia
    linarith only[hh,hL,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,cg,ty,limit,aux1,aux2]
  .have ty:=hmt (OC hH hg)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   .linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
   .linarith only[hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   .linarith only[hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  .have ty:=hmt (OC hH hg)
   linarith only[hh,hL,hX,he1a,hi,bi,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
end ProximityPrize.SubmissionBinaryLower.ube
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open MY
section
end
end ProximityPrize.SubmissionBinaryLower.ube
end
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
set_option maxHeartbeats 3600000
set_option maxRecDepth 5400
theorem RiY (t:BXH)
  (db dt back δ H AEy lU AE7 AEq mY AHD AJi ADw K c Λ xT V low joint S:ℤ)
  (hk:2*K=AE7)
  (hc:4*c<=4*lU+mY)
  (hl:Λ<= -H)
  (hx:4*xT<=8*lU+mY)
  (hi:low<=AHD)
  (BiX:4*S<=21*(8*lU+(mY-4*lU))+12*max 0 (8*lU+2*AE7-4*AEq-4*AEy))
  (range:t.bound H)
  (Dta:4*lU+2*H<=mY)
  (all:∀ (t':ℤ) (P:Weight) (Q:ℤ),0<=Q->ufo t' H->(t'= -512->lU=0)->P.V=0->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B ->
   Fm4 t' ubL P Q->0<=P.score (K-2*db-dt) (AEq-db-dt) (524288+lU-AEy+db) (524288+lU) mY c Λ xT V lU ADw low AJi joint S+Q*back)
  (guard:∀ (t':ℤ) (P:Weight) (Q:ℤ),0<=Q->ufo t' H->(t'= -512->lU=0)->P.V=0->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B ->
   Eqr t' ubL P Q->0<=P.score (K-2*db-dt) (AEq-db-dt-δ) (524288+lU-AEy+db-δ) (524288+lU) mY c Λ xT V lU ADw low AJi joint S+Q*(back+4*δ+8*dt)):
  (H=16/\ MsQ db dt back δ AEy lU AE7 AEq mY AHD AJi ADw) \/
  (32<=H/\MsR (min H 2048) db dt back δ AEy lU AE7 AEq mY AHD AJi ADw):=by
 by_cases hh:H=16
 .left
  refine ⟨hh,?_⟩
  have Eue:=all 16 ⟨1043499360,1483606285,727803222,764886300,859292725,135533047,101667410,0,0,0,3080560000,6448000000,3194642842,0,39801855⟩ 0 (by decide) (by simpa [ufo] using hh) (fun h=>by omega) rfl (by decide) uD0h.fee49
  simp only[Weight.score] at Eue
  have level:16<=H:=OB hh
  have b0:4*lU+32<=mY:=by linarith only[Dta,level]
  obtain MG|MG:=le_total (8*lU+2*AE7-4*AEq-4*AEy) 0
  .rw[max_eq_left MG] at BiX
   have q0:3130403323155584+2085270080*lU+2465798898*mY+12322240000*ADw+12778571368*AJi<=2086998720*(AE7-4*db-2*dt)+5934425140*(AEq-db-dt)+2911212888*(AEy-db)+25792000000*AHD:=by
    linarith only[hk,hc,hl,hi,Eue,BiX,level]
   exact ⟨by exact_mod_cast b0,.inl ⟨by exact_mod_cast MG,by exact_mod_cast q0⟩⟩
  .rw[max_eq_right MG] at BiX
   have q0:3130403323155584-1735708000*lU+2465798898*mY+12322240000*ADw+12778571368*AJi<=3042243240*(AE7-4*db-2*dt)+4023936100*(AEq-db-dt)+1000723848*(AEy-db)+25792000000*AHD:=by
    linarith only[hk,hc,hl,hi,Eue,BiX,level]
   exact ⟨by exact_mod_cast b0,.inr ⟨by exact_mod_cast MG,by exact_mod_cast q0⟩⟩
 have h32:32<=H:=by
  clear * - range hh
  cases t<;>simp only[BXH.bound] at range<;>omega
 right
 refine ⟨h32,?_,?_,?_⟩
 .intro hp
  have hh:H=32:=OB hp
  have K3:=guard 32 ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571 (by decide) (by simpa [ufo] using hh) (fun h=>by omega) rfl (by decide) uD0l
  simp only[Weight.score] at K3
  have level:32<=H:=OB hh
  constructor
  .intro cutQ
   have MG:8*lU+2*AE7-4*AEq-4*AEy<=0:=by exact_mod_cast cutQ
   rw[max_eq_left MG] at BiX
   have MO:967160957345536+397070560*lU+2965391547*mY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*ADw+154057772*AJi<=685954954*AE7+1954137816*AEq+809048932*AEy+4000002048*AHD+17890284*back:=by
    linarith only[hk,hc,hl,hi,hx,K3,BiX,level]
   exact_mod_cast MO
  .intro cutQ
   have MG:0<=8*lU+2*AE7-4*AEq-4*AEy:=by exact_mod_cast cutQ
   rw[max_eq_right MG] at BiX
   have MO:967160957345536-1221866144*lU+2965391547*mY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*ADw+154057772*AJi<=1090689130*AE7+1144669464*AEq-419420*AEy+4000002048*AHD+17890284*back:=by
    linarith only[hk,hc,hl,hi,hx,K3,BiX,level]
   exact_mod_cast MO
 .intro hp
  have hh:H=64:=OB hp
  have K3:=guard 64 ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745 (by decide) (by simpa [ufo] using hh) (fun h=>by omega) rfl (by decide) uD0m
  simp only[Weight.score] at K3
  have level:64<=H:=OB hh
  constructor
  .intro cutQ
   have MG:8*lU+2*AE7-4*AEq-4*AEy<=0:=by exact_mod_cast cutQ
   rw[max_eq_left MG] at BiX
   have MO:406219801698944+152509744*lU+1219448469*mY+2278511324*db+1314132100*dt+439962756*δ+1652782300*ADw+554502292*AJi<=282280080*AE7+809711860*AEq+339679144*AEy+2000001024*AHD+7517490*back:=by
    linarith only[hk,hc,hl,hi,hx,K3,BiX,level]
   exact_mod_cast MO
  .intro cutQ
   have MG:0<=8*lU+2*AE7-4*AEq-4*AEy:=by exact_mod_cast cutQ
   rw[max_eq_right MG] at BiX
   have MO:406219801698944-528291584*lU+1219448469*mY+2278511324*db+1314132100*dt+439962756*δ+1652782300*ADw+554502292*AJi<=452480412*AE7+469311196*AEq-721520*AEy+2000001024*AHD+7517490*back:=by
    linarith only[hk,hc,hl,hi,hx,K3,BiX,level]
   exact_mod_cast MO
 .intro hp
  have hh:H=128:=OB hp
  have K3:=guard 128 ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907 (by decide) (by simpa [ufo] using hh) (fun h=>by omega) rfl (by decide) uD0n
  simp only[Weight.score] at K3
  have level:128<=H:=OB hh
  constructor
  .intro cutQ
   have MG:8*lU+2*AE7-4*AEq-4*AEy<=0:=by exact_mod_cast cutQ
   rw[max_eq_left MG] at BiX
   have MO:819739617974784+340692436*lU+2447370217*mY+4557541784*db+2630532372*dt+884334496*δ+3308613096*ADw+1123731568*AJi<=568298260*AE7+1614476876*AEq+669871868*AEy+4000002048*AHD+15067628*back:=by
    linarith only[hk,hc,hl,hi,hx,K3,BiX,level]
   exact_mod_cast MO
  .intro cutQ
   have MG:0<=8*lU+2*AE7-4*AEq-4*AEy:=by exact_mod_cast cutQ
   rw[max_eq_right MG] at BiX
   have MO:819739617974784-987934508*lU+2447370217*mY+4557541784*db+2630532372*dt+884334496*δ+3308613096*ADw+1123731568*AJi<=900454996*AE7+950163404*AEq+5558396*AEy+4000002048*AHD+15067628*back:=by
    linarith only[hk,hc,hl,hi,hx,K3,BiX,level]
   exact_mod_cast MO
theorem RiZ (t:BXH)
  (H AEy lU AE7 AEq mY AHD AJi ADw K c Λ xT V low joint S:ℤ)
  (db dt back:ℤ) (dbn:0<=db) (dtn:0<=dt)
  (hk:2*K=AE7)
  (hc:4*c<=4*lU+mY)
  (hl:Λ<= -H)
  (hx:4*xT<=8*lU+mY)
  (hi:low<=AHD)
  (BiX:4*S<=24*(8*lU+(mY-4*lU))+8*max 0 (8*lU+2*AE7-4*AEq-4*AEy))
  (range:t.bound H)
  (Dta:4*lU+2*H<=mY)
  (all:∀ (t':ℤ) (P:Weight) (Q:ℤ),0<=Q->ufo t' H->(t'= -512->lU=0)->P.V=0 ->
   GT6 t' ubM P Q->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B->0<=P.score (K-2*db-dt) (AEq-db-dt) (524288+lU-AEy+db) (524288+lU) mY c Λ xT V lU ADw low AJi joint S+Q*back)
  (EWc:H=16->G2W AEy lU AE7 AEq mY AHD AJi ADw):
  H=16 \/32<=H:=by
 have lo:16<=H:=by
  clear * - range
  cases t<;>simp only[BXH.bound] at range<;>omega
 by_cases eq:H=16
 .exact Or.inl eq
 right
 clear * - range eq
 cases t<;>simp only[BXH.bound] at range<;>omega
