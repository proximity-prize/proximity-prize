import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open ubf
lemma ubf.uD0h:Valid45 16 ubL ⟨1043499360,1483606285,727803222,764886300,859292725,135533047,101667410,0,0,0,3080560000,6448000000,3194642842,0,39801855⟩:=by
 constructor
 .intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  have d:=q;rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩;simp only[Weight.localPrice];norm_num[ufo] at range;unfold ubf.Zero45 at cost;clear hsp;have ao:16<=H:=by clear*-range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=u7u d hw gap hn hv3;clear d
  have am:1043499360*(K-r+w)<=1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   linarith
  have aj: -1483606285*(K-r+w)-859292725<=1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   by_cases f:v=1
   .have:=hv3 f
    linarith
   by_cases k:i=1
   .have:=src k
    linarith
   have ai:=show i=0 by omega
   have af:=show v=0 by omega
   linarith
  rcases cost with h|h|h|h|h
  all_goals linarith
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
  have d:=q;rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩;simp only[Weight.localPrice];norm_num[ufo] at range;clear hstep;unfold ubf.Far45 at hY;obtain ⟨va,residual,rG,re⟩:=u0t d b0 bi so evenH hG hw hcase;clear d;have lo:16<=H:=by clear*-range;omega
  have ae:H<=16:=by clear*-range;omega
  rcases hY with hY|hY|hY|hY|hY<;>rcases hcase with h|h
  .first | linarith | omega
  .first | linarith | omega
  .first | linarith | omega
  .have hR:11*H+6*v-6*i+2*b+8*v<=10*r:=by linarith
   have hW:6*w<=4*r+H+6*i-2*b-8*v:=by linarith
   have ah:v+i<= e:=by
    clear*-src sv hi he hv
    by_cases f:v=1
    .have:=sv f;omega
    by_cases k:i=1
    .have:=src k;omega
    omega
   first | linarith | (by_cases p:e=1<;>by_cases k:i=1<;>by_cases f:v=1<;>omega)
  .first | linarith | omega
  .rcases parity with pa|pa|pa<;>first | linarith | omega
  all_goals first | linarith | omega
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have d:=q;rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩;simp only[Weight.localPrice];norm_num[ufo] at range;simp only[Near,ubL] at hN;obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN;obtain ⟨hre,hir,hrv,hw1⟩:=u2X d src hs3 hv3;clear d;have lo:16<=H:=by clear*-range;omega
  have ae:H<=16:=by clear*-range;omega
  have hf:0<=1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   clear*-hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r<=1
   .by_cases rr:r=1
    .have:=hw1 rr
     omega
    omega
   by_cases al:e=1
   .have ge:3<= r:=by omega
    by_cases f:v=1
    .have ak:i=0/\b=0:=by omega
     by_cases an:r=3
     .have wd:w<=0:=by omega
      linarith
     have ag:5<= r:=by omega
     linarith
    have af:v=0:=by omega
    linarith
   have even:e=0:=by omega
   first | linarith | omega
  rcases hG with h|h|h
  .have hd:=hY1 h
   clear hY0 hY1 hhi;rcases hd with u|u|u|u
   .rcases hM with hm|hm<;>first | linarith | omega
   .rcases hM with hm|hm<;>first | linarith | omega
   .have wr:3*w<=2*r+3*i-4*v-b:=by linarith
    have ve:i+v<= e:=by
     have t:=hv3.2;clear*-hi hv he t src
     by_cases h:v=1
     .have:=t h;omega
     by_cases h:i=1
     .have:=src h;omega
     omega
    have rh:H<=2*(r+i):=by
     rcases hM with hm|hm
     .linarith
     .linarith
    have ev:H+2*e<=2*r+4*i:=by
     obtain ⟨l,hl⟩:=hv3.1;clear*-hl hp rh he hi;omega
    linarith
   .linarith
  .have hY:=hY0 (by clear*-h hH;omega)
   clear hY0 hY1;rcases hM with hm|hm<;>by_cases big:4*G-H<M
   .have hh:=hhi big
    first | linarith | omega
   .first | linarith | omega
   .have hh:=hhi big
    first | linarith | omega
   .first | linarith | omega
  .have hY:=hY0 (by clear*-h hH;omega)
   clear hY0 hY1;rcases hM with hm|hm<;>by_cases big:4*G-H<M
   .have hh:=hhi big
    first | linarith | omega
   .first | linarith | omega
   .have hh:=hhi big
    first | linarith | omega
   .first | linarith | omega
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have d:=q;rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩;simp only[Weight.localPrice];norm_num[ufo] at range;simp only[Main,ubL] at hmt ht;have j:16<= H:=by clear*-range;omega
  have g:H<=16:=by clear*-range;omega
  let s:=2*K-w+3*i-4*v-b;let y:=3*r-2*G;obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=u0u d b0 bi so src sv hwr h2r h5 s y rfl rfl;clear d
  have aa:0<=504636*s+474588*a+3702*H-499800*e+247584*v+2354892*i-1436784*b:=by
   clear*-he hi hv b0 bi ie ha va hs0 sy j g
   clear_value s
   by_cases f:v=1
   .have:=va f
    omega
   by_cases k:i=1
   .by_cases bb:b=1<;>omega
   by_cases p:e=1<;>omega
  unfold s at aa
  have ab:0<=-623592*a+504636*y+15432*H-299880*e-1062576*v+2321280*i-1164852*b:=by
   clear*-he hi hv b0 bi ie ha va hy hy3 hy' py j g
   clear_value y
   rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
   .omega
   all_goals
    rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
  unfold y at ab
  have ac:0<=-12060*a+33066*y+5094*H-49980*e-54600*v+295008*i-163518*b:=by
   clear*-he hi hv b0 bi ie ha va hy hy3 hy' py j g
   clear_value y
   by_cases f:v=1
   .have:=va f
    omega
   by_cases k:i=1
   .by_cases bb:b=1<;>omega
   by_cases p:e=1<;>omega
  unfold y at ac;rcases hmc with h|h|h|h
  .obtain u|u|u|u|u|u|u|u:=ht h
   .linarith
   .linarith
   .linarith
   .linarith
   .linarith
   .have ad:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s;clear*-hp hwr h range u;omega
    have x:0<=504636*s+474588*a-55374*H-499800*e+247584*v+2354892*i-1436784*b:=by
     clear*-he hi hv b0 bi ie ha va hs0 ad j g
     clear_value s
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     .omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at x;clear*-he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u;rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
   .have n:(y+32)%3=0:=by clear*-yi h range;omega
    have m:0<=-623592*a+504636*y-11436*H-299880*e-1062576*v+2321280*i-1164852*b:=by
     clear*-he hi hv b0 bi ie ha va hy hy3 hy' py n j g
     clear_value y
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     .omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at m;clear*-he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u;rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
   .rcases h7 h u.1 with h7|h7
    .have n:(y+32)%3=0:=by clear*-yi h range;omega
     have m:0<=-623592*a+504636*y-11436*H-299880*e-1062576*v+2321280*i-1164852*b:=by
      clear*-he hi hv b0 bi ie ha va hy hy3 hy' py n j g
      clear_value y
      rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      .omega
      all_goals
       rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at m;clear*-he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u h7;rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     all_goals first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
    .linarith
  .have o:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   .linarith
   .linarith
   .linarith
  .have o:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   .linarith
   .clear*-he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u o
    rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
   .linarith
  .have o:=hmt (by linarith)
   by_cases lg:G<=5*H
   all_goals linarith
end ProximityPrize.SubmissionBinaryLower.ube
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 2900000
set_option maxRecDepth 5100
variable {K r w e v i a H G c L xT u ρ:ℤ}
lemma uxD (p:Point6435 K r w e v i a H G c L xT)(d:Reserve51 K r w a v i u ρ) :
  0<=u/\u<=1/\u+v<=1/\3*u<=a/\u<=K+i/\2*u<=r+i /\
  v+3*u<=a/\e+u<=r+i:=by
 obtain ⟨_,_,_,_,he,hi,hv,hr,ha,hK,_,hv1,_,hp⟩:=p
 have b:v<=a:=by
  by_cases h:v=1
  .have:=hv1 h;omega
  omega
 rcases d.pole with h|h<;>omega
lemma uAkM (p:Point6435 K r w e v i a H 0 c L xT)(d:Reserve51 K r w a v i u ρ)(f:i=1 -> e=0)(b:v=1 -> e=0/\2<=r/\w<=0/\(w<0 -> 1-w<= K)) :
  e+i<=1/\e+2*u+2*v<=r:=by
 obtain ⟨_,_,_,_,he,hi,hv,hr,_,_,_,_,_,hp⟩:=p
 have ui:e+i<=1:=by
  by_cases h:i=1
  .have:=f h;omega
  omega
 by_cases h:v=1
 .have:=b h
  rcases d.pole with h|h<;>omega
 rcases d.pole with q|q<;>omega
lemma uAkL (d:Reserve51 K r w a v i u ρ)(b:2<=r):
  5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ:=by
 by_cases h:0<8*K-4*w-34-31*i
 .exact d.large h
 have:=d.pos;omega
lemma uBBz (p:Point6435 K r w e v i a H 0 c L xT)(d:Reserve51 K r w a v i u ρ)(f:w<=r+i)(g:4*(K-r+w)=H)(b:64<=H) :
  10*H-60*w-104-155*i<=3*ρ:=by
 have:=p.hv
 by_cases h:0<8*K-4*w-34-31*i
 .have:=d.large h;omega
 have:=d.pos;omega
lemma uC8L (p:Point6435 K r w e v i a H 0 c L xT)(d:Reserve51 K r w a v i u ρ)(g:w<=r+i)(b:e+2*v-i<=r-w)(ui:e+i<=1)(j:4*(K-r+w)=H)(f:H=32) :
  72-72*i<=ρ+20*w/\72-72*i+20*e<=ρ+20*r:=by
 have:=p.hv;have:=p.hi;have:=p.he;have:=p.hr;have:=d.pos
 by_cases h:0<8*K-4*w-34-31*i
 .have:=d.large h;omega
 omega
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open ubf
section
lemma ubf.uD0l:Valid51 32 ubL ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571:=by
 constructor
 .intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
  have g:=q;have j:=paid;obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q paid;rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩;rcases paid with ⟨rp,rf,rb,rl,ru⟩;simp only[Weight.localPrice];norm_num[ufo] at range;have hh:=range;obtain ⟨vre,vrw,vk,vw⟩:=u7u g hw gap hn hv3;obtain ⟨ui,ue⟩:=uAkM g j src hv3;unfold ubf.Zero45 at cost;rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  .linarith only[hc,hi,hv0,hs,bi,rp,vre,vrw,tq,tl,tx,ty,ue]
  .obtain ⟨rf1,rf2⟩:=uC8L g j hw vrw ui tq hh
   linarith only[hh,hc,hL,hX,hi,hv0,bi,hw,vre,vrw,tq,ty,ue,rf1]
  .linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,hw,vre,vrw,tq,ty,ue]
  .linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,hw,vre,vrw,tq,ty,ue]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
  have g:=q;have j:=paid;obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q paid;rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩;rcases paid with ⟨rp,rf,rb,rl,ru⟩;simp only[Weight.localPrice];norm_num[ufo] at range;have hh:=range;obtain ⟨va,re,rG,rh⟩:=u0t g b0 bi so evenH hG hw hcase;have f:i+v<=e:=by clear*-src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have p:=uAkL j (by clear*-hH rh he0;omega)
  unfold ubf.Far45 at hY;rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases hcase with hcase|hcase
  .linarith only[hh,hc,hL,hX,he1a,hi,hK,bi,rp,rf,uu,uv,hG,ty,hcase]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv0,b0,so,rp,hG,va,tq,ty,hcase,va0]
  .linarith only[hh,hc,hL,hX,he1a,hv1a,b0,so,rp,um,uv,hG,tq,ty,hcase]
  .have d:0<=K-2*v+i-15:=by clear*-hcase hh hv1a va hG tq so b0;lia
   linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,rp,hG,va,tq,ty,hcase,va0,d]
  .have l: -9*H<=yT+L:=by clear*-hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hv1a,b0,so,rp,um,uv,hG,ty,hcase,l]
  .have l: -9*H<=yT+L:=by clear*-hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,hv1a,b0,so,rp,uu,re,rh,hcase,va0,l]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uv,hG,hw,tq,ty,hcase]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uv,hG,hw,tq,ty,hcase]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
  have g:=q;have j:=paid;obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q paid;rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩;rcases paid with ⟨rp,rf,rb,rl,ru⟩;simp only[Weight.localPrice];norm_num[ufo] at range;have hh:=range;simp only[Near,ubL] at hN;obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN;obtain ⟨vre,hir,hrv,hw1⟩:=u2X g src hs3 hv3;have f:i+v<=e:=by have o:=hv3.2;clear*-src o hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have k:e+2*v<=K+i:=by clear*-hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  .rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with hcase|hcase
   .linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   .linarith only[hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hL0,hX0,hg,tm,ty,hcase]
   .linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   .linarith only[hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hg,tm,tl,tx,ty,hcase]
   .linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   .linarith only[hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hg,tm,tl,tx,ty,hcase]
   .linarith only[hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,vre,hML,hMX,hg,ty,hcase,k,va0]
   .linarith only[hh,hc,hi,hv0,hs,bi,rp,hkw,vre,hg,tl,tx,ty,k,ue]
  .have ty:=hY0 (by clear*-hH hg;omega)
   rcases hM with hcase|hcase
   .linarith only[hh,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   .linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,k,ue]
  .have ty:=hY0 (by clear*-hH hg;omega)
   rcases hM with hcase|hcase
   .linarith only[hh,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   .linarith only[hh,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,hcase,k,ue]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
  have g:=q;have j:=paid;obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q paid;rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩;rcases paid with ⟨rp,rf,rb,rl,ru⟩;simp only[Weight.localPrice];norm_num[ufo] at range;have hh:=range;simp only[Main,ubL] at hmt ht;obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,f⟩:=u0u g b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl;have va:v<=a:=by clear*-va0 uu;omega
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  .rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   .linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   .linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   .linarith only[hh,hc,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,tq,ty,tl,va0]
   .have d:0<=K-3*v+i-u-18:=by clear*-ua hp hwr src hv1a hv0 hv1 so uv f hg b0 tq um hh he1a hi;lia
    linarith only[hh,hc,hL,hX,he1a,hi,hv0,ha,bi,rp,uu,hwr,hg,tq,ty,d]
   .linarith only[hh,hc,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   .have d:0<=K-4*v+i-u-21:=by clear*-uv hv1 sv hh hg f hi hv1a so ua tq hp hwr b0 he1a;lia
    have h:0<=r+e-2*v-2*u-24:=by clear*-uv ua so hg hp tq b0 hv1 ha f hwr hv1a hv0 hi he1a src um he0 hh;lia
    linarith only[hh,hc,hL,he1a,hi,hv0,bi,rp,uu,hg,tq,ty,tx,d,h]
   .have d:0<=K-2*v+i-27:=by clear*-hh hg hwr h2r hy3 f he1a hi tq hv1;lia
    have h:0<=K+r-e-2*v+3*i-49:=by clear*-ha h2r hp hy3 hwr tq hg hv0 hi he1a he0 hh;lia
    have n:0<=2*w-2*e-20*v+10*i+ρ-92:=by clear*-h5 hv1 tq f h2r hwr hg ha hv1a hy3 hi rf rp he1a he0 hh;lia
    linarith only[hh,hc,hX,he1a,hi,hv0,bi,hy3,hg,tq,ty,tl,va0,d,h,n]
   .rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    .have d:0<=K-2*v+i-35:=by clear*-hv1 h2r hwr he1a hh hi hy3 f hg tq;lia
     have h:0<=r-e+2*i-22:=by clear*-h2r ha hg hwr hp hv0 hi he1a hh hy hy3;lia
     linarith only[hh,hc,hL,hX,he1a,hv0,bi,rf,hy,hy3,hg,tq,ty,va0,d,h]
    .have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  .have ty:=hmt (by clear*-hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   .linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[hh,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   .have d:0<=K-3*v+i-46:=by clear*-uv hp hv1a h2r limit va f hg hy3 hh hv1 uu he1a hwr hi;lia
    have h:0<=K+r+e-5*v+i-2*u-90:=by clear*-bi um b0 h5 hv1 hg ha h2r hp ua hv1a hy3 hv0 hwr f src hi he1a limit he0 uu hh uv hy;lia
    have m:0<=r-w-3*v+i+42:=by clear*-h5 hp hv1 h2r va hy3 f ha hv1a hi he1a hwr hg hh;lia
    linarith only[hh,hL,hX,he1a,hi,hv0,bi,rp,uu,hg,cg,ty,d,h,m]
  .have ty:=hmt (by clear*-hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   .linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   .linarith only[hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  .have ty:=hmt (by clear*-hH hg;omega)
   linarith only[hh,hL,hX,he1a,hi,b0,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
section
lemma ubf.uD0m:Valid51 64 ubL ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745:=by
 constructor
 .intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
  have h:=q;have j:=paid;obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q paid;rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩;rcases paid with ⟨rp,rf,rb,rl,ru⟩;simp only[Weight.localPrice];norm_num[ufo] at range;have hh:=range;obtain ⟨vre,vrw,vk,vw⟩:=u7u h hw gap hn hv3;obtain ⟨ui,ue⟩:=uAkM h j src hv3;unfold ubf.Zero45 at cost;rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  .linarith only[hc,hi,hv0,bi,so,rp,vre,vrw,tq,tl,tx,ty,ue]
  .have p:=uBBz h j hw tq (by clear*-hh;omega)
   have s:179-52*i<=ρ+20*w:=by clear*-hh hi hv0 hv1a p;omega
   linarith only[hh,hc,hL,hX,hv0,bi,ur,hw,vre,vrw,tq,ty,ue,s]
  .linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,ur,vre,vrw,tq,ty,ue]
  .linarith only[hh,hc,hL,hX,hi,hv0,bi,rb,ur,vre,vrw,tq,ty,ue]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
  have h:=q;have j:=paid;obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q paid;rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩;rcases paid with ⟨rp,rf,rb,rl,ru⟩;simp only[Weight.localPrice];norm_num[ufo] at range;have hh:=range;obtain ⟨va,re,rG,rh⟩:=u0t h b0 bi so evenH hG hw hcase;have d:i+v<=e:=by clear*-src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have x:=uAkL j (by clear*-hH rh he0;omega)
  unfold ubf.Far45 at hY;rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases hcase with hcase|hcase
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,hK,bi,rp,rf,uv,hG,ty,hcase]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,ua,hG,tq,ty,hcase]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,d,tq,ty,hcase]
  .have f:0<=r+e-2*v-2*u-72:=by clear*-uv hG he1a ua va hcase src hp so d tq hv0 ha he0 hh hi hv1a b0 um;lia
   have g:0<=r+e-G-2*v-2*u-8:=by clear*-tq hG um so b0 hv1 d ha uv ua hp hv1a hv0 hi he1a src he0 hstep hcase hh;lia
   linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,tq,ty,f,g]
  .have l: -9*H<=yT+L:=by clear*-hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,d,ty,hcase,l]
  .have l: -9*H<=yT+L:=by clear*-hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uu,hG,re,rh,d,hcase,va0,l]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,d,tq,ty,hcase]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,hw,va,rh,d,tq,ty,hcase,va0]
  .linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,d,tq,ty,hcase]
  .linarith only[hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
  have h:=q;have j:=paid;obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q paid;rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩;rcases paid with ⟨rp,rf,rb,rl,ru⟩;simp only[Weight.localPrice];norm_num[ufo] at range;have hh:=range;simp only[Near,ubL] at hN;obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN;obtain ⟨vre,hir,hrv,hw1⟩:=u2X h src hs3 hv3;have d:i+v<=e:=by have t:=hv3.2;clear*-src t hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have k:e+2*v<=K+i:=by clear*-hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  .rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with hcase|hcase
   .linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   .linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hL0,hX0,hg,tm,ty,hcase]
   .linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   .linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
   .linarith only[hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   .linarith only[hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
   .linarith only[hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,hML,hMX,hg,ty,hcase,k,ue,va0]
   .linarith only[hh,hc,hi,hv0,hs,bi,rp,uu,hkw,hg,tl,tx,ty,k,ue]
  .have ty:=hY0 (by clear*-hH hg;omega)
   rcases hM with hcase|hcase
   .linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   .linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,k,ue]
  .have ty:=hY0 (by clear*-hH hg;omega)
   rcases hM with hcase|hcase
   .linarith only[hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   .linarith only[hh,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,hcase,k,ue]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
  have h:=q;have j:=paid;obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q paid;rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩;rcases paid with ⟨rp,rf,rb,rl,ru⟩;simp only[Weight.localPrice];norm_num[ufo] at range;have hh:=range;simp only[Main,ubL] at hmt ht;obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,d⟩:=u0u h b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl;have va:v<=a:=by clear*-va0 uu;omega
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  .rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   .linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   .linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   .linarith only[hh,hc,hX,he1a,hv0,b0,so,rp,hw,hwr,ext,hg,tq,ty,tl,va0]
   .have f:0<=K+r-2*e-v+4*i-3*u-93:=by clear*-hi ua hv0 b0 hwr ext va ha hp tq he1a um so hh hg uu;lia
    linarith only[hh,hc,hL,hX,he1a,hv0,hv1a,so,rp,uu,hwr,ext,hg,tq,ty,f]
   .linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   .have f:0<=K-3*v+i-u-42:=by clear*-hh hi tq hg um hv0 hv1 ua d uv so hp hv1a he1a src b0 hwr;lia
    have g:0<=r+e-2*v-2*u-46:=by clear*-hg d so b0 hp ext ha tq hv0 hi he1a hwr he0 va hh uv um ua;lia
    linarith only[hh,hc,hL,he1a,hi,hv0,b0,rp,hwr,ext,hg,tq,ty,tx,f,g]
   .have f:0<=K-3*v+i-54:=by clear*-hi d hv1 tq va hy3 hg h2r hwr hh he1a;lia
    have g:0<=r+e-2*v-2*u-44:=by clear*-ru hy3 ha hwr d um hv0 ua hi he1a uv h2r he0 va hg hh hp;lia
    linarith only[hh,hc,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,tq,ty,tl,f,g]
   .rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    .have f:0<=K-3*v+i-70:=by clear*-he1a hv1 hh va hwr hy3 h2r hg d tq hi;lia
     have g:0<=r+e-2*v-2*u-44:=by clear*-ru hy3 um ha uv hp ua hv0 hi hwr h2r d va he1a he0 hg hh;lia
     linarith only[hh,hc,hL,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,tq,ty,f,g]
    .have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  .have ty:=hmt (by clear*-hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   .linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[hh,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   .have g:0<=K+r-e-2*v+4*i-b-177:=by clear*-h2r hy3 ha hwr hp bi hv0 limit hi h5 he1a he0 hh hg d;lia
    have m:0<=K+r+e-4*v+2*i-b-2*u-177:=by clear*-hwr hp h2r uv bi hy3 hy um hg ha d h5 hv0 hi he0 ua limit hh;lia
    have n:0<=r-w-2*v+2*i-b+85:=by clear*-hwr hv1 h5 bi hg d hv1a h2r hi hh;lia
    have o:0<=2*r-2*e-24*v+10*i+ρ-178:=by clear*-limit bi h5 b0 h2r ha hwr uv uu hv1a hv1 hg he1a rf he0 hy3 rp hh;lia
    linarith only[hh,hL,hX,he1a,hv0,rp,hwr,hy3,hg,cg,ty,limit,g,m,n,o]
  .have ty:=hmt (by clear*-hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   .linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[hh,hL,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
   .linarith only[hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   .linarith only[hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  .have ty:=hmt (by clear*-hH hg;omega)
   linarith only[hh,hL,hX,he1a,hi,bi,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
section
lemma ubf.uD0n:Valid51 128 ubL ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907:=by
 constructor
 .intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
  have h:=q;have j:=paid;obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q paid;rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩;rcases paid with ⟨rp,rf,rb,rl,ru⟩;simp only[Weight.localPrice];norm_num[ufo] at range;have d:=range;obtain ⟨vre,vrw,vk,vw⟩:=u7u h hw gap hn hv3;obtain ⟨ui,ue⟩:=uAkM h j src hv3;unfold ubf.Zero45 at cost;rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  .linarith only[hc,hi,hv0,bi,so,rp,vre,vrw,tq,tl,tx,ty,ue]
  .have o:=uBBz h j hw tq (by clear*-d;omega)
   have p:392-51*i<=ρ+20*w:=by clear*-d hi hv0 hv1a o;omega
   linarith only[d,hc,hL,hX,hi,hv0,hr,bi,vre,vrw,tq,ty,ue,p]
  .linarith only[d,hc,hL,hX,hv0,hr,bi,rb,vre,vrw,tq,ty,ui,ue]
  .linarith only[d,hc,hL,hX,hv0,hr,bi,rb,vre,vrw,tq,ty,ui,ue]
  .linarith only[d,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
  have h:=q;have j:=paid;obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q paid;rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩;rcases paid with ⟨rp,rf,rb,rl,ru⟩;simp only[Weight.localPrice];norm_num[ufo] at range;have d:=range;obtain ⟨va,re,rG,rh⟩:=u0t h b0 bi so evenH hG hw hcase;have f:i+v<=e:=by clear*-src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have t:=uAkL j (by clear*-hH rh he0;omega)
  unfold ubf.Far45 at hY;rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases hcase with hcase|hcase
  .linarith only[d,hc,hL,hX,he1a,hi,hv1a,hK,bi,so,rp,uv,hG,ty,hcase]
  .linarith only[d,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,ua,hG,tq,ty,hcase]
  .linarith only[d,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,f,tq,ty,hcase]
  .have g:0<=K-2*v+i-u-58:=by clear*-hv1a um hG b0 hp d f ua hv0 uv hcase tq he1a so;lia
   linarith only[d,hc,hL,hX,he1a,hi,hv0,bi,rp,uu,hG,va,tq,ty,hcase,g]
  .have m: -9*H<=yT+L:=by clear*-hH hL tq ty parity;omega
   linarith only[d,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,f,ty,hcase,m]
  .have m: -9*H<=yT+L:=by clear*-hH hL tq ty parity;omega
   linarith only[d,hc,hL,hX,he1a,hi,hv1a,bi,rp,uu,hG,re,rh,hcase,va0,m]
  .linarith only[d,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,f,tq,ty,hcase]
  .linarith only[d,hc,hL,hX,he1a,hi,bi,rp,rf,hw,va,f,tq,ty,hcase,va0]
  .linarith only[d,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,f,tq,ty,hcase]
  .linarith only[d,hc,hL,hX,he1a,hi,bi,rp,rf,uu,hw,f,tq,ty,hcase,va0]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
  have h:=q;have j:=paid;obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q paid;rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩;rcases paid with ⟨rp,rf,rb,rl,ru⟩;simp only[Weight.localPrice];norm_num[ufo] at range;have d:=range;simp only[Near,ubL] at hN;obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN;obtain ⟨vre,hir,hrv,hw1⟩:=u2X h src hs3 hv3;have f:i+v<=e:=by have s:=hv3.2;clear*-src s hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have l:e+2*v<=K+i:=by clear*-hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  .rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with hcase|hcase
   .linarith only[d,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   .linarith only[d,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hL0,hX0,hg,tm,ty,hcase]
   .linarith only[d,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   .linarith only[d,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
   .linarith only[d,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   .linarith only[d,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
   .linarith only[d,hc,he1a,hi,hv0,bi,rp,uu,hkw,hML,hMX,hg,ty,hcase,l,ue,va0]
   .linarith only[d,hc,hi,hv0,hs,bi,rp,uu,hkw,hg,tl,tx,ty,l,ue]
  .have ty:=hY0 (by clear*-hH hg;omega)
   rcases hM with hcase|hcase
   .linarith only[d,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   .linarith only[d,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,l,ue]
  .have ty:=hY0 (by clear*-hH hg;omega)
   rcases hM with hcase|hcase
   .linarith only[d,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   .linarith only[d,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,hcase,l,ue]
 .intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
  have h:=q;have j:=paid;obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q paid;rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩;rcases paid with ⟨rp,rf,rb,rl,ru⟩;simp only[Weight.localPrice];norm_num[ufo] at range;have d:=range;simp only[Main,ubL] at hmt ht;obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,f⟩:=u0u h b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl;have va:v<=a:=by clear*-va0 uu;omega
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  .rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   .linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   .linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   .linarith only[d,hc,hX,he1a,hv0,b0,so,rp,hw,hwr,ext,hg,tq,ty,tl,va0]
   .have g:0<=K-2*v+i-71:=by clear*-tq he1a d f hwr so ext b0 hg;lia
    have k:0<=r-e+2*i-116:=by clear*-hwr ha hp tq hv0 hi b0 uu he1a ext ua hg d so;lia
    linarith only[d,hc,hL,hX,he1a,hv0,bi,so,rp,hwr,hg,tq,ty,va0,g,k]
   .linarith only[d,hc,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   .have g:0<=K-e-v+2*i-u-83:=by clear*-hp ua d um b0 hg tq hv0 he1a hwr so hi;lia
    have k:0<=r-e+2*i-2*u-90:=by clear*-b0 hwr so ha hp hg hv0 tq hi he1a um d ua;lia
    linarith only[d,hc,hL,he1a,hv0,rp,uu,hwr,ext,f,hg,tq,ty,tx,g,k]
   .have g:0<=K-2*v+i-107:=by clear*-tq f he1a hi hwr d hg h2r hv1 hy3;lia
    linarith only[d,hc,hX,he1a,hv1a,ha,bi,rf,ua,hwr,hy3,hg,tq,ty,tl,g]
   .rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    .have g:0<=K-2*v+i-139:=by clear*-f he1a h2r tq hv1 d hy3 hwr hg hi;lia
     linarith only[d,hc,hL,hX,he1a,ha,bi,rf,ua,hwr,hy3,f,hg,tq,ty,g]
    .have ty:=ty0
     linarith only[d,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  .have ty:=hmt (by clear*-hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   .linarith only[d,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[d,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   .have k:0<=r+e-2*v-2*u-172:=by clear*-f ru uv hwr h2r h5 va ha um hp hy3 hg ua hv0 hi he1a he0 d;lia
    have n:0<=r-w-3*v+i+170:=by clear*-hv1 h2r h5 hy3 hv1a hwr hi hp hg he1a f d;lia
    linarith only[d,hL,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,cg,ty,limit,k,n]
  .have ty:=hmt (by clear*-hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   .linarith only[d,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   .linarith only[d,hL,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
   .linarith only[d,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   .linarith only[d,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  .have ty:=hmt (by clear*-hH hg;omega)
   linarith only[d,hL,hX,he1a,hi,bi,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
end ProximityPrize.SubmissionBinaryLower.ube
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open ubf
section
end
end ProximityPrize.SubmissionBinaryLower.ube
end
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 3600000
set_option maxRecDepth 5400
lemma uBU6 (t:Window)(db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ)(j:2*K=degK)(g:4*c<=4*zDen+degY)(k:Λ <= -H)(l:4*xT<=8*zDen+degY)(i:low<=nLow)(a:4*S<=21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))(q:t.bound H)(s:4*zDen+2*H<= degY)(v: ∀ (t':ℤ)(P:Weight)(Q:ℤ),0<= Q->ufo t' H->(t'= -512->zDen=0)->P.V=0->0<= P.A/\0<= P.B/\P.C+4*Q<= P.B ->
   Valid49 t' ubL P Q->0<= P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)(n: ∀ (t':ℤ)(P:Weight)(Q:ℤ),0<= Q->ufo t' H->(t'= -512->zDen=0)->P.V=0->0<= P.A/\0<= P.B/\P.C+4*Q<= P.B ->
   Valid51 t' ubL P Q->0<= P.score (K-2*db-dt) (degU-db-dt-δ) (524288+zDen-degR+db-δ) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*(back+4*δ+8*dt)):
  (H=16 /\ uAYj db dt back δ degR zDen degK degU degY nLow nOne nThree) \/
  (32<=H/\uAYs (min H 2048) db dt back δ degR zDen degK degU degY nLow nOne nThree):=by
 by_cases b:H=16
 .left
  refine ⟨b,?_⟩;have o:=v 16 ⟨1043499360,1483606285,727803222,764886300,859292725,135533047,101667410,0,0,0,3080560000,6448000000,3194642842,0,39801855⟩ 0 (by decide) (by simpa [ufo] using b) (fun h=> by omega) rfl (by decide) uD0h.fee49
  simp only[Weight.score] at o;have d:16<= H:=by clear*-b;omega
  have r:4*zDen+32<= degY:=by linarith only[s,d]
  obtain cut|cut:=le_total (8*zDen+2*degK-4*degU-4*degR) 0
  .rw[max_eq_left cut] at a
   have p:0xb1f15d2149480+2085270080*zDen+2465798898*degY+12322240000*nThree+12778571368*nOne<=2086998720*(degK-4*db-2*dt)+5934425140*(degU-db-dt)+2911212888*(degR-db)+25792000000*nLow:=by
    linarith only[j,g,k,i,o,a,d]
   exact ⟨by exact_mod_cast r,.inl ⟨by exact_mod_cast cut,by exact_mod_cast p⟩⟩
  .rw[max_eq_right cut] at a
   have p:0xb1f15d2149480-1735708000*zDen+2465798898*degY+12322240000*nThree+12778571368*nOne<=3042243240*(degK-4*db-2*dt)+4023936100*(degU-db-dt)+1000723848*(degR-db)+25792000000*nLow:=by
    linarith only[j,g,k,i,o,a,d]
   exact ⟨by exact_mod_cast r,.inr ⟨by exact_mod_cast cut,by exact_mod_cast p⟩⟩
 have h32:32<= H:=by
  clear*-q b
  cases t<;>simp only[Window.bound] at q<;>omega
 right
 refine ⟨h32,?_,?_,?_⟩
 .intro m
  have b:H=32:=by clear*-m;omega
  have e:=n 32 ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571 (by decide) (by simpa [ufo] using b) (fun h=> by omega) rfl (by decide) uD0l
  simp only[Weight.score] at e;have d:32<= H:=by clear*-b;omega
  constructor
  .intro f
   have cut:8*zDen+2*degK-4*degU-4*degR<=0:=by exact_mod_cast f
   rw[max_eq_left cut] at a
   have fee:967160957345536+397070560*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne<=685954954*degK+1954137816*degU+809048932*degR+4000002048*nLow+17890284*back:=by
    linarith only[j,g,k,i,l,e,a,d]
   exact_mod_cast fee
  .intro f
   have cut:0<=8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast f
   rw[max_eq_right cut] at a
   have fee:967160957345536-1221866144*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne<=1090689130*degK+1144669464*degU-419420*degR+4000002048*nLow+17890284*back:=by
    linarith only[j,g,k,i,l,e,a,d]
   exact_mod_cast fee
 .intro m
  have b:H=64:=by clear*-m;omega
  have e:=n 64 ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745 (by decide) (by simpa [ufo] using b) (fun h=> by omega) rfl (by decide) uD0m
  simp only[Weight.score] at e;have d:64<= H:=by clear*-b;omega
  constructor
  .intro f
   have cut:8*zDen+2*degK-4*degU-4*degR<=0:=by exact_mod_cast f
   rw[max_eq_left cut] at a
   have fee:406219801698944+152509744*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne<=282280080*degK+809711860*degU+339679144*degR+2000001024*nLow+7517490*back:=by
    linarith only[j,g,k,i,l,e,a,d]
   exact_mod_cast fee
  .intro f
   have cut:0<=8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast f
   rw[max_eq_right cut] at a
   have fee:406219801698944-528291584*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne<=452480412*degK+469311196*degU-721520*degR+2000001024*nLow+7517490*back:=by
    linarith only[j,g,k,i,l,e,a,d]
   exact_mod_cast fee
 .intro m
  have b:H=128:=by clear*-m;omega
  have e:=n 128 ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907 (by decide) (by simpa [ufo] using b) (fun h=> by omega) rfl (by decide) uD0n
  simp only[Weight.score] at e;have d:128<= H:=by clear*-b;omega
  constructor
  .intro f
   have cut:8*zDen+2*degK-4*degU-4*degR<=0:=by exact_mod_cast f
   rw[max_eq_left cut] at a
   have fee:819739617974784+340692436*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne<=568298260*degK+1614476876*degU+669871868*degR+4000002048*nLow+15067628*back:=by
    linarith only[j,g,k,i,l,e,a,d]
   exact_mod_cast fee
  .intro f
   have cut:0<=8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast f
   rw[max_eq_right cut] at a
   have fee:819739617974784-987934508*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne<=900454996*degK+950163404*degU+5558396*degR+4000002048*nLow+15067628*back:=by
    linarith only[j,g,k,i,l,e,a,d]
   exact_mod_cast fee
lemma uBU7 (t:Window)(H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ)(db dt back:ℤ)(h:0<= db)(i:0<= dt)(l:2*K=degK)(j:4*c<=4*zDen+degY)(m:Λ <= -H)(n:4*xT<=8*zDen+degY)(k:low<=nLow)(e:4*S<=24*(8*zDen+(degY-4*zDen))+8*max 0 (8*zDen+2*degK-4*degU-4*degR))(a:t.bound H)(f:4*zDen+2*H<= degY)(g: ∀ (t':ℤ)(P:Weight)(Q:ℤ),0<= Q->ufo t' H->(t'= -512->zDen=0)->P.V=0 ->
   ValidP50 t' ubM P Q->0<= P.A/\0<= P.B/\P.C+4*Q<= P.B->0<= P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)(d:H=16->uAF4 degR zDen degK degU degY nLow nOne nThree):
  H=16 \/ 32<=H:=by
 have lo:16<=H:=by
  clear*-a
  cases t<;>simp only[Window.bound] at a<;>omega
 by_cases b:H=16
 .exact Or.inl b
 right
 clear*-a b
 cases t<;>simp only[Window.bound] at a<;>omega
