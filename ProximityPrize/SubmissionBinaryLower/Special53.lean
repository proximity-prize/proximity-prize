import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
local notation:max "Q1" h:max g:max => (by clear * - h g;omega)
local notation:max "Q2" h:max g:max i:max u:max v:max => (by clear * - h g i u v;omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open jY
lemma jY.meZ:exN 16 ubL ⟨1043499360,1483606285,727803222,764886300,859292725,135533047,101667410,0,0,0,3080560000,6448000000,3194642842,0,39801855⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q d n o P j hz wo wp S wk hn x R
  have g:=q
  rcases q with ⟨hH,V,U,hX,k,m,p,hr,t,hK,hs,wa,W,N⟩
  simp only[Weight.afy]
  norm_num[ufo] at d
  unfold jY.aS9 at R
  clear wo
  have wD:16<=H:=Q0 d
  obtain⟨vre,vrw,vk,vw⟩:=u7u g S wk hn x
  clear g
  have wB:1043499360*(K-r+w)<=1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   linarith
  have wy: -1483606285*(K-r+w)-859292725<=1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   by_cases Q:v=1
   ·have:=x Q
    linarith
   by_cases ii:i=1
   ·have:=j ii
    linarith
   have wx:=show i=0 by omega
   have wq:=show v=0 by omega
   linarith
  rcases R with h|h|h|h|h
  all_goals linarith
 ·intro K r w G e v i a H c L xT yT b z q d n o P j sv hz T hG F S C O E
  have g:=q
  rcases q with ⟨hH,V,U,hX,k,m,p,hr,t,hK,hs,wa,W,N⟩
  simp only[Weight.afy]
  norm_num[ufo] at d
  clear F
  unfold jY.bt7 at E
  obtain⟨va,residual,rG,re⟩:=u0t g n o P T hG S C
  clear g
  have lo:16<=H:=Q0 d
  have wl:H<=16:=Q0 d
  rcases E with E|E|E|E|E<;>rcases C with h|h
  ·first | linarith | omega
  ·first | linarith | omega
  ·first | linarith | omega
  ·have hR:11*H+6*v-6*i+2*b+8*v<=10*r:=by linarith
   have hW:6*w<=4*r+H+6*i-2*b-8*v:=by linarith
   have ww:v+i<=e:=by
    clear*-j sv m k p
    by_cases Q:v=1
    ·have:=sv Q;omega
    by_cases ii:i=1
    ·have:=j ii;omega
    omega
   first | linarith | (by_cases ee:e=1<;>by_cases ii:i=1<;>by_cases Q:v=1<;>omega)
  ·first | linarith | omega
  ·rcases O with pa|pa|pa<;>first | linarith | omega
  all_goals first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q d n o P j hz hG wm wj x wu wv hN
  have g:=q
  rcases q with ⟨hH,V,U,hX,k,m,p,hr,t,hK,hs,wa,W,N⟩
  simp only[Weight.afy]
  norm_num[ufo] at d
  simp only[aqf,ubL] at hN
  obtain⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain⟨hre,hir,hrv,hw1⟩:=u2X g j wj x
  clear g
  have lo:16<=H:=Q0 d
  have wl:H<=16:=Q0 d
  have hf:0<=1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   clear*-wm k m p hr wj n o N hre hrv hw1 j x
   by_cases sm:r<=1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases wA:e=1
   ·have ge:3<=r:=by omega
    by_cases Q:v=1
    ·have wz:i=0/\b=0:=by omega
     by_cases wC:r=3
     ·have wd:w<=0:=by omega
      linarith
     have wt:5<=r:=by omega
     linarith
    have wq:v=0:=by omega
    linarith
   have ws:e=0:=by omega
   first | linarith | omega
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with I|I<;>first | linarith | omega
   ·rcases hM with I|I<;>first | linarith | omega
   ·have wr:3*w<=2*r+3*i-4*v-b:=by linarith
    have ve:i+v<=e:=by
     have vp:=x.2
     clear*-m p k vp j
     by_cases h:v=1
     ·have:=vp h;omega
     by_cases h:i=1
     ·have:=j h;omega
     omega
    have rh:H<=2*(r+i):=by
     rcases hM with I|I
     ·linarith
     ·linarith
    have ev:H+2*e<=2*r+4*i:=by
     obtain⟨l,hl⟩:=x.1
     clear*-hl N rh k m
     omega
    linarith
   ·linarith
  ·have E:=hY0 (Q1 h hH)
   clear hY0 hY1
   rcases hM with I|I<;>by_cases A:4*G-H<M
   ·have hh:=hhi A
    first | linarith | omega
   ·first | linarith | omega
   ·have hh:=hhi A
    first | linarith | omega
   ·first | linarith | omega
  ·have E:=hY0 (Q1 h hH)
   clear hY0 hY1
   rcases hM with I|I<;>by_cases A:4*G-H<M
   ·have hh:=hhi A
    first | linarith | omega
   ·first | linarith | omega
   ·have hh:=hhi A
    first | linarith | omega
   ·first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q d n o P j sv hz wn S D B h5 J wh wi ht h7
  have g:=q
  rcases q with ⟨hH,V,U,hX,k,m,p,hr,t,hK,hs,wa,W,N⟩
  simp only[Weight.afy]
  norm_num[ufo] at d
  simp only[ase,ubL] at J ht
  have wc:16<=H:=Q0 d
  have wb:H<=16:=Q0 d
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=u0u g n o P j sv D B h5 s y rfl rfl
  clear g
  have we:0<=504636*s+474588*a+3702*H-499800*e+247584*v+2354892*i-1436784*b:=by
   clear*-k m p n o ie t va hs0 sy wc wb
   clear_value s
   by_cases Q:v=1
   ·have:=va Q
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at we
  have wf:0<=-623592*a+504636*y+15432*H-299880*e-1062576*v+2321280*i-1164852*b:=by
   clear*-k m p n o ie t va hy hy3 hy' py wc wb
   clear_value y
   rcases uy9 k m p n o ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
   ·omega
   all_goals
    rcases aXt t with f|f|f|f|f|f|f|f<;>omega
  unfold y at wf
  have wg:0<=-12060*a+33066*y+5094*H-49980*e-54600*v+295564*i-163518*b:=by
   clear*-k m p n o ie t va hy hy3 hy' py wc wb
   clear_value y
   by_cases Q:v=1
   ·have:=va Q
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at wg
  rcases wn with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·clear*-k m p n o ie va t U V P S D B h5 N d h u
    rcases uy9 k m p n o ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | lia | (rcases aXt t with f|f|f|f|f|f|f|f<;>omega)
   ·clear*-k m p n o ie va t U V P S D B h5 N d h u
    rcases uy9 k m p n o ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | lia | (rcases aXt t with f|f|f|f|f|f|f|f<;>omega)
   ·rcases h7 h u.1 with h7|h7
    ·clear*-k m p n o ie va t U V P S D B h5 N d h u h7
     rcases uy9 k m p n o ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     all_goals first | lia | (rcases aXt t with f|f|f|f|f|f|f|f<;>omega)
    ·linarith
  ·have vm:=J (by linarith)
   rcases wh h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=J (by linarith)
   rcases wi h.1 with u|u|u
   ·linarith
   ·clear*-k m p n o ie va t U V P S D B h5 N d h u vm
    rcases uy9 k m p n o ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | lia | (rcases aXt t with f|f|f|f|f|f|f|f<;>omega)
   ·linarith
  ·have vm:=J (by linarith)
   by_cases lg:G<=5*H
   all_goals linarith
end ProximityPrize.SubmissionBinaryLower.jZ
end
section
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
set_option maxHeartbeats 2900000
set_option maxRecDepth 5100
variable {K r w e v i a H G c L xT u ρ:ℤ}
lemma uxD(p:ahX K r w e v i a H G c L xT)(d:bsp K r w a v i u ρ):
  0<=u/\u<=1/\u+v<=1/\3*u<=a/\u<=K+i/\2*u<=r+i /\
  v+3*u<=a/\e+u<=r+i:=by
 obtain⟨_,_,_,_,he,hi,hv,hr,ha,hK,_,hv1,_,hp⟩:=p
 have b:v<=a:=by
  by_cases h:v=1
  ·have:=hv1 h;omega
  omega
 rcases d.OY with h|h<;>omega
lemma fuL(p:ahX K r w e v i a H 0 c L xT)(d:bsp K r w a v i u ρ)
  (f:i=1->e=0)(b:v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)):
  e+i<=1/\e+2*u+2*v<=r:=by
 obtain⟨_,_,_,_,he,hi,hv,hr,_,_,_,_,_,hp⟩:=p
 have g:e+i<=1:=by
  by_cases h:i=1
  ·have:=f h;omega
  omega
 by_cases h:v=1
 ·have:=b h
  rcases d.OY with h|h<;>omega
 rcases d.OY with q|q<;>omega
lemma fuK(d:bsp K r w a v i u ρ)(b:2<=r):
  5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ:=by
 by_cases h:0<8*K-4*w-34-31*i
 ·exact d.large h
 have:=d.pos
 omega
lemma hOS(p:ahX K r w e v i a H 0 c L xT)(d:bsp K r w a v i u ρ)
  (f:w<=r+i)(g:4*(K-r+w)=H)(b:64<=H):
  10*H-60*w-104-155*i<=3*ρ:=by
 have:=p.hv
 by_cases h:0<8*K-4*w-34-31*i
 ·have:=d.large h;omega
 have:=d.pos
 omega
lemma lKn(p:ahX K r w e v i a H 0 c L xT)(d:bsp K r w a v i u ρ)
  (g:w<=r+i)(b:e+2*v-i<=r-w)(k:e+i<=1)(j:4*(K-r+w)=H)(f:H=32):
  72-72*i<=ρ+20*w/\72-72*i+20*e<=ρ+20*r:=by
 have:=p.hv
 have:=p.hi
 have:=p.he
 have:=p.hr
 have:=d.pos
 by_cases h:0<8*K-4*w-34-31*i
 ·have:=d.large h;omega
 omega
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
section
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open jY
section
lemma jY.me3:b0W 32 ubL ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q t B J C R hz wu wq F wn hn wc wg u ρ s
  have I:=q
  have pd:=s
  obtain⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q s
  rcases q with ⟨hH,A,D,E,⟨Q,d⟩,p,⟨h,g⟩,hr,U,hK,hs,O,wi,hp⟩
  rcases s with ⟨y,rf,rb,rl,ru⟩
  simp only[Weight.afy]
  norm_num[ufo] at t
  have l:=t
  obtain⟨vre,vrw,vk,vw⟩:=u7u I F wn hn wc
  obtain⟨ui,ue⟩:=fuL I pd R wc
  unfold jY.aS9 at wg
  rcases wg with ⟨o,T,V,j⟩|⟨o,j⟩|⟨o,j⟩|⟨o,j⟩|⟨o,j⟩
  ·linarith only[A,p,h,hs,J,y,vre,vrw,o,T,V,j,ue]
  ·obtain⟨rf1,rf2⟩:=lKn I pd F vrw ui o l
   linarith only[l,A,D,E,p,h,J,F,vre,vrw,o,j,ue,rf1]
  ·linarith only[l,A,D,E,p,h,J,rb,F,vre,vrw,o,j,ue]
  ·linarith only[l,A,D,E,p,h,J,rb,F,vre,vrw,o,j,ue]
  ·linarith only[l,A,D,E,d,p,J,y,uv,uk,vk,vw,o,j]
 ·intro K r w G e v i a H c L xT yT b z q t B J C R sv hz wh hG wp F f wa hY u ρ s
  have I:=q
  have pd:=s
  obtain⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q s
  rcases q with ⟨hH,A,D,E,⟨Q,d⟩,p,⟨h,g⟩,hr,U,hK,hs,O,wi,hp⟩
  rcases s with ⟨y,rf,rb,rl,ru⟩
  simp only[Weight.afy]
  norm_num[ufo] at t
  have l:=t
  obtain⟨va,re,rG,rh⟩:=u0t I B J C wh hG F f
  have iv:i+v<=e:=by clear*-R sv p h g Q;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have wv:=fuK pd (by clear*-hH rh Q;omega)
  unfold jY.bt7 at hY
  rcases hY with ⟨o,j⟩|⟨o,j⟩|⟨o,tu,j⟩|⟨o,tu,j⟩|⟨o,j⟩<;>rcases f with f|f
  ·linarith only[l,A,D,E,d,p,hK,J,y,rf,uu,uv,hG,j,f]
  ·linarith only[l,A,D,E,d,p,h,B,C,y,hG,va,o,j,f,va0]
  ·linarith only[l,A,D,E,d,g,B,C,y,um,uv,hG,o,j,f]
  ·have x:0<=K-2*v+i-15:=by clear*-f l g va hG o C B;lia
   linarith only[l,A,D,E,d,p,h,J,y,hG,va,o,j,f,va0,x]
  ·have px: -9*H<=yT+L:=Q2 hH D o j wa
   linarith only[l,A,D,E,d,g,B,C,y,um,uv,hG,j,f,px]
  ·have px: -9*H<=yT+L:=Q2 hH D o j wa
   linarith only[l,A,D,E,d,p,g,B,C,y,uu,re,rh,f,va0,px]
  ·linarith only[l,A,D,E,d,p,g,J,rf,uv,hG,F,o,j,f]
  ·linarith only[l,A,D,E,d,p,g,J,rf,uu,F,rh,o,j,f,va0]
  ·linarith only[l,A,D,E,d,p,g,J,rf,uv,hG,F,o,j,f]
  ·linarith only[l,A,D,E,d,p,g,J,rf,uu,F,rh,o,j,f,va0]
 ·intro K r w G e v i a H c L xT yT b z q t B J C R hz hG wb S wc wd we hN u ρ s
  have I:=q
  have pd:=s
  obtain⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q s
  rcases q with ⟨hH,A,D,E,⟨Q,d⟩,p,⟨h,g⟩,hr,U,hK,hs,O,wi,hp⟩
  rcases s with ⟨y,rf,rb,rl,ru⟩
  simp only[Weight.afy]
  norm_num[ufo] at t
  have l:=t
  simp only[aqf,ubL] at hN
  obtain⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain⟨vre,hir,hrv,hw1⟩:=u2X I R S wc
  have iv:i+v<=e:=by have vx:=wc.2;clear*-R vx p h g Q;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v<=K+i:=by clear*-wb S hp Q d h p g hrv hr;omega
  rcases hG with m | ⟨m,W⟩ | ⟨m,W⟩
  ·rcases hY1 m with ⟨tm,j⟩|⟨tm,T,V,j⟩|⟨tm,T,V,j⟩|⟨T,V,j⟩<;>rcases hM with f|f
   ·linarith only[l,A,d,p,h,B,C,y,uu,S,wd,we,m,tm,j,f,va0]
   ·linarith only[l,A,d,g,B,C,y,um,uv,S,wd,we,m,tm,j,f]
   ·linarith only[l,A,d,p,h,B,C,y,uu,S,m,tm,T,V,j,f,va0]
   ·linarith only[l,A,d,g,B,C,y,um,uv,S,m,tm,T,V,j,f]
   ·linarith only[l,A,d,p,h,B,C,y,uu,S,m,tm,T,V,j,f,va0]
   ·linarith only[l,A,d,g,B,C,y,um,uv,S,m,tm,T,V,j,f]
   ·linarith only[l,A,d,p,h,J,y,uu,wb,vre,hML,hMX,m,j,f,ku,va0]
   ·linarith only[l,A,p,h,hs,J,y,wb,vre,m,T,V,j,ku,ue]
  ·have j:=hY0 (Q1 hH m)
   rcases hM with f|f
   ·linarith only[l,d,p,h,B,C,y,uu,S,wd,we,hML,m,W,j,f,va0]
   ·linarith only[l,d,p,J,y,uv,uk,wb,hML,hMX,m,W,j,f,ku,ue]
  ·have j:=hY0 (Q1 hH m)
   rcases hM with f|f
   ·linarith only[l,d,p,h,B,C,y,uu,S,wd,we,hML,m,W,j,f,va0]
   ·linarith only[l,d,p,J,y,um,uk,wb,hML,hMX,m,W,j,f,ku,ue]
 ·intro K r w G e v i a H c L xT yT b z q t B J C R sv hz wo F n N h5 wf wl wm ht h7 u ρ s
  have I:=q
  have pd:=s
  obtain⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q s
  rcases q with ⟨hH,A,D,E,⟨Q,d⟩,p,⟨h,g⟩,hr,U,hK,hs,O,wi,hp⟩
  rcases s with ⟨y,rf,rb,rl,ru⟩
  simp only[Weight.afy]
  norm_num[ufo] at t
  have l:=t
  simp only[ase,ubL] at wf ht
  obtain⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=u0u I B J C R sv n N h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v<=a:=Q1 va0 uu
  rcases wo with m|⟨m,W⟩|⟨m,W⟩|⟨m,W,wt⟩
  ·rcases ht m with ⟨o,T,V,j⟩|⟨o,V,j⟩|⟨o,T,j⟩|⟨o,j⟩|⟨o,T,V,j⟩|⟨o,V,j⟩|⟨o,T,j,_⟩|⟨wr,ws⟩
   ·linarith only[o,m,hH,U,C,n,N,F,h,g,B]
   ·linarith only[o,m,hH,U,C,n,N,F,h,g,B]
   ·linarith only[l,A,E,d,h,U,B,C,y,n,ext,m,o,j,T,va0]
   ·have x:0<=K-3*v+i-u-18:=by clear*-ua hp n R g h O C uv iv m B o um l d p;lia
    linarith only[l,A,D,E,d,p,h,U,J,y,uu,n,m,o,j,x]
   ·linarith only[l,A,d,h,U,B,C,y,n,ext,m,o,j,T,V,va0]
   ·have x:0<=K-4*v+i-u-21:=by clear*-uv O sv l m iv p g C ua o hp n B d;lia
    have P:0<=r+e-2*v-2*u-24:=by clear*-uv ua C m hp o B O U iv n g h p d R um Q l;lia
    linarith only[l,A,D,d,p,h,J,y,uu,m,o,j,V,x,P]
   ·have x:0<=K-2*v+i-27:=by clear*-l m n N hy3 iv d p o O;lia
    have P:0<=K+r-e-2*v+3*i-49:=by clear*-U N hp hy3 n o m h p d Q l;lia
    have wk:0<=2*w-2*e-20*v+10*i+ρ-92:=by clear*-h5 O o iv N n m U g hy3 p rf y d Q l;lia
    linarith only[l,A,E,d,p,h,J,hy3,m,o,j,T,va0,x,P,wk]
   ·rcases h7 m wr with ⟨o,j⟩|o
    ·have x:0<=K-2*v+i-35:=by clear*-O N n d l p hy3 iv m o;lia
     have P:0<=r-e+2*i-22:=by clear*-N U m n hp h p d l hy hy3;lia
     linarith only[l,A,D,E,d,h,J,rf,hy,hy3,m,o,j,va0,x,P]
    ·have j:=ws
     linarith only[l,A,D,E,d,p,J,rf,uv,n,N,hy3,m,o,j,va0]
  ·have j:=wf (Q0 m)
   rcases wl m with k|⟨k,T⟩|k
   ·linarith only[l,D,E,d,h,U,B,C,y,n,ext,m,W,j,va0,k]
   ·linarith only[l,E,d,h,U,B,C,y,n,ext,m,W,j,va0,k,T]
   ·have x:0<=K-3*v+i-46:=by clear*-uv hp g N k va iv m hy3 l O uu d n p;lia
    have P:0<=K+r+e-5*v+i-2*u-90:=by clear*-J um B h5 O m U N hp ua g hy3 h n iv R p d k Q uu l uv hy;lia
    have wj:0<=r-w-3*v+i+42:=by clear*-h5 hp O N va hy3 iv U g p d n m l;lia
    linarith only[l,D,E,d,p,h,J,y,uu,m,W,j,x,P,wj]
  ·have j:=wf (Q1 hH m)
   rcases wm m with ⟨_,k|k⟩|⟨k,T,V⟩|k
   ·linarith only[l,D,E,d,h,U,B,C,y,n,ext,m,W,j,va0,k]
   ·linarith only[l,D,E,d,h,U,B,C,y,n,ext,m,W,j,va0,k]
   ·linarith only[l,d,p,B,C,y,n,hy3,ext,m,W,j,va0,k,T,V]
   ·linarith only[l,D,E,d,p,J,rf,uv,n,N,hy3,m,W,j,va0,k]
  ·have j:=wf (Q1 hH m)
   linarith only[l,D,E,d,p,B,C,y,n,hy,hy3,ext,m,W,j,va0]
end
section
lemma jY.me4:b0W 64 ubL ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q t Q x A P hz wx wr hw wp hn wc wg u ρ s
  have N:=q
  have pd:=s
  obtain⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q s
  rcases q with ⟨hH,B,I,J,⟨C,d⟩,o,⟨g,k⟩,hr,F,hK,hs,S,wi,hp⟩
  rcases s with ⟨y,rf,rb,rl,ru⟩
  simp only[Weight.afy]
  norm_num[ufo] at t
  have l:=t
  obtain⟨vre,vrw,vk,vw⟩:=u7u N hw wp hn wc
  obtain⟨ui,ue⟩:=fuL N pd P wc
  unfold jY.aS9 at wg
  rcases wg with ⟨p,R,V,h⟩|⟨p,h⟩|⟨p,h⟩|⟨p,h⟩|⟨p,h⟩
  ·linarith only[B,o,g,x,A,y,vre,vrw,p,R,V,h,ue]
  ·have ws:=hOS N pd hw p (Q0 l)
   have wt:179-52*i<=ρ+20*w:=Q2 l o g k ws
   linarith only[l,B,I,J,g,x,ur,hw,vre,vrw,p,h,ue,wt]
  ·linarith only[l,B,I,J,o,g,x,rb,ur,vre,vrw,p,h,ue]
  ·linarith only[l,B,I,J,o,g,x,rb,ur,vre,vrw,p,h,ue]
  ·linarith only[l,B,I,J,d,o,x,y,uv,uk,vk,vw,p,h]
 ·intro K r w G e v i a H c L xT yT b z q t Q x A P sv hz wh hG wj hw f wb hY u ρ s
  have N:=q
  have pd:=s
  obtain⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q s
  rcases q with ⟨hH,B,I,J,⟨C,d⟩,o,⟨g,k⟩,hr,F,hK,hs,S,wi,hp⟩
  rcases s with ⟨y,rf,rb,rl,ru⟩
  simp only[Weight.afy]
  norm_num[ufo] at t
  have l:=t
  obtain⟨va,re,rG,rh⟩:=u0t N Q x A wh hG hw f
  have T:i+v<=e:=by clear*-P sv o g k C;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have wy:=fuK pd (by clear*-hH rh C;omega)
  unfold jY.bt7 at hY
  rcases hY with ⟨p,h⟩|⟨p,h⟩|⟨p,tu,h⟩|⟨p,tu,h⟩|⟨p,h⟩<;>rcases f with f|f
  ·linarith only[l,B,I,J,d,o,k,hK,x,y,rf,uv,hG,h,f]
  ·linarith only[l,B,I,J,d,o,g,x,A,y,uu,ua,hG,p,h,f]
  ·linarith only[l,B,I,J,d,o,x,A,y,uv,hG,T,p,h,f]
  ·have D:0<=r+e-2*v-2*u-72:=by clear*-uv hG d ua va f P hp A T p g F C l o k Q um;lia
   have E:0<=r+e-G-2*v-2*u-8:=by clear*-p hG um A Q S T F uv ua hp k g o d P C wj f l;lia
   linarith only[l,B,I,J,d,o,g,x,A,y,uu,p,h,D,E]
  ·have px: -9*H<=yT+L:=Q2 hH I p h wb
   linarith only[l,B,I,J,d,o,x,A,y,uv,hG,T,h,f,px]
  ·have px: -9*H<=yT+L:=Q2 hH I p h wb
   linarith only[l,B,I,J,d,o,x,y,uu,hG,re,rh,T,f,va0,px]
  ·linarith only[l,B,I,J,d,o,x,rf,uv,hG,hw,T,p,h,f]
  ·linarith only[l,B,I,J,d,o,x,rf,hw,va,rh,T,p,h,f,va0]
  ·linarith only[l,B,I,J,d,o,x,rf,uv,hG,hw,T,p,h,f]
  ·linarith only[l,B,I,J,d,o,k,x,rf,uu,hw,rh,p,h,f,va0]
 ·intro K r w G e v i a H c L xT yT b z q t Q x A P hz hG U wa wc wd we hN u ρ s
  have N:=q
  have pd:=s
  obtain⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q s
  rcases q with ⟨hH,B,I,J,⟨C,d⟩,o,⟨g,k⟩,hr,F,hK,hs,S,wi,hp⟩
  rcases s with ⟨y,rf,rb,rl,ru⟩
  simp only[Weight.afy]
  norm_num[ufo] at t
  have l:=t
  simp only[aqf,ubL] at hN
  obtain⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain⟨vre,hir,hrv,hw1⟩:=u2X N P wa wc
  have T:i+v<=e:=by have vx:=wc.2;clear*-P vx o g k C;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v<=K+i:=by clear*-U wa hp C d g o k hrv hr;omega
  rcases hG with n | ⟨n,W⟩ | ⟨n,W⟩
  ·rcases hY1 n with ⟨tm,h⟩|⟨tm,R,V,h⟩|⟨tm,R,V,h⟩|⟨R,V,h⟩<;>rcases hM with f|f
   ·linarith only[l,B,d,o,g,x,A,y,uu,wa,wd,we,n,tm,h,f,va0]
   ·linarith only[l,B,d,o,k,x,A,y,uv,U,wd,we,n,tm,h,f]
   ·linarith only[l,B,d,o,g,x,A,y,uu,wa,n,tm,R,V,h,f,va0]
   ·linarith only[l,B,d,o,k,x,A,y,uv,U,n,tm,R,V,h,f]
   ·linarith only[l,B,d,o,g,x,A,y,uu,wa,n,tm,R,V,h,f,va0]
   ·linarith only[l,B,d,o,k,x,A,y,uv,U,n,tm,R,V,h,f]
   ·linarith only[l,B,d,o,g,x,y,uu,U,hML,hMX,n,h,f,ku,ue,va0]
   ·linarith only[l,B,o,g,hs,x,y,uu,U,n,R,V,h,ku,ue]
  ·have h:=hY0 (Q1 hH n)
   rcases hM with f|f
   ·linarith only[l,d,o,g,x,A,y,uu,wa,wd,we,hML,n,W,h,f,va0]
   ·linarith only[l,d,o,x,y,uv,uk,U,hML,hMX,n,W,h,f,ku,ue]
  ·have h:=hY0 (Q1 hH n)
   rcases hM with f|f
   ·linarith only[l,d,o,g,x,A,y,uu,wa,wd,we,hML,n,W,h,f,va0]
   ·linarith only[l,d,o,x,y,um,uk,U,hML,hMX,n,W,h,f,ku,ue]
 ·intro K r w G e v i a H c L xT yT b z q t Q x A P sv hz wq hw m O h5 wf wn wo ht h7 u ρ s
  have N:=q
  have pd:=s
  obtain⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q s
  rcases q with ⟨hH,B,I,J,⟨C,d⟩,o,⟨g,k⟩,hr,F,hK,hs,S,wi,hp⟩
  rcases s with ⟨y,rf,rb,rl,ru⟩
  simp only[Weight.afy]
  norm_num[ufo] at t
  have l:=t
  simp only[ase,ubL] at wf ht
  obtain⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,T⟩:=u0u N Q x A P sv m O h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v<=a:=Q1 va0 uu
  rcases wq with n|⟨n,W⟩|⟨n,W⟩|⟨n,W,ww⟩
  ·rcases ht n with ⟨p,R,V,h⟩|⟨p,V,h⟩|⟨p,R,h⟩|⟨p,h⟩|⟨p,R,V,h⟩|⟨p,V,h⟩|⟨p,R,h,_⟩|⟨wu,wv⟩
   ·linarith only[p,n,hH,F,A,m,O,hw,g,k,Q]
   ·linarith only[p,n,hH,F,A,m,O,hw,g,k,Q]
   ·linarith only[l,B,J,d,g,Q,A,y,hw,m,ext,n,p,h,R,va0]
   ·have D:0<=K+r-2*e-v+4*i-3*u-93:=by clear*-o ua g Q m ext va F hp p d um A l n uu;lia
    linarith only[l,B,I,J,d,g,k,A,y,uu,m,ext,n,p,h,D]
   ·linarith only[l,B,d,o,g,Q,A,y,m,ext,n,p,h,R,V,va0]
   ·have D:0<=K-3*v+i-u-42:=by clear*-l o p n um g S ua T uv A hp k d P Q m;lia
    have E:0<=r+e-2*v-2*u-46:=by clear*-n T A Q hp ext F p g o d m C va l uv um ua;lia
    linarith only[l,B,I,d,o,g,Q,y,m,ext,n,p,h,V,D,E]
   ·have D:0<=K-3*v+i-54:=by clear*-o T S p va hy3 n O m l d;lia
    have E:0<=r+e-2*v-2*u-44:=by clear*-ru hy3 F m T um g ua o d uv O C va n l hp;lia
    linarith only[l,B,J,d,g,F,x,rf,ua,m,n,p,h,R,D,E]
   ·rcases h7 n wu with ⟨p,h⟩|p
    ·have D:0<=K-3*v+i-70:=by clear*-d S l va m hy3 O n T p o;lia
     have E:0<=r+e-2*v-2*u-44:=by clear*-ru hy3 um F uv hp ua g o m O T va d C n l;lia
     linarith only[l,B,I,J,d,g,F,x,rf,ua,m,n,p,h,D,E]
    ·have h:=wv
     linarith only[l,B,I,J,d,o,x,rf,uv,m,O,hy3,n,p,h,va0]
  ·have h:=wf (Q0 n)
   rcases wn n with j|⟨j,R⟩|j
   ·linarith only[l,I,J,d,o,g,Q,A,y,m,ext,n,W,h,va0,j]
   ·linarith only[l,J,d,o,g,Q,A,y,m,ext,n,W,h,va0,j,R]
   ·have E:0<=K+r-e-2*v+4*i-b-177:=by clear*-O hy3 F m hp x g j o h5 d C l n T;lia
    have wk:0<=K+r+e-4*v+2*i-b-2*u-177:=by clear*-m hp O uv x hy3 hy um n F T h5 g o C ua j l;lia
    have wl:0<=r-w-2*v+2*i-b+85:=by clear*-m S h5 x n T k O o l;lia
    have wm:0<=2*r-2*e-24*v+10*i+ρ-178:=by clear*-j x h5 Q O F m uv uu k S n d rf C hy3 y l;lia
    linarith only[l,I,J,d,g,y,m,hy3,n,W,h,j,E,wk,wl,wm]
  ·have h:=wf (Q1 hH n)
   rcases wo n with ⟨_,j|j⟩|⟨j,R,V⟩|j
   ·linarith only[l,I,J,d,o,g,Q,A,y,m,ext,n,W,h,va0,j]
   ·linarith only[l,I,J,d,o,g,Q,A,y,ua,m,ext,n,W,h,j]
   ·linarith only[l,d,o,Q,A,y,m,hy3,ext,n,W,h,va0,j,R,V]
   ·linarith only[l,I,J,d,o,x,rf,uv,m,O,hy3,n,W,h,va0,j]
  ·have h:=wf (Q1 hH n)
   linarith only[l,I,J,d,o,x,A,y,m,hy,hy3,ext,n,W,h,va0]
end
section
lemma jY.me5:b0W 128 ubL ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q t N x A S hz wu wo hw wl hn wb wf u ρ s
  have I:=q
  have pd:=s
  obtain⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q s
  rcases q with ⟨hH,B,D,E,⟨Q,d⟩,p,⟨g,m⟩,hr,ha,hK,hs,wa,wh,hp⟩
  rcases s with ⟨y,rf,rb,rl,ru⟩
  simp only[Weight.afy]
  norm_num[ufo] at t
  have j:=t
  obtain⟨vre,vrw,vk,vw⟩:=u7u I hw wl hn wb
  obtain⟨ui,ue⟩:=fuL I pd S wb
  unfold jY.aS9 at wf
  rcases wf with ⟨o,J,T,h⟩|⟨o,h⟩|⟨o,h⟩|⟨o,h⟩|⟨o,h⟩
  ·linarith only[B,p,g,x,A,y,vre,vrw,o,J,T,h,ue]
  ·have wp:=hOS I pd hw o (Q0 j)
   have wq:392-51*i<=ρ+20*w:=Q2 j p g m wp
   linarith only[j,B,D,E,p,g,hr,x,vre,vrw,o,h,ue,wq]
  ·linarith only[j,B,D,E,g,hr,x,rb,vre,vrw,o,h,ui,ue]
  ·linarith only[j,B,D,E,g,hr,x,rb,vre,vrw,o,h,ui,ue]
  ·linarith only[j,B,D,E,d,p,x,y,uv,uk,vk,vw,o,h]
 ·intro K r w G e v i a H c L xT yT b z q t N x A S sv hz wg hG wn hw f F hY u ρ s
  have I:=q
  have pd:=s
  obtain⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q s
  rcases q with ⟨hH,B,D,E,⟨Q,d⟩,p,⟨g,m⟩,hr,ha,hK,hs,wa,wh,hp⟩
  rcases s with ⟨y,rf,rb,rl,ru⟩
  simp only[Weight.afy]
  norm_num[ufo] at t
  have j:=t
  obtain⟨va,re,rG,rh⟩:=u0t I N x A wg hG hw f
  have V:i+v<=e:=by clear*-S sv p g m Q;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have wv:=fuK pd (by clear*-hH rh Q;omega)
  unfold jY.bt7 at hY
  rcases hY with ⟨o,h⟩|⟨o,h⟩|⟨o,tu,h⟩|⟨o,tu,h⟩|⟨o,h⟩<;>rcases f with f|f
  ·linarith only[j,B,D,E,d,p,m,hK,x,A,y,uv,hG,h,f]
  ·linarith only[j,B,D,E,d,p,g,x,A,y,uu,ua,hG,o,h,f]
  ·linarith only[j,B,D,E,d,p,x,A,y,uv,hG,V,o,h,f]
  ·have C:0<=K-2*v+i-u-58:=by clear*-m um hG N hp j V ua g uv f o d A;lia
   linarith only[j,B,D,E,d,p,g,x,y,uu,hG,va,o,h,f,C]
  ·have px: -9*H<=yT+L:=Q2 hH D o h F
   linarith only[j,B,D,E,d,p,x,A,y,uv,hG,V,h,f,px]
  ·have px: -9*H<=yT+L:=Q2 hH D o h F
   linarith only[j,B,D,E,d,p,m,x,y,uu,hG,re,rh,f,va0,px]
  ·linarith only[j,B,D,E,d,p,x,rf,uv,hG,hw,V,o,h,f]
  ·linarith only[j,B,D,E,d,p,x,y,rf,hw,va,V,o,h,f,va0]
  ·linarith only[j,B,D,E,d,p,x,rf,uv,hG,hw,V,o,h,f]
  ·linarith only[j,B,D,E,d,p,x,y,rf,uu,hw,V,o,h,f,va0]
 ·intro K r w G e v i a H c L xT yT b z q t N x A S hz hG R W wb wc wd hN u ρ s
  have I:=q
  have pd:=s
  obtain⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q s
  rcases q with ⟨hH,B,D,E,⟨Q,d⟩,p,⟨g,m⟩,hr,ha,hK,hs,wa,wh,hp⟩
  rcases s with ⟨y,rf,rb,rl,ru⟩
  simp only[Weight.afy]
  norm_num[ufo] at t
  have j:=t
  simp only[aqf,ubL] at hN
  obtain⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain⟨vre,hir,hrv,hw1⟩:=u2X I S W wb
  have V:i+v<=e:=by have vx:=wb.2;clear*-S vx p g m Q;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v<=K+i:=by clear*-R W hp Q d g p m hrv hr;omega
  rcases hG with l | ⟨l,U⟩ | ⟨l,U⟩
  ·rcases hY1 l with ⟨tm,h⟩|⟨tm,J,T,h⟩|⟨tm,J,T,h⟩|⟨J,T,h⟩<;>rcases hM with f|f
   ·linarith only[j,B,d,p,g,x,A,y,uu,W,wc,wd,l,tm,h,f,va0]
   ·linarith only[j,B,d,p,m,x,A,y,uv,R,wc,wd,l,tm,h,f]
   ·linarith only[j,B,d,p,g,x,A,y,uu,W,l,tm,J,T,h,f,va0]
   ·linarith only[j,B,d,p,m,x,A,y,uv,R,l,tm,J,T,h,f]
   ·linarith only[j,B,d,p,g,x,A,y,uu,W,l,tm,J,T,h,f,va0]
   ·linarith only[j,B,d,p,m,x,A,y,uv,R,l,tm,J,T,h,f]
   ·linarith only[j,B,d,p,g,x,y,uu,R,hML,hMX,l,h,f,ku,ue,va0]
   ·linarith only[j,B,p,g,hs,x,y,uu,R,l,J,T,h,ku,ue]
  ·have h:=hY0 (Q1 hH l)
   rcases hM with f|f
   ·linarith only[j,d,p,g,x,A,y,uu,W,wc,wd,hML,l,U,h,f,va0]
   ·linarith only[j,d,p,x,y,uv,uk,R,hML,hMX,l,U,h,f,ku,ue]
  ·have h:=hY0 (Q1 hH l)
   rcases hM with f|f
   ·linarith only[j,d,p,g,x,A,y,uu,W,wc,wd,hML,l,U,h,f,va0]
   ·linarith only[j,d,p,x,y,um,uk,R,hML,hMX,l,U,h,f,ku,ue]
 ·intro K r w G e v i a H c L xT yT b z q t N x A S sv hz wm hw n O h5 we wj wk ht h7 u ρ s
  have I:=q
  have pd:=s
  obtain⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=uxD q s
  rcases q with ⟨hH,B,D,E,⟨Q,d⟩,p,⟨g,m⟩,hr,ha,hK,hs,wa,wh,hp⟩
  rcases s with ⟨y,rf,rb,rl,ru⟩
  simp only[Weight.afy]
  norm_num[ufo] at t
  have j:=t
  simp only[ase,ubL] at we ht
  obtain⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,V⟩:=u0u I N x A S sv n O h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v<=a:=Q1 va0 uu
  rcases wm with l|⟨l,U⟩|⟨l,U⟩|⟨l,U,wt⟩
  ·rcases ht l with ⟨o,J,T,h⟩|⟨o,T,h⟩|⟨o,J,h⟩|⟨o,h⟩|⟨o,J,T,h⟩|⟨o,T,h⟩|⟨o,J,h,_⟩|⟨wr,ws⟩
   ·linarith only[o,l,hH,ha,A,n,O,hw,g,m,N]
   ·linarith only[o,l,hH,ha,A,n,O,hw,g,m,N]
   ·linarith only[j,B,E,d,g,N,A,y,hw,n,ext,l,o,h,J,va0]
   ·have C:0<=K-2*v+i-71:=by clear*-o d j V n A ext N l;lia
    have P:0<=r-e+2*i-116:=by clear*-n ha hp o g p N uu d ext ua l j A;lia
    linarith only[j,B,D,E,d,g,x,A,y,n,l,o,h,va0,C,P]
   ·linarith only[j,B,d,p,g,N,A,y,n,ext,l,o,h,J,T,va0]
   ·have C:0<=K-e-v+2*i-u-83:=by clear*-hp ua j um N l o g d n A p;lia
    have P:0<=r-e+2*i-2*u-90:=by clear*-N n A ha hp l g o p d um j ua;lia
    linarith only[j,B,D,d,g,y,uu,n,ext,V,l,o,h,T,C,P]
   ·have C:0<=K-2*v+i-107:=by clear*-o V d p n j l O wa hy3;lia
    linarith only[j,B,E,d,m,ha,x,rf,ua,n,hy3,l,o,h,J,C]
   ·rcases h7 l wr with ⟨o,h⟩|o
    ·have C:0<=K-2*v+i-139:=by clear*-V d O o wa j hy3 n l p;lia
     linarith only[j,B,D,E,d,ha,x,rf,ua,n,hy3,V,l,o,h,C]
    ·have h:=ws
     linarith only[j,B,D,E,d,p,x,rf,uv,n,O,hy3,l,o,h,va0]
  ·have h:=we (Q0 l)
   rcases wj l with k|⟨k,J⟩|k
   ·linarith only[j,D,E,d,p,g,N,A,y,n,ext,l,U,h,va0,k]
   ·linarith only[j,E,d,p,g,N,A,y,n,ext,l,U,h,va0,k,J]
   ·have P:0<=r+e-2*v-2*u-172:=by clear*-V ru uv n O h5 va ha um hp hy3 l ua g p d Q j;lia
    have wi:0<=r-w-3*v+i+170:=by clear*-wa O h5 hy3 m n p hp l d V j;lia
    linarith only[j,D,E,d,g,ha,x,rf,ua,n,l,U,h,k,P,wi]
  ·have h:=we (Q1 hH l)
   rcases wk l with ⟨_,k|k⟩|⟨k,J,T⟩|k
   ·linarith only[j,D,E,d,p,g,N,A,y,n,ext,l,U,h,va0,k]
   ·linarith only[j,D,E,d,p,g,N,A,y,ua,n,ext,l,U,h,k]
   ·linarith only[j,d,p,N,A,y,n,hy3,ext,l,U,h,va0,k,J,T]
   ·linarith only[j,D,E,d,p,x,rf,uv,n,O,hy3,l,U,h,va0,k]
  ·have h:=we (Q1 hH l)
   linarith only[j,D,E,d,p,x,A,y,n,hy,hy3,ext,l,U,h,va0]
end
end ProximityPrize.SubmissionBinaryLower.jZ
end
section
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open jY
section
end
end ProximityPrize.SubmissionBinaryLower.jZ
end
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
set_option maxHeartbeats 3600000
set_option maxRecDepth 5400
lemma lh1(t:asN)
  (db dt back δ H d a f e g p m b K c Λ O V E v S:ℤ)
  (z:2*K=f)
  (x:4*c<=4*a+g)
  (D:Λ <=-H)
  (G:4*O<=8*a+g)
  (y:E<=p)
  (k:4*S<=21*(8*a+(g-4*a))+12*max 0 (8*a+2*f-4*e-4*d))
  (w:t.bound H)
  (J:4*a+2*H<=g)
  (L: ∀ (t':ℤ)(P:Weight)(Q:ℤ),0<=Q->ufo t' H->(t'= -512->a=0)->P.V=0->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B ->
   cvq t' ubL P Q->0<=P.score (K-2*db-dt) (e-db-dt) (524288+a-d+db) (524288+a) g c Λ O V a b E m v S+Q*back)
  (r: ∀ (t':ℤ)(P:Weight)(Q:ℤ),0<=Q->ufo t' H->(t'= -512->a=0)->P.V=0->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B ->
   b0W t' ubL P Q->0<=P.score (K-2*db-dt) (e-db-dt-δ) (524288+a-d+db-δ) (524288+a) g c Λ O V a b E m v S+Q*(back+4*δ+8*dt)):
  (H=16/\hCN db dt back δ d a f e g p m b) \/
  (32<=H/\hCR (min H 2048) db dt back δ d a f e g p m b):=by
 by_cases u:H=16
 ·left
  refine⟨u,?_⟩
  have s:=L 16 ⟨1043499360,1483606285,727803222,764886300,859292725,135533047,101667410,0,0,0,3080560000,6448000000,3194642842,0,39801855⟩ 0 (by decide) (by simpa [ufo] using u) (fun h=>by omega) rfl (by decide) meZ.jmk
  simp only[Weight.score] at s
  have j:16<=H:=Q0 u
  have R:4*a+32<=g:=by linarith only[J,j]
  obtain n|n:=le_total (8*a+2*f-4*e-4*d) 0
  ·rw[max_eq_left n] at k
   have N:3130403323155584+2085270080*a+2465798898*g+12322240000*b+12778571368*m<=2086998720*(f-4*db-2*dt)+5934425140*(e-db-dt)+2911212888*(d-db)+25792000000*p:=by
    linarith only[z,x,D,y,s,k,j]
   exact⟨by exact_mod_cast R,.inl ⟨by exact_mod_cast n,by exact_mod_cast N⟩⟩
  ·rw[max_eq_right n] at k
   have N:3130403323155584-1735708000*a+2465798898*g+12322240000*b+12778571368*m<=3042243240*(f-4*db-2*dt)+4023936100*(e-db-dt)+1000723848*(d-db)+25792000000*p:=by
    linarith only[z,x,D,y,s,k,j]
   exact⟨by exact_mod_cast R,.inr ⟨by exact_mod_cast n,by exact_mod_cast N⟩⟩
 have M:32<=H:=by
  clear*-w u
  cases t<;>simp only[asN.bound] at w<;>omega
 right
 refine⟨M,?_,?_,?_⟩
 ·intro I
  have u:H=32:=Q0 I
  have l:=r 32 ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571 (by decide) (by simpa [ufo] using u) (fun h=>by omega) rfl (by decide) me3
  simp only[Weight.score] at l
  have j:32<=H:=Q0 u
  constructor
  ·intro o
   have n:8*a+2*f-4*e-4*d<=0:=by exact_mod_cast o
   rw[max_eq_left n] at k
   have q:967160957345536+397070560*a+2965391547*g+5507006564*db+3182925452*dt+1073527748*δ+3999999992*b+154057772*m<=685954954*f+1954137816*e+809048932*d+4000002048*p+17890284*back:=by
    linarith only[z,x,D,y,G,l,k,j]
   exact_mod_cast q
  ·intro o
   have n:0<=8*a+2*f-4*e-4*d:=by exact_mod_cast o
   rw[max_eq_right n] at k
   have q:967160957345536-1221866144*a+2965391547*g+5507006564*db+3182925452*dt+1073527748*δ+3999999992*b+154057772*m<=1090689130*f+1144669464*e-419420*d+4000002048*p+17890284*back:=by
    linarith only[z,x,D,y,G,l,k,j]
   exact_mod_cast q
 ·intro I
  have u:H=64:=Q0 I
  have l:=r 64 ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745 (by decide) (by simpa [ufo] using u) (fun h=>by omega) rfl (by decide) me4
  simp only[Weight.score] at l
  have j:64<=H:=Q0 u
  constructor
  ·intro o
   have n:8*a+2*f-4*e-4*d<=0:=by exact_mod_cast o
   rw[max_eq_left n] at k
   have q:406219801698944+152509744*a+1219448469*g+2278511324*db+1314132100*dt+439962756*δ+1652782300*b+554502292*m<=282280080*f+809711860*e+339679144*d+2000001024*p+7517490*back:=by
    linarith only[z,x,D,y,G,l,k,j]
   exact_mod_cast q
  ·intro o
   have n:0<=8*a+2*f-4*e-4*d:=by exact_mod_cast o
   rw[max_eq_right n] at k
   have q:406219801698944-528291584*a+1219448469*g+2278511324*db+1314132100*dt+439962756*δ+1652782300*b+554502292*m<=452480412*f+469311196*e-721520*d+2000001024*p+7517490*back:=by
    linarith only[z,x,D,y,G,l,k,j]
   exact_mod_cast q
 ·intro I
  have u:H=128:=Q0 I
  have l:=r 128 ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907 (by decide) (by simpa [ufo] using u) (fun h=>by omega) rfl (by decide) me5
  simp only[Weight.score] at l
  have j:128<=H:=Q0 u
  constructor
  ·intro o
   have n:8*a+2*f-4*e-4*d<=0:=by exact_mod_cast o
   rw[max_eq_left n] at k
   have q:819739617974784+340692436*a+2447370217*g+4557541784*db+2630532372*dt+884334496*δ+3308613096*b+1123731568*m<=568298260*f+1614476876*e+669871868*d+4000002048*p+15067628*back:=by
    linarith only[z,x,D,y,G,l,k,j]
   exact_mod_cast q
  ·intro o
   have n:0<=8*a+2*f-4*e-4*d:=by exact_mod_cast o
   rw[max_eq_right n] at k
   have q:819739617974784-987934508*a+2447370217*g+4557541784*db+2630532372*dt+884334496*δ+3308613096*b+1123731568*m<=900454996*f+950163404*e+5558396*d+4000002048*p+15067628*back:=by
    linarith only[z,x,D,y,G,l,k,j]
   exact_mod_cast q
lemma lh2(t:asN)
  (H g a f h b j k e K c Λ r V n l S:ℤ)
  (db dt back:ℤ)(u:0<=db)(v:0<=dt)
  (y:2*K=f)
  (w:4*c<=4*a+b)
  (z:Λ <=-H)
  (D:4*r<=8*a+b)
  (x:n<=j)
  (p:4*S<=24*(8*a+(b-4*a))+8*max 0 (8*a+2*f-4*h-4*g))
  (d:t.bound H)
  (q:4*a+2*H<=b)
  (s: ∀ (t':ℤ)(P:Weight)(Q:ℤ),0<=Q->ufo t' H->(t'= -512->a=0)->P.V=0 ->
   cRc t' ubM P Q->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B->0<=P.score (K-2*db-dt) (h-db-dt) (524288+a-g+db) (524288+a) b c Λ r V a e n k l S+Q*back)
  (m:H=16->dib g a f h b j k e):
  H=16\/32<=H:=by
 have E:16<=H:=by
  clear*-d
  cases t<;>simp only[asN.bound] at d<;>omega
 by_cases o:H=16
 ·exact Or.inl o
 right
 clear*-d o
 cases t<;>simp only[asN.bound] at d<;>omega
