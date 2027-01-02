import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section ProofsSpRateF73
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure adu (m:TU)(P:ℤ)(d:jA)(u73:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  aUU k r e w v i->m.zero H (k-r+w) z L xT yT ->
  0<=d.MS k r e w a 0 c b v i p T u z L xT yT 0
 HZ:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  m.HZ H (k-r+w) G a k r w i xT yT ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+u73*sp
 KI:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  aqf m.spec G H a r w i L xT yT->0<=d.MS k r e w a G c b v i p T u z L xT yT e+u73*sp
 main:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->m.main H (k-r+w) G L xT yT ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+u73*sp
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProofsSpRateF73
section ProofsScoreGUpper70
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lemma hCx{P:ℤ}(hp0:128<=P):Rules53 .g P ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain⟨⟨m,W,um,I,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,C,D,j,F,J,s,S,_,_,_,N,Q,_,_,l,_,_,_,_,_⟩:=h.udq
  simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change aS9 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,x,K⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·rcases h.ucJ with ⟨R,E⟩|⟨R,E⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,J,N,l,F,S,D,m,ezr,A,B,K,R]
   ·obtain d|d:=acg k (-1)
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,J,N,l,S,D,Q,m,I,A,B,K,d]
    ·rcases h.alj with V|⟨V,n,A0,B0,C0,o⟩
     ·obtain f|f:=acg e 0
      ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,s,l,F,D,Q,I,A,B,K,d,V,f]
      ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,J,F,D,Q,m,I,ez,erz,A,B,K,f]
     ·obtain⟨ve,vr,vw,_⟩:=hz.hv V
      linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,s,F,D,Q,A,B,K,E,V,n,o,ve,vr]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,j,J,N,l,F,D,W,I,hmin,erz,hz.hw,A,B]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,j,J,N,F,D,W,I,hmin,ez,ezr,hz.hw,A,B]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,j,J,N,F,D,W,I,hmin,ez,ezr,hz.hw,A,B]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,j,J,N,F,S,D,W,I,hmin,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain⟨⟨re,F,um,I,x,av,uk,ur,ue,yn,ya,ay,U,rb⟩,W,J,K,O,Q,C0,N,D,_,_,E,_,B0,_,_,_,S,_,_,E0⟩:=h.udq
  simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,d⟩|⟨A,B,d⟩|⟨A,B⟩
  ·rcases hf with C|C
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[W,K,D,E,E0,O,N,J,F,I,x,hmin,hg,B,C]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[W,K,D,Q,E,S,O,N,J,F,I,hmin,hg,A,B,C]
  ·rcases hf with C|C
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[W,K,D,Q,E,O,N,J,F,I,hmin,hg,A,B,C]
   ·rcases h.cEE hg more A with A0|A0
    ·obtain f|f:=ubV hwke oQ 85
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[D,Q,E,S,B0,N,hmin,hg,A,C,f]
     ·obtain j|j:=h.bIY 8
      ·rcases h.bucket hg with R|⟨R,V⟩|⟨R,V⟩|⟨R,V⟩
       ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[W,K,Q,E,O,N,J,F,I,ie,A,B,f,j,R]
       ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,hmin,A,B,C,R,V]
       ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,hmin,A,B,C,R,V]
       ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,hmin,A,B,C,R,V]
      ·obtain R|R:=ubV hwke oQ 96
       ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[D,Q,E,S,B0,N,hg,A,C,j,R]
       ·obtain l|l:=h.bIY 9
        ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,U,A,B,C,R,l]
        ·obtain m|m:=ubV hwke oQ 107
         ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[D,Q,E,S,B0,N,hg,A,C,l,m]
         ·obtain n|n:=h.bIY 10
          ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,U,A,B,C,m,n]
          ·obtain o|o:=acg k 78
           ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[W,K,D,Q,E,S,N,J,F,I,hg,A,B,C,n,o]
           ·obtain s|s:=h.bIY 11
            ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,D,E,O,N,J,F,I,av,U,hg,A,B,C,o,s]
            ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[W,K,D,Q,E,S,O,N,J,F,I,hg,A,B,C,s]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,U,hmin,A,B,C,A0]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,D,E,O,J,F,I,U,hmin,ef,gr,her,hw,A,d]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,D,C0,O,J,F,I,x,U,hmin,gr,her,hw,A,d]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,D,C0,O,J,F,I,x,U,hmin,gr,her,hw,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain⟨⟨f,E,um,F,uv,av,n,ur,ue,yn,ya,ay,j,rb⟩,J,C,_,D,O,_,I,K,_,_,Q,B0,_,_,m,_,d,_,_,_⟩:=h.udq
  simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=m;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain⟨M,nu,lmu,xmu,nuq,Tj,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[TU.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,R⟩|⟨B,R,S,U⟩|⟨B,R,S,U⟩|⟨B,R,S⟩
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[J,K,O,d,D,I,C,E,F,hmin,hg,ie,hk,lmu,B,R,A]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[J,K,O,Q,D,I,C,E,F,hmin,hg,hk,lmu,B,R,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[J,K,O,Q,d,D,I,C,E,F,hmin,hg,hk,B,R,U,A]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[J,K,O,Q,D,I,C,E,F,hmin,hg,hk,B,R,U,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[J,K,O,Q,d,D,I,C,E,F,hmin,hg,hk,lmu,B,U,A]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[J,K,O,Q,D,I,C,E,F,hmin,hg,hk,lmu,B,U,A]
   ·obtain A|A:=acg w 1
    ·rcases h.alj with V|⟨V,o,s,x,A0,l⟩
     ·obtain W|W:=acg e 0
      ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[J,m,D,C,E,F,n,hmin,ie,hs,N,B,S,V,W]
      ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[J,D,I,C,f,E,F,hmin,hk,N,B,S,A,V,W]
     ·have vr:=hv V
      linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[J,K,Q,D,I,C,B0,hmin,hs,N,B,S,V,l,vr]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[J,K,O,Q,D,I,C,E,F,hmin,hk,N,B,S,A]
  ·have y:=Tj oT
   simp only[TU.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,O,Q,d,D,I,C,E,F,j,hmin,hk,hL,lmu,N,y,A]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,O,Q,D,I,C,f,E,F,j,hmin,hk,lmu,N,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain⟨⟨re,O,um,E,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,d,D,K,I,F,_,U,N,_,J0,C,j,E0,_,_,_,l,_,_,_⟩:=h.udq
  simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain⟨lm,la,lb⟩:=h.amH high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain⟨Tj,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,S⟩|⟨A,S⟩|⟨A,S⟩
  ·specialize one A
   simp only[ase,TU.spec,ubL,ubM] at one
   rcases one with ⟨J,Q,V,C0⟩|⟨J,Q,V⟩|⟨J,Q,V⟩|⟨J,Q⟩|⟨J,Q,V,C0⟩|⟨J,Q,V⟩|⟨J,Q,V,_⟩|⟨J,Q⟩
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[F,C,l,E0,U,hmin,hg,hw,high.eq,J]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[F,C,l,E0,U,hmin,hg,hw,high.eq,J]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[d,F,C,U,D,O,E,hmin,hg,ie,la,hw,high.eq,J,Q,V]
   ·obtain B|B:=ubV hgre oQ (-44)
    ·obtain R|R:=h.bIY 8
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[d,K,F,C,I,U,D,O,E,ie,high.eq,A,J,Q,B,R]
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[d,K,N,F,C,I,U,D,O,E,hg,la,high.eq,J,Q,R]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[d,K,N,F,C,I,D,O,E,hmin,hg,la,high.eq,J,Q,B]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[d,N,F,C,I,U,D,O,E,hmin,hg,la,high.eq,J,Q,C0]
   ·obtain B|B:=ubV hrp oQ (-20)
    ·obtain R|R:=h.bIY 8
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[d,K,N,F,C,D,O,E,yn,ya,la,high.eq,A,J,V,B,R]
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[d,K,N,F,C,I,U,D,O,E,hg,la,high.eq,J,V,R]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[d,K,F,C,I,U,D,O,E,hmin,hg,ie,J,V,B]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[d,N,F,C,I,D,O,E,hmin,lm,high.eq,high.w2,A,J,Q,V]
   ·rcases se A J with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[d,K,N,F,C,I,D,O,E,hmin,lm,high.eq,high.w2,A,J,y7]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[d,K,N,F,C,I,D,O,E,hmin,lm,high.eq,high.w2,A,Q,ge8]
  ·have y:=Tj oT
   simp only[TU.spec,ubL,ubM] at y
   rcases hb2 A with B|⟨B,m⟩|B
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,N,F,C,I,U,D,O,E,hmin,la,high.eq,A,S,y,B]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[N,F,C,I,U,D,O,E,hmin,la,high.eq,A,S,y,B,m]
   ·rcases h.ubv high with ⟨R,W⟩|⟨R,W,f,n⟩|⟨R,W,f,n⟩|⟨R,W,f,n,D0⟩|⟨R,W,f,n,D0⟩
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,N,F,C,I,D,av,hmin,lm,high.eq,high.w2,A,S,y,B,R]
    ·obtain o|o:=ubV hkpe oQ 45
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[J0,l,hmin,high.eq,A,B,W,o]
     ·obtain s|s:=h.bIY 8
      ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,N,C,I,D,j,E,high.eq,high.w2,A,S,y,B,f,o,s]
      ·obtain x|x:=ubV hrp oQ (-49)
       ·obtain A0|A0:=h.bIY 9
        ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[N,F,C,l,lm,A,x,A0]
        ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,N,C,l,I,D,j,E,high.eq,high.w2,A,S,y,B,W,A0]
       ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,I,D,j,E,ie,high.eq,high.w2,A,S,y,B,W,f,s,x]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,N,C,I,D,j,E,hmin,lm,high.eq,high.w2,A,S,y,B,W]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,F,C,I,D,j,E,hmin,ie,lm,high.eq,A,S,y,B,W]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,F,C,I,D,j,E,hmin,ie,lm,high.eq,A,S,y,B,W]
  ·have y:=Tj oT
   simp only[TU.spec,ubL,ubM] at y
   rcases hb3 A with B|⟨B,m,I0⟩|B
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,N,F,C,I,U,D,O,E,cm,hmin,la,high.eq,A,y,B]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[N,F,C,I,U,D,O,E,cm,hmin,la,high.eq,A,y,B,m]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,N,F,C,I,D,O,E,cm,hmin,lm,high.eq,high.w2,A,y,B]
  ·have y:=Tj oT
   simp only[TU.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,N,F,C,I,D,O,E,hmin,lm,la,high.eq,high.w2,A,S,y]
lemma hCT{P:ℤ}(hp0:128<=P):Rules53 .g P ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain⟨⟨V,C,W,D,d,f,j,l,m,n,o,s,x,rb⟩,E,F,K,I,R,J,S,_,_,N,_,_,_,_,U,_,_,_,_,_⟩:=h.udq
  simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change aS9 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,Q,O⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[E,J,R,I,F,C,D,ezr,erz,kz,A,B,O]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[E,K,N,J,U,I,F,C,D,hmin,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[E,K,N,J,I,F,C,D,hmin,ezr,erz,hz.hw,A,B]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[E,K,N,J,I,F,C,D,hmin,ezr,erz,hz.hw,A,B]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[E,K,J,I,S,F,C,D,hmin,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain⟨⟨f,D,j,E,N,U,l,m,n,o,s,x,R,rb⟩,S,F,K,I,_,J,Q,_,_,W,_,_,_,_,_,_,_,_,_,d⟩:=h.udq
  simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩
  ·rcases hf with A|A
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[S,K,J,d,I,Q,F,D,E,N,hmin,hg,ie,C,A]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[S,K,W,J,I,Q,F,D,E,U,hmin,hg,ie,B,C,A]
  ·rcases hf with A|A
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[S,K,J,I,Q,F,D,E,N,hmin,hg,ie,B,C,A]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[S,K,W,J,I,Q,F,D,E,U,hmin,hg,ie,B,C,A]
  ·rcases id hp with A|⟨A,V⟩|A
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[hmin,B,A]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[J,I,Q,F,D,E,N,R,hmin,ie,gr,her,B,O,V]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,J,I,F,D,E,N,R,hmin,ie,gr,her,hw,O,A]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,J,I,F,D,E,N,R,hmin,ie,gr,her,hw,B,O]
  ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[K,J,I,F,D,E,N,R,hmin,ie,gr,her,hw,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain⟨⟨j,C,l,D,R,S,m,n,o,s,x,ay,W,rb⟩,N,E,_,F,_,I,J,_,_,V,_,_,_,_,d,_,f,_,_,_⟩:=h.udq
  simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=d;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain⟨M,nu,lmu,xmu,nuq,Tj,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[TU.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,K⟩|⟨B,K,U,Q⟩|⟨B,K,U,Q⟩|⟨B,K,U⟩
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[N,V,I,F,J,E,C,D,S,hmin,hg,ie,hs,hL,B,K,A]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[N,I,F,J,E,C,D,R,hmin,hg,ie,hk,hL,B,K,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[N,V,I,F,J,E,C,D,S,hmin,hg,ie,hs,B,K,Q,A]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[N,I,F,J,E,C,D,R,hmin,hg,ie,hk,B,K,Q,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[N,V,I,F,J,E,C,D,S,hmin,hg,ie,hs,lmu,B,Q,A]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[N,I,F,J,E,C,D,R,hmin,hg,ie,hk,lmu,B,Q,A]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[N,V,I,d,F,J,E,C,D,hmin,hs,rv,O,B,U]
  ·have y:=Tj oT
   simp only[TU.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[I,f,F,J,E,C,D,S,W,hmin,ie,hs,hL,lmu,O,y,A]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[I,F,J,E,C,D,R,W,hmin,ie,hs,rv,lmu,O,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain⟨⟨re,U,um,J,uv,j,uk,ur,ue,yn,ya,ay,cm,rb⟩,O,E,R,F,F0,C,V,G0,_,f,H0,W,I0,_,_,_,C0,_,_,_⟩:=h.udq
  simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain⟨lm,la,lb⟩:=h.amH high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain⟨Tj,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,l⟩|⟨A,l⟩|⟨A,l⟩
  ·specialize one A
   simp only[ase,TU.spec,ubL,ubM] at one
   rcases one with ⟨B,N,S,E0⟩|⟨B,N,S⟩|⟨B,N,S⟩|⟨B,N⟩|⟨B,N,S,E0⟩|⟨B,N,S⟩|⟨B,N,S,_⟩|⟨B,N⟩
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[F0,H0,C0,I0,V,hmin,hg,hw,high.eq,B]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[F0,H0,C0,I0,V,hmin,hg,hw,high.eq,B]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,F0,V,E,U,J,j,hmin,hg,ie,la,hw,high.eq,B,N,S]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,R,f,C,F,V,E,U,J,j,hmin,hg,ie,high.eq,B,N]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,f,C,F,V,E,U,J,j,hmin,hg,ie,high.eq,B,N,E0]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,R,f,C,F,V,E,U,J,j,hmin,hg,ie,high.eq,B,S]
   ·rcases h.ubv high with ⟨D,I⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m,B0⟩|⟨D,I,Q,m,B0⟩
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,C,F,E,uv,hmin,ie,lm,high.eq,high.w2,high.w5,A,B,N,S,D]
    ·rcases h.alj with K|⟨K,d,o,s,x,n⟩
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,f,C,F,E,W,J,hmin,high.eq,high.w2,A,B,N,S,I,K]
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,C,F,E,W,hmin,ie,high.eq,high.w2,A,B,N,S,K,d,n]
    ·rcases h.alj with K|⟨K,d,o,s,x,n⟩
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,C,C0,F,E,W,J,hmin,lm,high.eq,A,B,N,S,I,K]
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[G0,C,high.w2,Q,K,d]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,C,F,E,W,J,hmin,ie,lm,high.eq,A,B,N,S,I,Q]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,C,F,E,W,J,hmin,ie,lm,high.eq,A,B,N,S,I,Q]
   ·rcases se A B with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨D,I⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m,B0⟩|⟨D,I,Q,m,B0⟩
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,R,C,F,E,uv,hmin,ie,lm,high.eq,high.w2,high.w5,A,B,y7,D]
     ·rcases h.alj with K|⟨K,d,o,s,x,n⟩
      ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,R,f,C,F,E,W,J,hmin,high.eq,high.w2,A,B,y7,I,K]
      ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,R,C,F,E,W,hmin,ie,high.eq,high.w2,A,B,y7,K,d,n]
     ·rcases h.alj with K|⟨K,d,o,s,x,n⟩
      ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,R,C,C0,F,E,W,J,hmin,lm,high.eq,A,B,y7,I,K]
      ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[G0,C,high.w2,Q,K,d]
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,R,C,F,E,W,J,hmin,ie,lm,high.eq,A,B,y7,I,Q]
     ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,R,C,F,E,W,J,hmin,ie,lm,high.eq,A,B,y7,I,Q]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[O,R,C,F,E,U,J,uv,hmin,ie,high.w2,high.w5,A,N,ge8]
  ·have y:=Tj oT
   simp only[TU.spec,ubL,ubM] at y
   rcases hb2 A with D|⟨D,I⟩|D
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[R,f,C,F,V,E,U,J,j,hmin,ie,high.eq,A,l,y,D]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[f,C,F,V,E,U,J,j,hmin,ie,high.eq,A,l,y,D,I]
   ·rcases h.alj with K|⟨K,d,o,s,x,n⟩
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[R,f,C,F,E,U,J,hmin,lm,high.eq,high.w2,A,l,y,D,K]
    ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[R,C,F,E,W,hmin,ie,high.eq,high.w2,A,l,y,D,K,d,n]
  ·have y:=Tj oT
   simp only[TU.spec,ubL,ubM] at y
   rcases hb3 A with D|⟨D,I,Q⟩|D
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[R,f,C,F,V,E,U,J,j,cm,hmin,ie,high.eq,A,y,D]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[C,F,V,E,U,J,j,cm,hmin,ie,lm,high.w2,A,y,D,I]
   ·linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[R,C,F,E,U,J,uv,cm,hmin,ie,high.w2,high.w5,A,y,D]
  ·have y:=Tj oT
   simp only[TU.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear*-;grind only;done) | ring1) only[R,f,C,F,V,E,U,J,j,hmin,ie,high.eq,high.w2,A,l,y]
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProofsScoreGUpper70
section ZCert76Sec
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.Fj
open ProximityPrize.SubmissionBinaryLower.jZ.jY
section Core
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
def SH:Nat:=80
def B80:Nat:=Nat.shiftLeft 1 SH
def M80:Nat:=Nat.sub B80 1
structure KH where
 p:Nat
 n:Nat
 r:Nat
inductive SL (B:Int):(Nat->Int)->Int->Nat->Prop where
 | done {m:Nat}:SL B (fun _=>0) 0 m
 | step {f:Nat->Int}{v:Int}{m:Nat}(c:Int):
  SL B f v m -> |c| <= (m:Int) ->
  SL B (fun j=>match j with | 0=>c | j+1=>f j) (c+B*v) m
lemma SL.weaken{B:Int}{f:Nat->Int}{v:Int}{a b:Nat}
  (e:SL B f v a)(d:a<=b):SL B f v b:=by
 induction e with
 | done=>exact .done
 | step c _ hc ih=>exact .step c (ih d) (le_trans hc (Int.ofNat_le.mpr d))
lemma SL.add{B:Int}{d b:Nat->Int}{g c:Int}{f a:Nat}
    (l:SL B d g f)(e:SL B b c a):
    SL B (fun j=>d j+b j) (g+c) (f+a):=by
  induction l generalizing b c a with
  | done=>
    simpa [zero_add] using e.weaken (Nat.le_add_left _ _)
  | @step f₁' v₁' m₁' c₁ hf₁ hc₁ ih=>
    cases e with
    | done=>
      have m:=SL.step c₁ hf₁ hc₁
      simpa [add_zero] using m.weaken (Nat.le_add_right _ _)
    | @step f₂' v₂' m₂' c₂ hf₂ hc₂=>
      have h:(fun j=>(match j with | 0=>c₁ | j+1=>f₁' j) +
          (match j with | 0=>c₂ | j+1=>f₂' j))=
          (fun j=>match j with | 0=>c₁+c₂ | j+1=>f₁' j+f₂' j):=by
        funext j;cases j<;>rfl
      rw[h]
      have k:(c₁+B*v₁')+(c₂+B*v₂')=(c₁+c₂)+B*(v₁'+v₂'):=by ring
      rw[k]
      refine .step (c₁+c₂) (ih hf₂) ?_
      calc |c₁+c₂| <= |c₁| + |c₂| := abs_add_le c₁ c₂
        _<=(m₁':Int)+(a:Int):=add_le_add hc₁ hc₂
        _=((m₁'+a:Nat):Int):=by push_cast;rfl
lemma SL.scale{B:Int}{f:Nat->Int}{v:Int}{m:Nat}(k:Nat)
  (d:SL B f v m):SL B (fun j=>(k:Int)*f j) ((k:Int)*v) (k*m):=by
 induction d with
 | done=>
  have e:(fun _:Nat=>(k:Int)*(0:Int))=fun _=>0:=by funext _;simp
  rw[e,mul_zero];exact .done
 | @step f' v' m' c d hc ih=>
  have a:(fun j=>(k:Int)*(match j with | 0=>c | j+1=>f' j))=
    (fun j=>match j with | 0=>(k:Int)*c | j+1=>(k:Int)*f' j):=by
   funext j;cases j<;>rfl
  rw[a]
  have b:(k:Int)*(c+B*v')=(k:Int)*c+B*((k:Int)*v'):=by ring
  rw[b]
  refine .step ((k:Int)*c) ih ?_
  rw[abs_mul,abs_of_nonneg (Int.natCast_nonneg k)]
  have:=mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg k)
  simpa [Nat.cast_mul] using this
def ag8:List Int->(Nat->Int)->Int
 | [],_=>0
 | x::xs,f=>f 0*x+ag8 xs (fun j=>f (j+1))
lemma a8L(env:List Int):ag8 env (fun _=>0)=0:=by
 induction env with
 | nil=>rfl
 | cons x xs ih=>simp[ag8,ih]
lemma byD(env:List Int)(a b:Nat->Int):
  ag8 env (fun j=>a j+b j)=ag8 env a+ag8 env b:=by
 induction env generalizing a b with
 | nil=>simp[ag8]
 | cons x xs ih=>
  simp only[ag8,ih]
  ring
lemma cbm(env:List Int)(k:Int)(f:Nat->Int):
  ag8 env (fun j=>k*f j)=k*ag8 env f:=by
 induction env generalizing f with
 | nil=>simp[ag8]
 | cons x xs ih=>
  simp only[ag8,ih]
  ring
def azk(env:List Int)(a:KH):Prop:=
 ∃ f:Nat->Int,
  SL (B80:Int) f ((a.p:Int)-(a.n:Int)) a.r /\
  ag8 env f<=0
lemma eoh(env:List Int):azk env ⟨0,0,0⟩ :=
 ⟨fun _=>0,by simpa using (SL.done (B:=(B80:Int)) (m:=0)),by simp[a8L]⟩
lemma elK{env:List Int}{a b:KH}{w:Nat}
    (d:azk env a)(e:azk env b):
    azk env ⟨Nat.add a.p (Nat.mul w b.p),Nat.add a.n (Nat.mul w b.n),Nat.add a.r (Nat.mul w b.r)⟩ := by
  obtain⟨fa,hfa,hea⟩ := d
  obtain⟨fr,hfr,her⟩ := e
  refine⟨fun j=>fa j+(w:Int)*fr j, ?_, ?_⟩
  · have c:=hfa.add (hfr.scale w)
    have f:((a.p:Int)-(a.n:Int))+(w:Int)*((b.p:Int)-(b.n:Int))=
        ((Nat.add a.p (Nat.mul w b.p):Nat):Int)-((Nat.add a.n (Nat.mul w b.n):Nat):Int):=by
      simp only[Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul];ring
    rw[f] at c
    exact c
  · rw[byD,cbm]
    exact add_nonpos hea (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg w) her)
def bt8:List Int->Nat->Prop
 | [],_=>True
 | x::xs,mask=>(Nat.land mask 1=1->0<=x)/\bt8 xs (Nat.shiftRight mask 1)
def dyz(m:Nat):Nat->Nat->Nat->Bool
 | 0,_,D=>Nat.beq D 0
 | Nat.succ fuel,nnMask,D=>
  let d:=Nat.land D M80
  let a:= @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land nnMask 1) 1)
   (Nat.beq d 0) (Nat.ble d m)
  @Bool.casesOn (fun _=>Bool) a false
   (dyz m fuel (Nat.shiftRight nnMask 1) (Nat.shiftRight D SH))
def ctb(b a e d m:Nat):Bool:=
  @Bool.casesOn (fun _=>Bool) (Nat.ble (Nat.add (Nat.mul 2 m) 1) B80) false
    (@Bool.casesOn (fun _=>Bool) (Nat.ble d e) false
      (let D:=Nat.sub e d
       let c:=Nat.land D M80
       @Bool.casesOn (fun _=>Bool) (Nat.ble 1 c) false
         (@Bool.casesOn (fun _=>Bool) (Nat.ble c m) false
           (dyz m b (Nat.shiftRight a 1) (Nat.shiftRight D SH)))))
private lemma wU(D:Nat):Nat.land D M80=D % B80:=by
 have a:M80=2^SH-1:=by decide
 have b:B80=2^SH:=by decide
 rw[a,b]
 change D &&& (2^SH-1)=D % 2^SH
 exact Nat.and_two_pow_sub_one_eq_mod D SH
private lemma wR(D:Nat):Nat.shiftRight D SH=D/B80:=by
 have a:B80=2^SH:=by decide
 rw[a]
 change D >>> SH=D/2^SH
 exact Nat.shiftRight_eq_div_pow D SH
private lemma wD:(0:Int) < (B80:Int):=by decide
private lemma wA{x:Int}(c:(B80:Int)∣x)(e: |x| < (B80:Int)):x=0:=by
 by_contra b
 have a:(B80:Int) ∣ |x| := by
  rcases abs_choice x with h | h<;>rw[h]
  ·exact c
  ·exact dvd_neg.mpr c
 have d:=Int.le_of_dvd (abs_pos.mpr b) a
 linarith
private lemma wY{f:Nat->Int}{m:Nat}
  (k:SL (B80:Int) f 0 m)(l:(m:Int) < (B80:Int)):
  ∀ j,f j=0:=by
 have d: ∀ {f:Nat->Int}{v:Int}{m:Nat},SL (B80:Int) f v m->(m:Int) < (B80:Int)->v=0 -> ∀ j,f j=0:=by
  intro f v m h
  induction h with
  | done=>intro _ _ _;rfl
  | @step f' v' m' c hf' hc ih=>
   intro b g
   have a:c=0:=wA ⟨-v',by linarith⟩ (lt_of_le_of_lt hc b)
   have e:v'=0:=by
    rw[a,zero_add] at g
    exact(mul_eq_zero.mp g).resolve_left (ne_of_gt wD)
   intro j;cases j with
   | zero=>exact a
   | succ j=>exact ih b e j
 exact d k l rfl
private lemma wI:
  ∀ (fuel:Nat)(env:List Int)(nnMask D m:Nat)(f:Nat->Int),
   SL (B80:Int) f (D:Int) m ->
   2*(m:Int) < (B80:Int) ->
   bt8 env nnMask ->
   dyz m fuel nnMask D=true ->
   0<=ag8 env f
 | 0,env,_,D,m,f,hf,hm,_,hchk=>by
  have p:D=0:=Nat.eq_of_beq_eq_true hchk
  subst p
  have r:=wY hf oT
  have l:f=fun _=>0:=funext r
  rw[l,a8L]
 | Nat.succ fuel,env,nnMask,D,m,f,hf,hm,hnn,hchk=>by
  unfold dyz at hchk
  rw[wU,wR] at hchk
  have a:(D:Int)=((D % B80:Nat):Int)+(B80:Int)*((D/B80:Nat):Int):=by
   have:=Nat.mod_add_div D B80
   zify at this ⊢
   linarith
  cases hbit:Nat.beq (Nat.land nnMask 1) 1 with
  | false=>
   rw[hbit] at hchk;dsimp only at hchk
   cases hd0:Nat.beq (D % B80) 0 with
   | false=>rw[hd0] at hchk;cases hchk
   | true=>
    rw[hd0] at hchk;dsimp only at hchk
    have q:D % B80=0:=Nat.eq_of_beq_eq_true hd0
    generalize hv_eq:(D:Int)=v at hf
    cases hf with
    | done=>
     rw[a8L]
    | @step f' v' _ c hf' hc=>
     have b:c+(B80:Int)*v'=(B80:Int)*((D/B80:Nat):Int):=by
      rw[q] at a;simp only[Nat.cast_zero,zero_add] at a;linarith
     have k:c=0:=wA ⟨((D/B80:Nat):Int)-v',by linarith⟩ oT
     have h:v'=((D/B80:Nat):Int):=by
      rw[k,zero_add] at b
      exact mul_left_cancel₀ (ne_of_gt wD) b
     rw[h] at hf'
     cases env with
     | nil=>simp[ag8]
     | cons x xs=>
      simp only[ag8,k,zero_mul,zero_add]
      exact wI fuel xs (Nat.shiftRight nnMask 1) (D/B80) m f' hf' hm hnn.2 hchk
  | true=>
   rw[hbit] at hchk;dsimp only at hchk
   cases hdm:Nat.ble (D % B80) m with
   | false=>rw[hdm] at hchk;cases hchk
   | true=>
    rw[hdm] at hchk;dsimp only at hchk
    have e:D % B80<=m:=Nat.le_of_ble_eq_true hdm
    generalize hv_eq:(D:Int)=v at hf
    cases hf with
    | done=>
     rw[a8L]
    | @step f' v' _ c hf' hc=>
     have b:c+(B80:Int)*v'=((D % B80:Nat):Int)+(B80:Int)*((D/B80:Nat):Int):=by
      linarith
     have j: |((D % B80:Nat):Int)-c| < (B80:Int):=by
      have s: |((D % B80:Nat):Int)| <= (m:Int):=by
       rw[abs_of_nonneg (Int.natCast_nonneg _)];exact Int.ofNat_le.mpr e
      have t: |((D % B80:Nat):Int)-c| <= |((D % B80:Nat):Int)| + |c| := abs_sub _ _
      linarith
     have n:((D % B80:Nat):Int)-c=0:=
      wA ⟨v'-((D/B80:Nat):Int),by linarith⟩ j
     have d:c=((D % B80:Nat):Int):=by linarith
     have h:v'=((D/B80:Nat):Int):=by
      have:(B80:Int)*v'=(B80:Int)*((D/B80:Nat):Int):=by linarith
      exact mul_left_cancel₀ (ne_of_gt wD) this
     rw[h] at hf'
     cases env with
     | nil=>simp[ag8]
     | cons x xs=>
      have o:0<=x:=hnn.1 (Nat.eq_of_beq_eq_true hbit)
      have g:=wI fuel xs (Nat.shiftRight nnMask 1) (D/B80) m f' hf' hm hnn.2 hchk
      simp only[ag8,d]
      exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) o) g
lemma dt8{xs:List Int}{g d:Nat}{b:KH}
  (h:azk (1::xs) b)
  (x:bt8 xs (Nat.shiftRight d 1))
  (a:ctb g d b.p b.n b.r=true):False:=by
 unfold ctb at a
 cases hm_ok:Nat.ble (Nat.add (Nat.mul 2 b.r) 1) B80 with
 | false=>rw[hm_ok] at a;cases a
 | true=>
  rw[hm_ok] at a;dsimp only at a
  cases hvp:Nat.ble b.n b.p with
  | false=>rw[hvp] at a;cases a
  | true=>
   rw[hvp] at a;dsimp only at a
   have m:2*(b.r:Int) < (B80:Int):=by
    have w:=Nat.le_of_ble_eq_true hm_ok
    simp only[Nat.add_eq,Nat.mul_eq] at w
    omega
   have B:b.n<=b.p:=Nat.le_of_ble_eq_true hvp
   set D:=Nat.sub b.p b.n
   have j:((b.p:Int)-(b.n:Int))=(D:Int):=by
    dsimp[D];omega
   rw[wU,wR] at a
   cases hd1:Nat.ble 1 (D % B80) with
   | false=>rw[hd1] at a;cases a
   | true=>
    rw[hd1] at a;dsimp only at a
    cases hdm:Nat.ble (D % B80) b.r with
    | false=>rw[hdm] at a;cases a
    | true=>
     rw[hdm] at a;dsimp only at a
     have e:1<=D % B80:=Nat.le_of_ble_eq_true hd1
     have l:D % B80<=b.r:=Nat.le_of_ble_eq_true hdm
     obtain⟨f,hf,eKT⟩ := h
     rw[j] at hf
     have q:(D:Int)=((D % B80:Nat):Int)+(B80:Int)*((D/B80:Nat):Int):=by
      have:=Nat.mod_add_div D B80;zify at this ⊢;linarith
     generalize hv_eq:(D:Int)=v at hf
     cases hf with
     | done=>
      have t:D=0:=by omega
      rw[t] at e;simp at e
     | @step f' v' _ c hf' hc=>
      have A:c+(B80:Int)*v'=((D % B80:Nat):Int)+(B80:Int)*((D/B80:Nat):Int):=by
       linarith
      have o: |((D % B80:Nat):Int)-c| < (B80:Int):=by
       have C: |((D % B80:Nat):Int)| <= (b.r:Int):=by
        rw[abs_of_nonneg (Int.natCast_nonneg _)];exact Int.ofNat_le.mpr l
       have E: |((D % B80:Nat):Int)-c| <= |((D % B80:Nat):Int)| + |c| := abs_sub _ _
       linarith
      have u:((D % B80:Nat):Int)-c=0:=
       wA ⟨v'-((D/B80:Nat):Int),by linarith⟩ o
      have k:c=((D % B80:Nat):Int):=by linarith
      have z:v'=((D/B80:Nat):Int):=by
       have:(B80:Int)*v'=(B80:Int)*((D/B80:Nat):Int):=by linarith
       exact mul_left_cancel₀ (ne_of_gt wD) this
      rw[z] at hf'
      have y:=wI g xs (Nat.shiftRight d 1) (D/B80) b.r f' hf' m x a
      simp only[ag8,k,mul_one] at eKT
      have s:((D % B80:Nat):Int)+ag8 xs f'<=0:=eKT
      omega
def a2O:Nat->List KH->List KH
 | 0,rs=>rs
 | Nat.succ _,[]=>[]
 | Nat.succ k,_::rs=>a2O k rs
def bcP(b a:Nat):Nat->List KH->Nat->KH->Bool
  | 0,_,_,acc=>ctb b a acc.p acc.n acc.r
  | Nat.succ fuel,ctx,wpack,acc=>
    @Bool.casesOn (fun _=>Bool) (Nat.beq wpack 0)
      (let g:=Nat.land wpack 63
       let j:=Nat.land (Nat.shiftRight wpack 6) 15
       let d:= @Bool.casesOn (fun _=>Nat) (Nat.beq j 15) (Nat.mul (Nat.add j 1) 4) 128
       let c:=Nat.shiftRight wpack 10
       let w:=Nat.land c (Nat.sub (Nat.shiftLeft 1 d) 1)
       let f:=Nat.shiftRight c d
       @List.casesOn KH (fun _=>Bool) (a2O g ctx) false fun e h=>
         bcP b a fuel h f
           ⟨Nat.add acc.p (Nat.mul w e.p),Nat.add acc.n (Nat.mul w e.n),Nat.add acc.r (Nat.mul w e.r)⟩)
      (ctb b a acc.p acc.n acc.r)
def btg(b a:Nat)(d:List KH)(c:Nat):Bool:=
 bcP b a 32 d c ⟨0,0,0⟩
def ama(env:List Int):List KH->Prop
 | []=>True
 | r::rs=>azk env r/\ama env rs
lemma dyf{env:List Int}: ∀ (k:Nat)(rs:List KH),ama env rs->ama env (a2O k rs)
 | 0,_,h=>h
 | Nat.succ _,[],_=>True.intro
 | Nat.succ k,_::rs,⟨_,hrs⟩ => dyf k rs hrs
lemma bW7{xs:List Int}{d b:Nat}:
  ∀ (fuel:Nat)(ctx:List KH)(wpack:Nat)(acc:KH),
   ama (1::xs) ctx->azk (1::xs) acc ->
   bt8 xs (Nat.shiftRight b 1) ->
   bcP d b fuel ctx wpack acc=true->False
 | 0,_,_,acc,_,hacc,hnn,hok=>by
  unfold bcP at hok
  exact dt8 hacc hnn hok
 | Nat.succ fuel,ctx,wpack,acc,hctx,hacc,hnn,hok=>by
  unfold bcP at hok
  cases hz:Nat.beq wpack 0 with
  | true=>
   rw[hz] at hok;dsimp only at hok
   exact dt8 hacc hnn hok
  | false=>
   rw[hz] at hok;dsimp only at hok
   set c:=Nat.land wpack 63
   have a:=dyf c ctx hctx
   cases hdl:a2O c ctx with
   | nil=>rw[hdl] at hok;cases hok
   | cons row tail=>
    rw[hdl] at hok a
    dsimp only at hok
    exact bW7 fuel tail _ _ a.2 (elK hacc a.1) hnn hok
lemma dwc{xs:List Int}{d a:Nat}{c:List KH}{b:Nat}
  (e:ama (1::xs) c)(f:bt8 xs (Nat.shiftRight a 1))
  (g:btg d a c b=true):False:=
 bW7 32 c b ⟨0,0,0⟩ e (eoh _) f g
lemma irg{env:List Int}{a b:KH}{d e:Nat}
    (f:azk env a)(g:azk env b):
    azk env ⟨Nat.add (Nat.mul d a.p) (Nat.mul e b.p),
                Nat.add (Nat.mul d a.n) (Nat.mul e b.n),
                Nat.add (Nat.mul d a.r) (Nat.mul e b.r)⟩ := by
  obtain⟨fa,hfa,hea⟩ := f
  obtain⟨fr,hfr,her⟩ := g
  refine⟨fun j=>(d:Int)*fa j+(e:Int)*fr j, ?_, ?_⟩
  · have c:=(hfa.scale d).add (hfr.scale e)
    have h:(d:Int)*((a.p:Int)-(a.n:Int))+(e:Int)*((b.p:Int)-(b.n:Int))=
        ((Nat.add (Nat.mul d a.p) (Nat.mul e b.p):Nat):Int) -
        ((Nat.add (Nat.mul d a.n) (Nat.mul e b.n):Nat):Int):=by
      simp only[Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul];ring
    rw[h] at c;exact c
  · rw[byD,cbm,cbm]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg d) hea)
      (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg e) her)
def dS1(i:Nat)(a:List KH):KH:=
 @List.casesOn KH (fun _=>KH) (a2O i a) ⟨0,0,0⟩ (fun r _=>r)
lemma fN4{env:List Int}(i:Nat)(a:List KH)(b:ama env a):
  azk env (dS1 i a):=by
 unfold dS1
 have c:=dyf i a b
 cases h:a2O i a with
 | nil=>exact eoh env
 | cons r rs=>rw[h] at c;exact c.1
def gOn:Nat->Nat->Nat->Nat
 | 0,a,_=>a
 | Nat.succ k,a,b=> @Bool.casesOn (fun _=>Nat) (Nat.beq b 0) (gOn k b (Nat.mod a b)) a
def dGN(c d:KH)(a b:Nat):KH:=
  @Bool.casesOn (fun _=>KH) (Nat.beq b 1)
    (let g:=gOn 24 b (Nat.mod a b)
     let e:=Nat.div b g
     let f:=Nat.div a g
     ⟨Nat.add (Nat.mul e c.p) (Nat.mul f d.p),
      Nat.add (Nat.mul e c.n) (Nat.mul f d.n),
      Nat.add (Nat.mul e c.r) (Nat.mul f d.r)⟩)
    ⟨Nat.add c.p (Nat.mul a d.p),
     Nat.add c.n (Nat.mul a d.n),
     Nat.add c.r (Nat.mul a d.r)⟩
lemma fH5{env:List Int}{c d:KH}{a b:Nat}
  (e:azk env c)(f:azk env d):azk env (dGN c d a b):=by
 unfold dGN
 cases Nat.beq b 1 with
 | false=>exact irg e f
 | true=>exact elK e f
def en7(a b:KH)(d c f e:Nat):KH:=
  @Bool.casesOn (fun _=>KH) (Nat.ble d c)
    (@Bool.casesOn (fun _=>KH) (Nat.ble e f) (dGN a b (Nat.sub d c) (Nat.sub e f)) a)
    (@Bool.casesOn (fun _=>KH) (Nat.ble c d)
      (@Bool.casesOn (fun _=>KH) (Nat.ble f e) (dGN a b (Nat.sub c d) (Nat.sub f e)) a)
      a)
lemma ibQ{env:List Int}{a c:KH}{e d g f:Nat}
  (b:azk env a)(h:azk env c):azk env (en7 a c e d g f):=by
 unfold en7
 cases Nat.ble e d with
 | false=>
  cases Nat.ble f g with
  | false=>exact fH5 b h
  | true=>exact b
 | true=>
  cases Nat.ble d e with
  | false=>
   cases Nat.ble g f with
   | false=>exact fH5 b h
   | true=>exact b
  | true=>exact b
def fQW(a b:KH)(v:Nat):KH:=
 let c:=Nat.mul v SH
 en7 a b
  (Nat.land (Nat.shiftRight a.p c) M80) (Nat.land (Nat.shiftRight a.n c) M80)
  (Nat.land (Nat.shiftRight b.p c) M80) (Nat.land (Nat.shiftRight b.n c) M80)
lemma idV{env:List Int}{a b:KH}{v:Nat}
  (c:azk env a)(d:azk env b):azk env (fQW a b v):=
 ibQ c d
def dxV:Nat->List KH->Nat->KH->KH
  | 0,_,_,acc=>acc
  | Nat.succ fuel,ctx,wpack,acc=>
    @Bool.casesOn (fun _=>KH) (Nat.beq wpack 0)
      (let e:=Nat.land wpack 63
       let g:=Nat.land (Nat.shiftRight wpack 6) 15
       let b:= @Bool.casesOn (fun _=>Nat) (Nat.beq g 15) (Nat.mul (Nat.add g 1) 4) 128
       let a:=Nat.shiftRight wpack 10
       let w:=Nat.land a (Nat.sub (Nat.shiftLeft 1 b) 1)
       let d:=Nat.shiftRight a b
       @List.casesOn KH (fun _=>KH) (a2O e ctx) acc fun c f=>
         dxV fuel f d
           ⟨Nat.add acc.p (Nat.mul w c.p),Nat.add acc.n (Nat.mul w c.n),Nat.add acc.r (Nat.mul w c.r)⟩)
      acc
lemma fAF{env:List Int}:
  ∀ (fuel:Nat)(ctx:List KH)(wpack:Nat)(acc:KH),
   ama env ctx->azk env acc->azk env (dxV fuel ctx wpack acc)
 | 0,_,_,_,_,hacc=>hacc
 | Nat.succ fuel,ctx,wpack,acc,hctx,hacc=>by
  unfold dxV
  cases Nat.beq wpack 0 with
  | true=>exact hacc
  | false=>
   dsimp only
   have a:=dyf (Nat.land wpack 63) ctx hctx
   generalize a2O (Nat.land wpack 63) ctx=dl at a ⊢
   cases dl with
   | nil=>exact hacc
   | cons row tail=>exact fAF fuel tail _ _ a.2 (elK hacc a.1)
def ctQ(b a:Nat):Nat->List KH->Nat->KH->Bool
  | 0,_,_,acc=>ctb b a acc.p acc.n acc.r
  | Nat.succ fuel,ctx,pp,acc=>
    @Bool.casesOn (fun _=>Bool) (Nat.beq pp 0)
      (let c:=Nat.land pp 63
       let e:=Nat.land (Nat.shiftRight pp 6) 31
       let d:=Nat.shiftRight pp 11
       ctQ b a fuel ctx d (fQW acc (dS1 c ctx) e))
      (ctb b a acc.p acc.n acc.r)
lemma elB{xs:List Int}{b a:Nat}:
  ∀ (fuel:Nat)(ctx:List KH)(pp:Nat)(acc:KH),
   ama (1::xs) ctx->azk (1::xs) acc ->
   bt8 xs (Nat.shiftRight a 1) ->
   ctQ b a fuel ctx pp acc=true->False
 | 0,_,_,acc,_,hacc,hnn,hok=>by
  unfold ctQ at hok;exact dt8 hacc hnn hok
 | Nat.succ fuel,ctx,pp,acc,hctx,hacc,hnn,hok=>by
  unfold ctQ at hok
  cases hz:Nat.beq pp 0 with
  | true=>rw[hz] at hok;dsimp only at hok;exact dt8 hacc hnn hok
  | false=>
   rw[hz] at hok;dsimp only at hok
   exact elB fuel ctx _ _ hctx (idV hacc (fN4 _ ctx hctx)) hnn hok
def esH(c a:Nat)(d:List KH)(b:Nat):Bool:=
 ctQ c a 32 d (Nat.shiftRight b 6) (dS1 (Nat.land b 63) d)
lemma fEZ{xs:List Int}{d a:Nat}{b:List KH}{e:Nat}
  (c:ama (1::xs) b)(f:bt8 xs (Nat.shiftRight a 1))
  (g:esH d a b e=true):False:=
 elB 32 b _ _ c (fN4 _ b c) f g
def esI(b a:Nat)(c:List KH)(sp d:Nat):Bool:=
 ctQ b a 32 c d (dxV 16 c sp ⟨0,0,0⟩)
lemma fE0{xs:List Int}{d a:Nat}{b:List KH}{sp g:Nat}
  (c:ama (1::xs) b)(e:bt8 xs (Nat.shiftRight a 1))
  (f:esI d a b sp g=true):False:=
 elB 32 b g _ c (fAF 16 b sp ⟨0,0,0⟩ c (eoh _)) e f
def aRa(a:KH)(b:Nat)(c:Int):KH:=
 let e:=Nat.mul b SH
 @Int.casesOn (fun _=>KH) c
  (fun k=>⟨Nat.add a.p (Nat.shiftLeft k e),a.n,Nat.add a.r k⟩)
  (fun k=>let d:=Nat.succ k;⟨a.p,Nat.add a.n (Nat.shiftLeft d e),Nat.add a.r d⟩)
def Rw(b:List (Nat×Int)):KH:=
 @List.rec (Nat×Int) (fun _=>KH) ⟨0,0,0⟩
  (fun t _ a=>aRa a t.1 t.2) b
def kY:List Int->Nat->Int
 | [],_=>0
 | x::_,0=>x
 | _::xs,Nat.succ j=>kY xs j
def lA(env:List Int):List (Nat×Int)->Int
 | []=>0
 | (idx,c)::ts=>c*kY env idx+lA env ts
private lemma wZ(b:Nat)(c:Int):
  SL (B80:Int) (fun j=>if j=b then c else 0) (c*(B80:Int)^b) c.natAbs:=by
 induction b with
 | zero=>
  have a:(fun j=>if j=0 then c else 0)=(fun j=>match j with | 0=>c | _+1=>0):=by
   funext j;cases j<;>rfl
  rw[a]
  simpa [Int.natAbs_eq] using SL.step c (SL.done (B:=(B80:Int)) (m:=c.natAbs)) (by rw[Int.abs_eq_natAbs])
 | succ k ih=>
  have a:(fun j=>if j=k+1 then c else 0)=
    (fun j=>match j with | 0=>0 | j+1=>if j=k then c else 0):=by
   funext j;cases j<;>simp
  rw[a]
  have d:c*(B80:Int)^(k+1)=0+(B80:Int)*(c*(B80:Int)^k):=by ring
  rw[d]
  exact SL.step 0 ih (by simp)
private lemma wX(env:List Int)(a:Nat)(c:Int):
  ag8 env (fun j=>if j=a then c else 0)=c*kY env a:=by
 induction env generalizing a with
 | nil=>simp[ag8,kY]
 | cons x xs ih=>
  cases a with
  | zero=>simp[ag8,kY,a8L]
  | succ k=>simp[ag8,kY,ih]
private lemma wQ(k a:Nat):
  ((Nat.shiftLeft k (Nat.mul a SH):Nat):Int)=(k:Int)*(B80:Int)^a:=by
 have b:B80=2^SH:=by decide
 change ((k <<< (a*SH):Nat):Int)=(k:Int)*(B80:Int)^a
 rw[Nat.shiftLeft_eq,b,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow, <- pow_mul,mul_comm SH a]
private lemma w8(env:List Int)(d:List (Nat×Int)):
    ∃ f:Nat->Int,
      SL (B80:Int) f (((Rw d).p:Int)-((Rw d).n:Int)) (Rw d).r /\
      ag8 env f=lA env d:=by
  induction d with
  | nil=>
    exact⟨fun _=>0,by simpa [Rw] using SL.done (B:=(B80:Int)) (m:=0),a8L env⟩
  | cons t d ih=>
    rcases t with ⟨b,c⟩
    obtain⟨f,hf,hev⟩ := ih
    refine⟨fun j=>f j+(if j=b then c else 0), ?_, ?_⟩
    · have a:=hf.add (wZ b c)
      change SL (B80:Int) _ _ _ at a
      have h:Rw ((b,c)::d)=aRa (Rw d) b c:=rfl
      rw[h]
      cases c with
      | ofNat k=>
        dsimp only[aRa]
        have e:(Int.ofNat k).natAbs=k:=rfl
        rw[e] at a
        have l:(((Rw d).p:Int)-((Rw d).n:Int))+(Int.ofNat k)*(B80:Int)^b=
            ((Nat.add (Rw d).p (Nat.shiftLeft k (Nat.mul b SH)):Nat):Int)-((Rw d).n:Int):=by
          rw[Nat.add_eq,Nat.cast_add,wQ,Int.ofNat_eq_natCast];ring
        rw[l] at a
        exact a
      | negSucc k=>
        dsimp only[aRa]
        have e:(Int.negSucc k).natAbs=Nat.succ k:=rfl
        rw[e] at a
        have g:Int.negSucc k=-((Nat.succ k:Nat):Int):=rfl
        have l:(((Rw d).p:Int)-((Rw d).n:Int))+(Int.negSucc k)*(B80:Int)^b=
            ((Rw d).p:Int)-((Nat.add (Rw d).n (Nat.shiftLeft (Nat.succ k) (Nat.mul b SH)):Nat):Int):=by
          rw[g,Nat.add_eq,Nat.cast_add,wQ];ring
        rw[l] at a
        exact a
    ·rw[byD,hev,wX,lA];ring
lemma aks{env:List Int}{a:List (Nat×Int)}(h:lA env a<=0):
  azk env (Rw a):=by
 obtain⟨f,hf,hev⟩ := w8 env a
 exact⟨f,hf,by rw[hev];exact h⟩
private abbrev wu:= @aks
end Core
end Fj
namespace Fj
open ProximityPrize.SubmissionBinaryLower.jZ.jY
section TreeAndEven53
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
inductive O9 where
 | L (w:Nat):O9
 | P (c:Nat):O9
 | Q (s p:Nat):O9
 | B2 (op:Nat)(t:Int)(a b:O9):O9
 | B3 (op:Nat)(t:Int)(a b c:O9):O9
 | B4 (op:Nat)(a b c d:O9):O9
 | B5 (op:Nat)(a b c d e:O9):O9
 | B7 (op:Nat)(a b c d e f g:O9):O9
 | B8 (op:Nat)(a b c d e f g h:O9):O9
def cSD:Nat:=0b1111111111101100
def fkI:KH:=Rw [(0,16),(7,-1)]
def eOL:KH:=Rw [(0,-1),(3,1)]
def eOM:KH:=Rw [(0,-1),(12,1),(11,1)]
def fkJ:KH:=Rw [(12,-1),(1,-1)]
def fkK:KH:=Rw [(4,2),(2,-1),(12,-6),(1,-4)]
def fkG:KH:=Rw [(10,1),(12,-1)]
def fkN:KH:=Rw [(11,4),(12,-3),(10,1),(1,-2),(4,1)]
def eON:KH:=Rw [(0,-1),(5,1),(2,-2),(12,-1)]
def eCu:KH:=Rw [(6,1),(2,-2),(12,-2)]
def eOK:KH:=Rw [(0,-34),(1,8),(4,-4),(12,-31),(5,1),(3,1),(13,-1)]
def fkM:KH:=Rw [(3,1),(2,-1)]
def fkQ:KH:=Rw [(0,-1),(15,1)]
def fkS:KH:=Rw [(15,2),(14,-1)]
def fkT:KH:=Rw [(0,-1),(11,1),(15,1)]
def fkE:KH:=Rw [(11,1),(15,3),(5,-1)]
def fkP:KH:=Rw [(15,1),(1,-1),(12,-1)]
def fkR:KH:=Rw [(15,2),(2,-1),(12,-1)]
def fkO:KH:=Rw [(3,1),(15,1),(2,-1),(12,-1)]
def fkU:KH:=Rw [(6,1),(5,-1)]
def fkF:KH:=Rw [(0,-1),(5,1),(6,-1)]
def fkH:KH:=Rw [(8,1),(7,-1),(9,-1)]
def fkL:KH:=Rw [(0,-170),(1,40),(4,-20),(12,-155),(2,-40),(13,-3),(14,-24),(15,-12)]
def cPS(P:Int):List KH:=
 let a:=if P== 2048 then [Rw [(0,2048),(7,-1)]]
   else [Rw [(0,-P),(7,1)],Rw [(0,P),(7,-1)]]
 a ++ [fkI,eOL,eOM,fkJ,fkK,fkG,fkN,eON,eCu,eOK,
  fkM,fkQ,fkS,fkT,fkE,fkP,fkR,fkO,fkU,fkF,fkH,fkL]
def k2I:KH:=Rw [(8,1)]
def ga6:KH:=Rw [(4,1),(2,-1),(12,-1)]
def jTU:KH:=Rw [(0,-1),(3,1),(12,1),(11,1)]
def jTV:KH:=Rw [(3,1),(11,2),(15,2),(2,-1)]
def jTW:KH:=Rw [(3,1),(11,2),(2,-1),(4,1),(12,-1)]
def jTX:KH:=Rw [(11,2),(1,-1),(12,-1)]
def jTY:KH:=Rw [(1,-1),(4,-1),(12,-1)]
def jTZ:KH:=Rw [(4,2),(12,-2),(5,-1)]
def bl4:List KH:=[k2I,ga6,jTU,jTV,jTW,jTX,jTY,jTZ]
def eaR:KH:=Rw [(7,1),(8,-1)]
def eaS:KH:=Rw [(12,1),(11,1),(3,-1)]
def em9:List KH:=[eaR,eaS,ga6]
def k2O:KH:=Rw [(0,1),(2,1),(4,-1)]
def jbg:KH:=Rw [(4,1),(8,-2),(5,-1),(2,1)]
def jbf:KH:=Rw [(4,-1),(8,2),(5,1),(2,-1)]
def jTR:KH:=Rw [(4,1),(2,-2),(12,-1),(11,4)]
def jTS:KH:=Rw [(0,-2),(4,5),(8,-4),(2,-4),(3,2),(12,-5)]
def jT2:KH:=Rw [(5,3),(12,-3),(3,1),(2,-6),(8,4)]
def jT3:KH:=Rw [(3,1),(10,2),(1,-2),(4,1),(12,-4),(11,4),(5,-1)]
def gzd:KH:=Rw [(0,-104),(1,40),(4,-20),(12,-155),(2,-40),(13,-3),(14,-24),(15,-12)]
def bl3:List KH:=[eaR,eaS,k2O,jbg,jbf,jTR,jTS,jT2,jT3,gzd]
def b9H:KH:=Rw [(11,1)]
def dNP:KH:=Rw [(0,-1),(11,1)]
def dNO:KH:=Rw [(0,1),(11,-1)]
def cBH:KH:=Rw [(0,-1),(5,1)]
def cBG:KH:=Rw [(0,1),(5,-1)]
def eaT:KH:=Rw [(0,1),(2,-1)]
def dHC:KH:=Rw [(0,4),(1,-2),(4,1)]
def ayY:KH:=Rw [(14,1)]
def cKN:KH:=Rw [(15,1)]
def cKM:KH:=Rw [(3,1)]
def eaU:KH:=Rw [(0,2),(2,-1)]
def gzh:KH:=Rw [(0,1),(4,1)]
def gzf:KH:=Rw [(0,5),(1,-2),(4,1)]
def hyB:KH:=Rw [(4,1)]
def hyA:KH:=Rw [(0,1),(15,-1)]
def f2W:KH:=Rw [(0,2),(14,-1)]
def f2X:KH:=Rw [(0,-2),(2,1)]
def f2Y:KH:=Rw [(0,4),(2,-1)]
def f2Z:KH:=Rw [(0,-1),(4,1)]
def f3a:KH:=Rw [(0,5),(5,-1)]
def f3b:KH:=Rw [(0,1),(1,-1)]
def f3c:KH:=Rw [(0,-60),(1,40),(5,5),(13,-1)]
def aSp:KH:=Rw [(0,2),(14,-1)]
def hyy:KH:=Rw [(0,3),(5,-1)]
def gze:KH:=Rw [(0,2),(2,-1),(12,-1)]
def gzc:KH:=Rw [(0,1),(1,-1),(12,-1)]
def bix:KH:=Rw [(1,40),(4,-20),(5,5),(3,5),(14,-18),(15,10),(13,-1)]
def gzb:KH:=Rw [(0,-28),(1,40),(4,-20),(5,5),(3,5),(14,-4),(15,10),(12,48),(13,-1)]
def ga4:KH:=Rw [(4,-1)]
def gzi:KH:=Rw [(0,1),(4,1)]
def gzg:KH:=Rw [(11,1),(1,-1),(4,-1)]
def chZ:KH:=Rw [(1,1),(2,-1),(4,1)]
def chY:KH:=Rw [(1,-1),(2,1),(4,-1)]
def k2J:KH:=Rw [(7,1),(1,-2),(2,2),(4,-2)]
def k2K:KH:=Rw [(7,1),(1,2),(2,-2),(4,2)]
def gaT:KH:=Rw [(0,-33),(1,8),(4,-4),(5,1),(3,1),(12,-31)]
def gaU:KH:=Rw [(0,-104),(1,40),(4,-20),(5,15),(3,5),(2,-40),(13,-3),(12,-93)]
def jT4:KH:=Rw [(4,5),(8,-4),(2,-4),(12,-7),(14,-2)]
def aIX:KH:=Rw [(8,1),(7,-1)]
def aIW:KH:=Rw [(8,-1),(7,1)]
def dHE:KH:=Rw [(8,1),(7,-2)]
def dHD:KH:=Rw [(8,-1),(7,2)]
def dNN:KH:=Rw [(9,1),(8,-1)]
def dNM:KH:=Rw [(9,-1),(8,1)]
def dHG:KH:=Rw [(8,1),(7,-3)]
def dHF:KH:=Rw [(8,-1),(7,3)]
def dHB:KH:=Rw [(8,2),(9,-3)]
def dNK:KH:=Rw [(7,4),(8,-1)]
def dNL:KH:=Rw [(7,4),(9,-1)]
def cBI:KH:=Rw [(1,1),(5,-1),(4,2)]
def bJz:KH:=Rw [(0,1),(5,1),(4,-2),(1,-1)]
def bJA:KH:=Rw [(2,1),(4,2),(5,-2)]
def gaV:KH:=Rw [(0,-76),(1,40),(4,-20),(5,-10),(3,5),(12,-2),(11,-20),(13,-2)]
def gaW:KH:=Rw [(0,-76),(1,40),(4,60),(5,-30),(3,5),(12,-42),(13,-2)]
def gaX:KH:=Rw [(0,-76),(1,40),(4,-20),(5,30),(3,5),(12,-42),(2,-60),(13,-2)]
def gaY:KH:=Rw [(0,-46),(1,40),(4,100),(5,-80),(3,5),(12,-42),(2,40),(13,-2)]
def gaZ:KH:=Rw [(0,-36),(1,40),(4,80),(5,-70),(3,5),(12,-42),(2,40),(13,-2)]
def cvQ:KH:=Rw [(0,-1),(5,1)]
def cvP:KH:=Rw [(0,2),(5,-1)]
def ga0:KH:=Rw [(0,-66),(1,40),(4,-20),(5,-10),(3,50),(12,-2),(11,-20),(13,-2)]
def f2Q:KH:=Rw [(0,-66),(1,40),(4,60),(5,-30),(3,30),(12,-42),(13,-2)]
def f2R:KH:=Rw [(0,-66),(1,40),(4,20),(5,-10),(3,30),(12,-42),(2,-20),(13,-2)]
def ga1:KH:=Rw [(0,-66),(1,40),(4,-20),(5,30),(3,50),(12,-42),(2,-60),(13,-2)]
def ga2:KH:=Rw [(0,-396),(1,240),(4,120),(5,-40),(3,200),(12,-272),(2,-160),(13,-12)]
def ga3:KH:=Rw [(0,-772),(1,480),(4,160),(5,-40),(3,400),(12,-504),(2,-320),(13,-24)]
def f2S:KH:=Rw [(0,-76),(1,40),(4,-20),(5,-10),(3,50),(12,-2),(11,-20),(13,-2)]
def r_z81_2:KH:=Rw [(0,-121),(1,40),(4,-20),(5,20),(3,50),(12,-2),(11,-20),(13,-2),(2,-30)]
def fTN:KH:=Rw [(0,-76),(1,40),(4,60),(5,-30),(3,30),(12,-42),(13,-2)]
def r_z81_3a:KH:=Rw [(0,-121),(1,40),(4,60),(3,30),(12,-42),(13,-2),(2,-30)]
def fTO:KH:=Rw [(0,-76),(1,40),(4,20),(5,-10),(3,30),(12,-42),(2,-20),(13,-2)]
def r_z81_3b:KH:=Rw [(0,-121),(1,40),(4,20),(5,20),(3,30),(12,-42),(2,-50),(13,-2)]
def f2T:KH:=Rw [(0,-76),(1,40),(4,-20),(5,30),(3,50),(12,-42),(2,-60),(13,-2)]
def r_z81_4:KH:=Rw [(0,-121),(1,40),(4,-20),(5,60),(3,50),(12,-42),(2,-90),(13,-2)]
def f2U:KH:=Rw [(0,-456),(1,240),(4,120),(5,-40),(3,200),(12,-272),(2,-160),(13,-12)]
def r_z81_5:KH:=Rw [(0,-726),(1,240),(4,120),(5,140),(3,200),(12,-272),(2,-340),(13,-12)]
def f2V:KH:=Rw [(0,-892),(1,480),(4,160),(5,-40),(3,400),(12,-504),(2,-320),(13,-24)]
def r_z81_6:KH:=Rw [(0,-1432),(1,480),(4,160),(5,320),(3,400),(12,-504),(2,-680),(13,-24)]
def f2O:KH:=Rw [(2,-2),(4,1),(3,-1),(5,1)]
def cvR:KH:=Rw [(0,-1),(3,2),(11,1),(12,-2),(2,-2),(4,1),(5,1)]
def dDt:KH:=Rw [(0,-51),(1,40),(4,0),(5,10),(3,0),(12,-42),(2,-40),(13,-2)]
def f2P:KH:=Rw [(0,2),(3,-3),(11,-1),(12,2)]
def cvS:KH:=Rw [(0,1),(2,2),(4,-1),(3,-2),(5,-1),(11,-1),(12,2)]
def dDu:KH:=Rw [(0,-31),(1,40),(4,-20),(5,-10),(3,-40),(12,-2),(11,-20),(13,-2)]
def dDv:KH:=Rw [(0,1),(2,2),(4,-1),(3,1),(5,-1)]
def dDw:KH:=Rw [(0,-1),(3,3),(11,1),(12,-2)]
def dDx:KH:=Rw [(0,-25),(1,40),(4,-20),(5,5),(3,40),(12,-21),(13,-1)]
def dDy:KH:=Rw [(0,-41),(1,40),(5,10),(12,-42),(2,-40),(13,-2)]
def dDz:KH:=Rw [(0,-21),(1,40),(4,-20),(5,-10),(3,-40),(12,-2),(11,-20),(13,-2)]
def dDs:KH:=Rw [(5,1)]
def f2H:KH:=Rw [(0,1),(5,-1)]
def f2I:KH:=Rw [(0,2),(3,-1)]
def f2J:KH:=Rw [(0,-1),(3,1)]
def f2K:KH:=Rw [(0,1),(12,-1)]
def hyz:KH:=Rw [(12,1)]
def f2M:KH:=Rw [(5,1),(2,-2),(4,1)]
def f2L:KH:=Rw [(0,1),(2,2),(4,-1),(5,-1)]
def fTM:KH:=Rw [(0,-152),(1,80),(4,5),(5,40),(13,-4),(2,-90)]
private lemma wV{k r e w a H G c b v i p T u z L n:Int}
    (h:uba k r e w a H G c b v i p T u z L n)(q:High53 k r e w a H G b v i):
    (2<=T/\40*k-20*w+5*a+5*e-18*T+10*u<=p) \/
    (1<=a) \/
    (T<=0/\a<=0/\3*e+v-2*i<=2*r-w+1+e-a /\
      5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(2*r-w+1+e-a)<=2*p) \/
    (T<=0/\a<=0/\2*r-w+1+e-a<=3*e+v-2*i /\
      5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(3*e+v-2*i)<=2*p):=by
  rcases h.fix with t | ⟨t,_,g⟩
  · right
    by_cases m:1<=a
    ·exact .inl m
    right
    have f:a<=0:=by omega
    have j:a≠1:=by omega
    obtain⟨l,_⟩ := h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.OY.1)
    unfold ProximityPrize.SubmissionBinaryLower.ubQ.uct.byV at l
    rw[if_pos j] at l
    rcases le_total (3*e+v-2*i) (2*r-w+1+e-a) with d | d
    ·left;rw[max_eq_left d] at l;exact⟨t,f,d,by omega⟩
    ·right;rw[max_eq_right d] at l;exact⟨t,f,d,by omega⟩
  ·exact .inl ⟨t,by omega⟩
private lemma wW{k r e w a H G c b v i p T u z L s:Int}
    (h:uba k r e w a H G c b v i p T u z L s)(q:High53 k r e w a H G b v i):
    (2<=T/\40*k-20*w+5*a+5*e-18*T+10*u<=p) \/
    (e<=0)\/(2<=e)\/(1<=i)\/(a<=1)\/(a<=2*r-w) \/
    (T<=0/\e<=1/\i<=0/\2<=a/\2*r-w+1<=a /\
      80*k+5*w+40*a<=4*p+90*r+152):=by
  rcases h.fix with t | ⟨t,_,g⟩
  · right
    by_cases f:e<=0
    ·exact .inl f
    right
    by_cases l:2<=e
    ·exact .inl l
    right
    by_cases n:1<=i
    ·exact .inl n
    right
    by_cases d:a<=1
    ·exact .inl d
    right
    by_cases o:a<=2*r-w
    ·exact .inl o
    right
    have j:e=1:=by have:=h.q.he.1;omega
    have m:i=0:=by have:=h.q.hi;omega
    obtain⟨_,_,h3⟩ := h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.OY.1)
    exact⟨t,by omega,by omega,by omega,by omega,h3 j m oT oT⟩
  ·exact .inl ⟨t,by omega⟩
inductive fPv where
 | zero | small | main
 deriving DecidableEq
def aep:List KH->List KH->List KH
 | [],ctx=>ctx
 | r::rs,ctx=>r::aep rs ctx
lemma aaz{env:List Int}: ∀ {rs ctx:List KH},ama env rs->ama env ctx->ama env (aep rs ctx)
 | [],_,_,hctx=>hctx
 | _::_,_,⟨hr,hrs⟩,hctx=>⟨hr,aaz hrs hctx⟩
def agU(fld:fPv)(j:List KH):O9->Bool
 | .L w=>btg 15 cSD j w
 | .P c=>esH 15 cSD j c
 | .Q s p=>esI 15 cSD j s p
 | .B2 op t a b=>
  if op < 15 then
   let k:=Nat.add op 1
   agU fld (Rw [(0,-t),(k,1)]::j) a &&
   agU fld (Rw [(0,t+1),(k,-1)]::j) b
  else if op== 30 then
   agU fld (Rw [(0,-(2*t)),(2,1),(3,-1)]::j) a &&
   agU fld (Rw [(0,2*t+2),(2,-1),(3,1)]::j) b
  else if op== 31 then
   agU fld (Rw [(0,-(2*t)),(6,1)]::j) a &&
   agU fld (Rw [(0,2*t+2),(6,-1)]::j) b
  else if op== 32 then
   agU fld (Rw [(0,-(4*t)),(14,1),(15,-2)]::j) a &&
   agU fld (Rw [(0,4*t+4),(14,-1),(15,2)]::j) b
  else if op== 33 then
   agU fld (b9H::j) a &&
   agU fld (aep [dNP,dNO,cBH,cBG,eaT,dHC,ayY,cKN] j) b
  else if op== 34 then
   agU fld (cKN::j) a &&
   agU fld (aep [hyA,aSp,hyy,gze,gzc] j) b
  else if op== 35 then
   agU fld (ayY::j) a &&
   agU fld (aep [aSp,b9H,bix] j) b
  else if op== 36 then
   agU fld (ayY::j) a &&
   agU fld (aep [aSp,gzb] j) b
  else if op== 40 then
   agU fld (Rw [(1,2),(2,-2),(4,2),(7,-t)]::j) a &&
   agU fld (Rw [(1,-2),(2,2),(4,-2),(7,t+1)]::j) b
  else if op== 41 && fld== .zero then
   agU fld (ga4::j) a &&
   agU fld (aep [gzi,gzg] j) b
  else if op== 42 && fld== .zero then
   agU fld (b9H::j) a &&
   agU fld (aep [dNP,dNO,cBH,cBG,eaT,dHC,ayY,cKN,cKM,eaU,hyB] j) b
  else if op== 48 && fld != .zero then
   agU fld (Rw [(7,-t),(8,1)]::j) a &&
   agU fld (Rw [(7,t+1),(8,-1)]::j) b
  else if op== 49 && fld== .zero then
   agU fld (b9H::j) a &&
   agU fld (aep [gzh,cKM,gzf,eaU,cBH,cBG] j) b
  else false
 | .B3 op t a b c=>
  if op== 0 && fld== .zero then
   agU fld (aep [chZ,chY] j) a &&
   agU fld (k2J::j) b &&
   agU fld (k2K::j) c
  else if op== 1 && fld== .main then
   agU fld (jT4::j) a &&
   agU fld (Rw [(0,-(4*t)),(5,1)]::j) b &&
   agU fld (Rw [(0,4*t+4),(5,-1)]::j) c
  else if op== 2 && fld== .zero then
   agU fld (gaT::j) a &&
   agU fld (aep [aSp,bix] j) b &&
   agU fld (gaU::j) c
  else false
 | .B4 op a b c d=>
  if op== 0 && fld != .zero then
   agU fld (aep [aIX,aIW] j) a &&
   agU fld (aep [dHE,dHD,dNN,dNM] j) b &&
   agU fld (aep [dHG,dHF,dHB] j) c &&
   agU fld (aep [dNK,dNL] j) d
  else if op== 1 && fld== .main then
   agU fld (aep [aSp,bix] j) a &&
   agU fld (cvQ::j) b &&
   agU fld (aep [ayY,cvP,cvR,dDy] j) c &&
   agU fld (aep [ayY,cvP,cvS,dDz] j) d
  else if op== 2 && fld== .main then
   agU fld (aep [aSp,bix] j) a &&
   agU fld (f2H::j) b &&
   agU fld (aep [ayY,dDs,cvR,dDy] j) c &&
   agU fld (aep [ayY,dDs,cvS,dDz] j) d
  else false
 | .B5 op a b c d e=>
  if op== 0 && fld== .main then
   agU fld (aep [aSp,bix] j) a &&
   agU fld (aep [ayY,f2O,cvR,dDt] j) b &&
   agU fld (aep [ayY,f2P,cvS,dDu] j) c &&
   agU fld (aep [ayY,dDv,dDw,dDx,dDt] j) d &&
   agU fld (aep [ayY,dDv,dDw,dDx,dDu] j) e
  else if op== 1 && fld== .zero then
   agU fld (f2W::j) a &&
   agU fld (f2X::j) b &&
   agU fld (f2Y::j) c &&
   agU fld (f2Z::j) d &&
   agU fld (aep [f3a,f3b,f3c] j) e
  else false
 | .B7 op a b c d e f g=>
  if op== 0 && fld== .zero then
   agU fld (aep [aSp,bix] j) a &&
   agU fld (aep [ayY,cBI] j) b &&
   agU fld (aep [ayY,bJz,bJA,gaV] j) c &&
   agU fld (aep [ayY,bJz,bJA,gaW] j) d &&
   agU fld (aep [ayY,bJz,bJA,gaX] j) e &&
   agU fld (aep [ayY,bJz,bJA,gaY] j) f &&
   agU fld (aep [ayY,bJz,bJA,gaZ] j) g
  else if op== 1 && fld== .zero then
   agU fld (aSp::j) a &&
   agU fld (cBI::j) b &&
   agU fld (f2S::j) c &&
   agU fld (aep [fTN,fTO] j) d &&
   agU fld (f2T::j) e &&
   agU fld (f2U::j) f &&
   agU fld (f2V::j) g
  else if op== 2 && fld== .main then
   agU fld (aep [aSp,bix] j) a &&
   agU fld (cKM::j) b &&
   agU fld (f2I::j) c &&
   agU fld (f2K::j) d &&
   agU fld (cvQ::j) e &&
   agU fld (f2M::j) f &&
   agU fld (aep [ayY,f2J,hyz,cvP,f2L,fTM] j) g
  else false
 | .B8 op a b c d e f g h=>
  if op== 0 && fld== .zero then
   agU fld (aSp::j) a &&
   agU fld (cBI::j) b &&
   agU fld (cvQ::j) c &&
   agU fld (ga0::j) d &&
   agU fld (aep [f2Q,f2R] j) e &&
   agU fld (ga1::j) f &&
   agU fld (ga2::j) g &&
   agU fld (ga3::j) h
  else false
def bOj(d:jA)(f:Bool):KH:=
 let h:=if f then d.e+d.j else d.e
 Rw [(0,1),(1,d.k),(2,d.r),(3,h),(4,d.w),(6,d.a),(8,d.g),
  (9,d.c),(10,d.b-d.n),(11,d.v),(12,d.n),(13,d.p),
  (14,2*d.a+d.t),(15,-d.r-d.w-2*d.a)]
def cqW(P:Int)(d:jA)(e c b:O9):Bool:=
 let a:=cPS P
 agU .zero (bOj d false::aep bl4 a) e &&
 agU .small (bOj d true::aep em9 a) c &&
 agU .main (bOj d true::aep bl3 a) b
private lemma w9{k r e w a H G c b v i p T u:Int}
    (t:0<=r)(o:0<=e)(l:0<=a)(d:0<=a-a % 2)
    (g:0<=H)(f:0<=G)(n:0<=c)(m:0<=b)
    (y:0<=v)(q:0<=i)(s:0<=p)(j:0<=T)(x:0<=u):
    bt8 [k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u] (Nat.shiftRight cSD 1):=by
  refine⟨fun h=>absurd h oQ,fun _=>t,fun _=>o,
          fun h=>absurd h oQ,fun _=>l,fun _=>d,
          fun _=>g,fun _=>f,fun _=>n,fun _=>m,fun _=>y,fun _=>q,
          fun _=>s,fun _=>j,fun _=>x,trivial⟩
private lemma wB{k r e w a H G c b v i p T u z L t P:Int}
    (h:uba k r e w a H G c b v i p T u z L t)(f:ubJ P H):
    ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u] (cPS P):=by
  obtain⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩ := h.aCM
  have hH:=h.q.hH
  have n:=h.q.he.2
  have o:=h.q.hv.2
  have hK:=h.q.hK
  have hs:=h.q.hs
  have bi:=h.bi
  have so:=h.so
  have s:=h.limit
  have l:=h.bGs
  have m:=h.pay.floor
  have d:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u]
      [fkI,eOL,eOM,fkJ,fkK,fkG,fkN,eON,eCu,eOK,
       fkM,fkQ,fkS,fkT,fkE,fkP,fkR,fkO,fkU,fkF,fkH,fkL]:=by
    refine⟨wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),trivial⟩
  unfold cPS
  unfold ubJ at f
  by_cases g:P=2048
  · subst g
    simp only[↓reduceIte] at f
    simp only[beq_self_eq_true, ↓reduceIte,List.cons_append,List.nil_append]
    exact⟨wu (by simp[lA,kY];omega),d⟩
  · have j:(P== 2048)=false:=beq_false_of_ne g
    simp only[j,Bool.false_eq_true, ↓reduceIte,List.cons_append,List.nil_append]
    simp only[g, ↓reduceIte] at f
    exact⟨wu (by simp[lA,kY];omega),
           wu (by simp[lA,kY];omega),d⟩
private lemma wE{k r e w a H G c b v i p T u:Int}{fld:fPv}
    (h:uba k r e w a H G c b v i p T u 0 0 0)
    (wb:H∣2*(k-r+w))
    (wa:0<=G)
    (l:match fld with
      | .zero=>G=0/\aUU k r e w v i/\TU.even.zero H (k-r+w) 0 0 0 0
      | .small=>H<=G
      | .main=>dxu k r e w a H G b v i T)
    (E:O9):
    ∀ (s:List KH),
      ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u] s ->
      agU fld s E=true->False:=by
  have I:bt8 [k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u] (Nat.shiftRight cSD 1):=by
    obtain⟨_,un,_,_,_,_,_,_,_,yn,_,_,_,_⟩ := h.aCM
    exact w9 h.q.hr h.q.he.1 h.q.ha yn (by have:=h.q.hH;omega) wa
      h.q.hc h.b0 h.q.hv.1 h.q.hi h.pay.pos h.pay.OY.1 un
  induction E with
  | L wpack=>
    intro s f d
    exact dwc f I d
  | P code=>
    intro s f d
    exact fEZ f I d
  | Q sp pp=>
    intro s f d
    exact fE0 f I d
  | B2 op t ta tb iha ihb=>
    intro s f d
    unfold agU at d
    by_cases o:op < 15
    · simp only[o, ↓reduceIte,Bool.and_eq_true] at d
      set wd:=Nat.add op 1
      rcases le_or_gt (kY [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u] wd) t with wf | we
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[o,Bool.false_eq_true, ↓reduceIte] at d
    by_cases K:(op== 30)=true
    · simp only[K, ↓reduceIte,Bool.and_eq_true] at d
      rcases ubS h.q.hp oQ t with g | j
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[K,Bool.false_eq_true, ↓reduceIte] at d
    by_cases M:(op== 31)=true
    · simp only[M, ↓reduceIte,Bool.and_eq_true] at d
      rcases a2L a t with g | j
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[M,Bool.false_eq_true, ↓reduceIte] at d
    by_cases N:(op== 32)=true
    · simp only[N, ↓reduceIte,Bool.and_eq_true] at d
      rcases ubS h.fjz oQ t with g | j
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[N,Bool.false_eq_true, ↓reduceIte] at d
    by_cases O:(op== 33)=true
    · simp only[O, ↓reduceIte,Bool.and_eq_true] at d
      rcases h.alj with g | ⟨g,j,x,z,J,h6⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[O,Bool.false_eq_true, ↓reduceIte] at d
    by_cases R:(op== 34)=true
    · simp only[R, ↓reduceIte,Bool.and_eq_true] at d
      rcases h.bH7 with g | ⟨g,j,x,z,J⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[R,Bool.false_eq_true, ↓reduceIte] at d
    by_cases S:(op== 35)=true
    · simp only[S, ↓reduceIte,Bool.and_eq_true] at d
      rcases h.fix with g | ⟨g,j,x⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[S,Bool.false_eq_true, ↓reduceIte] at d
    by_cases U:(op== 36)=true
    · simp only[U, ↓reduceIte,Bool.and_eq_true] at d
      rcases h.btz with g | ⟨g,j⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[U,Bool.false_eq_true, ↓reduceIte] at d
    by_cases V:(op== 40)=true
    · simp only[V, ↓reduceIte,Bool.and_eq_true] at d
      rcases ubV wb (by have:=h.q.hH;omega) t with g | j
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];linarith),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];linarith),f⟩
    simp only[V,Bool.false_eq_true, ↓reduceIte] at d
    by_cases B:((op== 41) && (fld== .zero))=true
    · simp only[B, ↓reduceIte,Bool.and_eq_true] at d
      have m:fld= .zero:=by simp at B;exact B.2
      subst m
      rcases l with ⟨n,hz,_⟩
      subst n
      rcases h.neg hz with g | ⟨g,j⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[B,Bool.false_eq_true, ↓reduceIte] at d
    by_cases C:((op== 42) && (fld== .zero))=true
    · simp only[C, ↓reduceIte,Bool.and_eq_true] at d
      have m:fld= .zero:=by simp at C;exact C.2
      subst m
      rcases l with ⟨n,hz,_⟩
      subst n
      rcases h.alj with g | ⟨g,j,x,z,J,h6⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · obtain⟨he0,hr2,hw0,_⟩ := hz.hv g
        apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[C,Bool.false_eq_true, ↓reduceIte] at d
    by_cases W:((op== 48) && (fld != .zero))=true
    · simp only[W, ↓reduceIte,Bool.and_eq_true] at d
      rcases ubV h.hg (by have:=h.q.hH;omega) t with g | j
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];linarith),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];linarith),f⟩
    simp only[W,Bool.false_eq_true, ↓reduceIte] at d
    by_cases D:((op== 49) && (fld== .zero))=true
    . simp only[D, ↓reduceIte,Bool.and_eq_true] at d
      have m:fld= .zero:=by simp at D;exact D.2
      subst m
      rcases l with ⟨n,_,_⟩
      rcases h.pay.three78 n with g|⟨g,j,x,z,J,h6⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[D,Bool.false_eq_true, ↓reduceIte] at d
  | B3 op t ta tb tc iha ihb ihc=>
    intro s f d
    unfold agU at d
    by_cases o:((op== 0) && (fld== .zero))=true
    · simp only[o, ↓reduceIte,Bool.and_eq_true] at d
      have m:fld= .zero:=by simp at o;exact o.2
      subst m
      rcases l with ⟨n,_,A⟩
      change k-r+w=0\/H<=2*(k-r+w)\/2*(k-r+w) <=-H at A
      rcases A with hc | hc | hc
      · apply iha _ _ d.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihb _ _ d.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihc _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[o,Bool.false_eq_true, ↓reduceIte] at d
    by_cases g:((op== 1) && (fld== .main))=true
    · simp only[g, ↓reduceIte,Bool.and_eq_true] at d
      have y:fld= .main:=by simp at g;exact g.2
      subst y
      rcases l.gbH t h.q.hi h.q.he.1 h.pay.OY.1 with hs | hs | hs
      ·apply iha _ _ d.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihc _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[g,Bool.false_eq_true, ↓reduceIte] at d
    by_cases j:((op== 2) && (fld== .zero))=true
    · simp only[j, ↓reduceIte,Bool.and_eq_true] at d
      have m:fld= .zero:=by simp at j;exact j.2
      subst m
      rcases l with ⟨n,_,_⟩
      subst n
      rcases h.ceM with o | ⟨g,j⟩ | x
      ·apply iha _ _ d.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihc _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[j,Bool.false_eq_true, ↓reduceIte] at d
  | B4 op ta tb tc td iha ihb ihc ihd=>
    intro s f d
    unfold agU at d
    by_cases o:((op== 0) && (fld != .zero))=true
    · simp only[o, ↓reduceIte,Bool.and_eq_true] at d
      have wc:H<=G:=by
        cases fld with
        | zero=>simp at o
        | small=>exact l
        | main=>exact l.hi
      rcases h.bucket wc with hb | ⟨hb,hc⟩ | ⟨hb,hc⟩ | ⟨hb,hc⟩
      · apply iha _ _ d.1.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihb _ _ d.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihc _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihd _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[o,Bool.false_eq_true, ↓reduceIte] at d
    by_cases g:((op== 1) && (fld== .main))=true
    · simp only[g, ↓reduceIte,Bool.and_eq_true] at d
      have y:fld= .main:=by simp at g;exact g.2
      subst y
      rcases h.ueM l.toHigh53 with ⟨g,j⟩ | g | ⟨g,j,x,z⟩ | ⟨g,j,x,z⟩
      · apply iha _ _ d.1.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihb _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihc _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihd _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[g,Bool.false_eq_true, ↓reduceIte] at d
    by_cases j:((op== 2) && (fld== .main))=true
    · simp only[j, ↓reduceIte,Bool.and_eq_true] at d
      have y:fld= .main:=by simp at j;exact j.2
      subst y
      rcases wV h l.toHigh53 with ⟨g,j⟩ | g | ⟨g,j,x,z⟩ | ⟨g,j,x,z⟩
      · apply iha _ _ d.1.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihb _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihc _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihd _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[j,Bool.false_eq_true, ↓reduceIte] at d
  | B5 op ta tb tc td te iha ihb ihc ihd ihe=>
    intro s f d
    unfold agU at d
    by_cases o:((op== 0) && (fld== .main))=true
    · simp only[o, ↓reduceIte,Bool.and_eq_true] at d
      have y:fld= .main:=by simp at o;exact o.2
      subst y
      rcases h.ubv l.toHigh53 with ⟨g,j⟩ | ⟨g,j,x,z⟩ | ⟨g,j,x,z⟩ | ⟨g,j,x,z,J⟩ | ⟨g,j,x,z,J⟩
      · apply iha _ _ d.1.1.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihb _ _ d.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihc _ _ d.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihd _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihe _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[o,Bool.false_eq_true, ↓reduceIte] at d
    by_cases D:((op== 1) && (fld== .zero))=true
    . simp only[D, ↓reduceIte,Bool.and_eq_true] at d
      have m:fld= .zero:=by simp at D;exact D.2
      subst m
      rcases l with ⟨n,_,_⟩
      subst n
      have F:2<=T\/r<=2\/4<=r\/w<=1\/(5<=a/\1<=k/\40*k+5*a-60<=p):=by
        have hh:=h.pay.cx6 rfl
        have:=h.pay.OY.1
        obtain⟨_,par,_⟩ := h.pay.OY
        by_cases t:T=0
        · by_cases r3:r=3
          · by_cases w2:2<=w
            ·exact .inr (.inr (.inr (.inr (hh t r3 w2))))
            omega
          omega
        omega
      rcases F with g | g | g | g | ⟨g,j,x⟩
      . apply iha _ _ d.1.1.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      . apply ihb _ _ d.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      . apply ihc _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      . apply ihd _ _ d.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihe _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[D,Bool.false_eq_true, ↓reduceIte] at d
  | B7 op ta tb tc td te tf tg iha ihb ihc ihd ihe ihf ihg=>
    intro s f d
    unfold agU at d
    by_cases o:((op== 0) && (fld== .zero))=true
    · simp only[o, ↓reduceIte,Bool.and_eq_true] at d
      have m:fld= .zero:=by simp at o;exact o.2
      subst m
      rcases l with ⟨n,_,_⟩
      subst n
      rcases h.ucJ with ⟨g,j⟩ | ⟨g,j⟩ | ⟨g,j,x,z⟩ | ⟨g,j,x,z⟩ | ⟨g,j,x,z⟩ | ⟨g,j,x,z⟩ | ⟨g,j,x,z⟩
      · apply iha _ _ d.1.1.1.1.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihb _ _ d.1.1.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihc _ _ d.1.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihd _ _ d.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihe _ _ d.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihf _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihg _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[o,Bool.false_eq_true, ↓reduceIte] at d
    by_cases g:((op== 1) && (fld== .zero))=true
    · simp only[g, ↓reduceIte,Bool.and_eq_true] at d
      have m:fld= .zero:=by simp at g;exact g.2
      subst m
      rcases l with ⟨n,_,_⟩
      subst n
      rcases h.cfj with g | g | g | ⟨g,j⟩ | g | g | g
      ·apply iha _ _ d.1.1.1.1.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.1.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihc _ _ d.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihd _ _ d.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihe _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihf _ _ d.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihg _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[g,Bool.false_eq_true, ↓reduceIte] at d
    by_cases j:((op== 2) && (fld== .main))=true
    · simp only[j, ↓reduceIte,Bool.and_eq_true] at d
      have y:fld= .main:=by simp at j;exact j.2
      subst y
      rcases wW h l.toHigh53 with ⟨g,j⟩ | g | g | g | g | g | ⟨g,j,x,z,J,h6⟩
      · apply iha _ _ d.1.1.1.1.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihb _ _ d.1.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihc _ _ d.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihd _ _ d.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihe _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihf _ _ d.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihg _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[j,Bool.false_eq_true, ↓reduceIte] at d
  | B8 op ta tb tc td te tf tg th iha ihb ihc ihd ihe ihf ihg ihh=>
    intro s f d
    unfold agU at d
    by_cases o:((op== 0) && (fld== .zero))=true
    · simp only[o, ↓reduceIte,Bool.and_eq_true] at d
      have m:fld= .zero:=by simp at o;exact o.2
      subst m
      rcases l with ⟨n,_,_⟩
      subst n
      rcases h.ucM with g | g | g | g | ⟨g,j⟩ | g | g | g
      ·apply iha _ _ d.1.1.1.1.1.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.1.1.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihc _ _ d.1.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihd _ _ d.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihe _ _ d.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihf _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihg _ _ d.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihh _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[o,Bool.false_eq_true, ↓reduceIte] at d
lemma icE(P:Int)(d:jA)(A z y:O9)
    (n:cqW P d A z y=true):aeO P d:=by
  unfold cqW at n
  simp only[Bool.and_eq_true] at n
  constructor
  · intro k r e w a H c b v i p T u h o l t s
    by_contra j
    have g:azk [1,k,r,e,w,a,a-a % 2,H,0,c,b,v,i,p,T,u] (bOj d false):=by
      refine aks ?_
      simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add] at j
      simp only[bOj,lA,kY,Bool.false_eq_true, ↓reduceIte]
      linarith
    obtain⟨n1,n2,n3,n4,n5,n6,_⟩ := h.noG t
    have C:=t.hw
    have m:ama [1,k,r,e,w,a,a-a % 2,H,0,c,b,v,i,p,T,u] bl4:=by
      unfold bl4
      exact⟨wu (by simp[lA,kY]),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),trivial⟩
    apply wE (fld:= .zero) h l le_rfl ⟨rfl,t,s⟩ A _ _ n.1.1
    exact⟨g,aaz m (wB h o)⟩
  · intro k r e w a H G c b v i p T u h o l x I hw
    by_contra j
    have g:azk [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u] (bOj d true):=by
      refine aks ?_
      simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add] at j
      simp only[bOj,lA,kY, ↓reduceIte]
      linarith
    have m:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u] em9:=by
      unfold em9
      exact⟨wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),trivial⟩
    apply wE (fld:= .small) h l (by have:=h.q.hH;omega) x z _ _ n.1.2
    exact⟨g,aaz m (wB h o)⟩
  · intro k r e w a H G c b v i p T u h o l f
    by_contra j
    have g:azk [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u] (bOj d true):=by
      refine aks ?_
      simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add] at j
      simp only[bOj,lA,kY, ↓reduceIte]
      linarith
    have x:=f.hi
    have I:=f.src
    have hw:=f.hw
    have B:=f.eq
    have D:=f.w2
    have E:=f.w5
    obtain⟨lm,la,lb⟩ := h.amH f.toHigh53
    have m:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u] bl3:=by
      unfold bl3
      exact⟨wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),
       wu (by simp[lA,kY];omega),trivial⟩
    apply wE (fld:= .main) h l (by have:=h.q.hH;omega) f y _ _ n.2
    exact⟨g,aaz m (wB h o)⟩
end TreeAndEven53
end Fj
namespace Fj
open ProximityPrize.SubmissionBinaryLower.jZ.jY
section Full24AndRules53
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
def cSE:Nat:=0x00C1FFEC
def k2M:KH:=Rw [(7,-1),(17,-1)]
def k2N:KH:=Rw [(7,-2),(18,-1)]
def k2P:KH:=Rw [(2,2),(4,-1),(12,2),(11,-4),(15,-1),(23,-1)]
def jbe:KH:=Rw [(4,1),(2,-1)]
def jbb:KH:=Rw [(3,1),(1,-2),(4,2),(12,-4),(11,4),(10,1),(2,-1)]
def jbc:KH:=Rw [(8,1),(2,-1)]
def jbd:KH:=Rw [(7,1),(3,1),(2,-1)]
def jTN:KH:=Rw [(8,2),(12,-1),(2,-1)]
def jTO:KH:=Rw [(8,2),(5,1),(4,-1),(2,-1)]
def jTP:KH:=Rw [(1,4),(2,-4),(4,4),(7,-1)]
def jbi:KH:=Rw [(1,4),(2,-4),(4,4),(7,-2)]
def jbh:KH:=Rw [(1,-4),(2,4),(4,-4),(7,2)]
def a1z:KH:=Rw [(17,-1)]
def jTQ:KH:=Rw [(7,3),(1,-4),(2,4),(4,-4)]
def jbm:KH:=Rw [(1,1),(2,-1),(4,1)]
def jbl:KH:=Rw [(1,-1),(2,1),(4,-1)]
def jbk:KH:=Rw [(4,3),(2,-2),(12,-3),(11,4)]
def jbj:KH:=Rw [(11,2),(2,-1)]
def bSy:KH:=Rw [(7,-1),(18,-1)]
def jbn:KH:=Rw [(24,1),(7,-1),(17,-1)]
def jbo:KH:=Rw [(24,1),(7,-2),(18,-1)]
def jT0:KH:=Rw [(5,4),(8,8),(4,-4),(2,-4),(24,-1)]
def jT1:KH:=Rw [(8,4),(2,-2),(12,-2),(24,-1)]
def jT5:KH:=Rw [(24,1),(8,-4),(7,1)]
def jbp:KH:=Rw [(8,4),(17,-1)]
def jbq:KH:=Rw [(8,4),(24,-1)]
def iX8:KH:=Rw [(1,4),(2,-4),(4,4),(7,-9)]
def iOs:KH:=Rw [(1,4),(2,-4),(4,4),(7,-10)]
def iOr:KH:=Rw [(1,-4),(2,4),(4,-4),(7,10)]
def iX9:KH:=Rw [(7,11),(1,-4),(2,4),(4,-4)]
def iYa:KH:=Rw [(1,4),(2,-4),(4,4),(7,-15)]
def iOu:KH:=Rw [(1,4),(2,-4),(4,4),(7,-16)]
def iOt:KH:=Rw [(1,-4),(2,4),(4,-4),(7,16)]
def iYb:KH:=Rw [(7,17),(1,-4),(2,4),(4,-4)]
def aqs(m:Int):KH:=Rw [(1,4),(2,-4),(4,4),(7,-m)]
def aqN(m:Int):KH:=Rw [(7,m),(1,-4),(2,4),(4,-4)]
def adt(a:Nat)(c:Int):KH:=Rw [(7,c),(a,-1)]
def aGf(b:Nat)(c a:Int):KH:=
 Rw [(7,c),(1,4*a),(2,-4*a),(4,4*a),(b,-1)]
def dDA(a:Nat)(c b:Int):KH:=
 Rw [(7,c),(24,b),(a,-1)]
def blr:KH:=Rw [(18,-1)]
def hyx:KH:=Rw [(7,1),(18,-1)]
def gza:KH:=Rw [(7,3),(18,-1)]
def bBU:KH:=Rw [(7,2),(17,-1)]
def gy9:KH:=Rw [(7,4),(17,-1)]
def cBF(m:Int):KH:=Rw [(24,1),(7,-m)]
def b9G:KH:=Rw [(7,1),(16,-1)]
def dNJ:KH:=Rw [(7,2),(8,-1)]
def eyQ:KH:=Rw [(5,1),(8,2),(1,-1),(4,-2)]
def eyR:KH:=Rw [(8,2),(2,1),(12,-1),(1,-2),(4,-2)]
def iOv:KH:=Rw [(0,-2),(14,1)]
def iYc:KH:=Rw [(22,1)]
def iYd:KH:=Rw [(22,1),(14,-1),(0,2)]
def f2N:KH:=Rw [(22,-1),(14,1),(0,-2)]
def eOJ:KH:=Rw [(7,6),(17,-1)]
def aWD(P:Int):List KH:=
 k2M::k2N::cPS P
def bFE:List KH:=[eaR,eaS,jbe,jbb,jbc,jbd,gzd]
def bFt:List KH:=[eaR,eaS,jbm,jbl,jbk,jbj,a1z,bSy,jbn,jbo]
def awW(d:jA)(f:Bool)(h C E S:Int):KH:=
 let m:=if f then d.e+d.j else d.e
 Rw [(0,1),(1,d.k),(2,d.r),(3,m),(4,d.w),(6,d.a),(8,d.g),
  (9,d.c),(10,d.b-d.n),(11,d.v),(12,d.n),(13,d.p),
  (14,2*d.a+d.t),(15,-d.r-d.w-2*d.a),
  (16,d.z),(17,d.l),(18,d.x),(19,d.s),
  (20,C),(21,E),(22,h*d.p),(23,S)]
inductive ar6 where
 | zero | HZ | KI | main | main2H | main3H | zeroMt | farMt | nearMt | mainMt | main2HMt | main3HMt
 deriving DecidableEq
def aEY(f:ar6):Bool:=f== .zero || f== .zeroMt
def bG9(f:ar6):Bool:=f== .HZ || f== .farMt
def bsJ(f:ar6):Bool:=f== .KI || f== .nearMt
def bsI(f:ar6):Bool:=f== .main || f== .main2H || f== .main3H || f== .mainMt || f== .main2HMt || f== .main3HMt
def b1R(f:ar6):Bool:=f== .main2H || f== .main2HMt
def b1S(f:ar6):Bool:=f== .main3H || f== .main3HMt
def eyg(f:ar6):Bool:=f== .zeroMt || f== .farMt || f== .nearMt || f== .mainMt || f== .main2HMt || f== .main3HMt
def dzM(f:ar6):Bool:= !bsJ f
def ae4(paid:Bool)(fld:ar6)(j:List KH):O9->Bool
 | .L w=>btg 24 cSE j w
 | .P c=>esH 24 cSE j c
 | .Q s p=>esI 24 cSE j s p
 | .B2 op t a b=>
  if op < 24 then
   let k:=Nat.add op 1
   ae4 paid fld (Rw [(0,-t),(k,1)]::j) a &&
   ae4 paid fld (Rw [(0,t+1),(k,-1)]::j) b
  else if op== 30 then
   ae4 paid fld (Rw [(0,-(2*t)),(2,1),(3,-1)]::j) a &&
   ae4 paid fld (Rw [(0,2*t+2),(2,-1),(3,1)]::j) b
  else if op== 31 then
   ae4 paid fld (Rw [(0,-(2*t)),(6,1)]::j) a &&
   ae4 paid fld (Rw [(0,2*t+2),(6,-1)]::j) b
  else if op== 32 then
   ae4 paid fld (Rw [(0,-(4*t)),(14,1),(15,-2)]::j) a &&
   ae4 paid fld (Rw [(0,4*t+4),(14,-1),(15,2)]::j) b
  else if op== 33 then
   ae4 paid fld (b9H::j) a &&
   ae4 paid fld (aep [dNP,dNO,cBH,cBG,eaT,dHC,ayY,cKN] j) b
  else if op== 34 then
   ae4 paid fld (cKN::j) a &&
   ae4 paid fld (aep [hyA,aSp,hyy,gze,gzc] j) b
  else if op== 35 then
   ae4 paid fld (ayY::j) a &&
   ae4 paid fld (aep [aSp,b9H,bix] j) b
  else if op== 36 then
   ae4 paid fld (ayY::j) a &&
   ae4 paid fld (aep [aSp,gzb] j) b
  else if op== 41 && aEY fld then
   ae4 paid fld (ga4::j) a &&
   ae4 paid fld (aep [gzi,gzg] j) b
  else if op== 42 && aEY fld then
   ae4 paid fld (b9H::j) a &&
   ae4 paid fld (aep [dNP,dNO,cBH,cBG,eaT,dHC,ayY,cKN,cKM,eaU,hyB] j) b
  else if op== 43 && dzM fld then
   ae4 paid fld (Rw [(1,4),(2,-4),(4,4),(7,-t)]::j) a &&
   ae4 paid fld (Rw [(1,-4),(2,4),(4,-4),(7,t+1)]::j) b
  else if op== 44 && bG9 fld then
   ae4 paid fld (jTN::j) a &&
   ae4 paid fld (jTO::j) b
  else if op== 45 && bsJ fld then
   ae4 paid fld (jT0::j) a &&
   ae4 paid fld (jT1::j) b
  else if op== 46 && bsJ fld then
   ae4 paid fld (jT5::j) a &&
   ae4 paid fld (aep [jbp,jbq] j) b
  else if op== 47 && eyg fld then
   ae4 paid fld (aep [iOv,iYc] j) a &&
   ae4 paid fld (aep [aSp,iYd,f2N] j) b
  else if op== 48 && !aEY fld then
   ae4 paid fld (Rw [(7,-t),(8,1)]::j) a &&
   ae4 paid fld (Rw [(7,t+1),(8,-1)]::j) b
  else if op== 49 && aEY fld then
   ae4 paid fld (b9H::j) a &&
   ae4 paid fld (aep [gzh,cKM,gzf,eaU,cBH,cBG] j) b
  else false
 | .B3 op _ a b c=>
  if op== 2 && aEY fld then
   ae4 paid fld (gaT::j) a &&
   ae4 paid fld (aep [aSp,bix] j) b &&
   ae4 paid fld (gaU::j) c
  else if op== 3 && bG9 fld then
   ae4 paid fld (jTP::j) a &&
   ae4 paid fld (aep [jbi,jbh,a1z] j) b &&
   ae4 paid fld (jTQ::j) c
  else if op== 4 && b1R fld then
   ae4 paid fld (iX8::j) a &&
   ae4 paid fld (aep [iOs,iOr,a1z] j) b &&
   ae4 paid fld (iX9::j) c
  else if op== 5 && b1S fld then
   ae4 paid fld (iYa::j) a &&
   ae4 paid fld (aep [iOu,iOt,a1z,bSy] j) b &&
   ae4 paid fld (iYb::j) c
  else false
 | .B4 op a b c d=>
  if op== 90 && paid then
   ae4 paid fld (Rw [(10,1)]::j) a &&
   ae4 paid fld (Rw [(13,1)]::j) b &&
   ae4 paid fld (Rw [(14,-1),(0,1)]::j) c &&
   ae4 paid fld (Rw [(0,1),(23,-1)]::j) d
  else if op== 0 && !aEY fld then
   ae4 paid fld (aep [aIX,aIW] j) a &&
   ae4 paid fld (aep [dHE,dHD,dNN,dNM] j) b &&
   ae4 paid fld (aep [dHG,dHF,dHB] j) c &&
   ae4 paid fld (aep [dNK,dNL] j) d
  else if op== 1 && bsI fld then
   ae4 paid fld (aep [aSp,bix] j) a &&
   ae4 paid fld (cvQ::j) b &&
   ae4 paid fld (aep [ayY,cvP,cvR,dDy] j) c &&
   ae4 paid fld (aep [ayY,cvP,cvS,dDz] j) d
  else if op== 2 && bsI fld then
   ae4 paid fld (aep [aSp,bix] j) a &&
   ae4 paid fld (f2H::j) b &&
   ae4 paid fld (aep [ayY,dDs,cvR,dDy] j) c &&
   ae4 paid fld (aep [ayY,dDs,cvS,dDz] j) d
  else false
 | .B5 op a b c d e=>
  if op== 0 && bsI fld then
   ae4 paid fld (aep [aSp,bix] j) a &&
   ae4 paid fld (aep [ayY,f2O,cvR,dDt] j) b &&
   ae4 paid fld (aep [ayY,f2P,cvS,dDu] j) c &&
   ae4 paid fld (aep [ayY,dDv,dDw,dDx,dDt] j) d &&
   ae4 paid fld (aep [ayY,dDv,dDw,dDx,dDu] j) e
  else if op== 1 && aEY fld then
   ae4 paid fld (f2W::j) a &&
   ae4 paid fld (f2X::j) b &&
   ae4 paid fld (f2Y::j) c &&
   ae4 paid fld (f2Z::j) d &&
   ae4 paid fld (aep [f3a,f3b,f3c] j) e
  else false
 | .B7 op a b c d e f g=>
  if op== 0 && aEY fld then
   ae4 paid fld (aep [aSp,bix] j) a &&
   ae4 paid fld (aep [ayY,cBI] j) b &&
   ae4 paid fld (aep [ayY,bJz,bJA,gaV] j) c &&
   ae4 paid fld (aep [ayY,bJz,bJA,gaW] j) d &&
   ae4 paid fld (aep [ayY,bJz,bJA,gaX] j) e &&
   ae4 paid fld (aep [ayY,bJz,bJA,gaY] j) f &&
   ae4 paid fld (aep [ayY,bJz,bJA,gaZ] j) g
  else if op== 1 && aEY fld then
   ae4 paid fld (aSp::j) a &&
   ae4 paid fld (cBI::j) b &&
   ae4 paid fld (f2S::j) c &&
   ae4 paid fld (aep [fTN,fTO] j) d &&
   ae4 paid fld (f2T::j) e &&
   ae4 paid fld (f2U::j) f &&
   ae4 paid fld (f2V::j) g
  else if op== 3 && aEY fld then
   ae4 paid fld (aSp::j) a &&
   ae4 paid fld (cBI::j) b &&
   ae4 paid fld (r_z81_2::j) c &&
   ae4 paid fld (aep [r_z81_3a,r_z81_3b] j) d &&
   ae4 paid fld (r_z81_4::j) e &&
   ae4 paid fld (r_z81_5::j) f &&
   ae4 paid fld (r_z81_6::j) g
  else if op== 2 && bsI fld then
   ae4 paid fld (aep [aSp,bix] j) a &&
   ae4 paid fld (cKM::j) b &&
   ae4 paid fld (f2I::j) c &&
   ae4 paid fld (f2K::j) d &&
   ae4 paid fld (cvQ::j) e &&
   ae4 paid fld (f2M::j) f &&
   ae4 paid fld (aep [ayY,f2J,hyz,cvP,f2L,fTM] j) g
  else false
 | .B8 op a b c d e f g h=>
  if op== 0 && aEY fld then
   ae4 paid fld (aSp::j) a &&
   ae4 paid fld (cBI::j) b &&
   ae4 paid fld (cvQ::j) c &&
   ae4 paid fld (ga0::j) d &&
   ae4 paid fld (aep [f2Q,f2R] j) e &&
   ae4 paid fld (ga1::j) f &&
   ae4 paid fld (ga2::j) g &&
   ae4 paid fld (ga3::j) h
  else false
abbrev dw3:=ae4 false
private lemma ua{k r e w a H G c b v i p T u z L E I J yJ j sp M:Int}
    (A:0<=r)(t:0<=e)(o:0<=a)(d:0<=a-a % 2)
    (m:0<=H)(l:0<=G)(s:0<=c)(q:0<=b)
    (C:0<=v)(x:0<=i)(y:0<=p)(n:0<=T)(B:0<=u)
    (D:0<=z)(f:0<=j)(g:0<=sp):
    bt8 [k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,E,I,J,yJ,j,sp,M]
      (Nat.shiftRight cSE 1):=by
  refine⟨fun h=>absurd h oQ,fun _=>A,fun _=>t,
          fun h=>absurd h oQ,fun _=>o,fun _=>d,
          fun _=>m,fun _=>l,fun _=>s,fun _=>q,fun _=>C,fun _=>x,
          fun _=>y,fun _=>n,fun _=>B,
          fun _=>D,fun h=>absurd h oQ,fun h=>absurd h oQ,
          fun h=>absurd h oQ,fun h=>absurd h oQ,fun h=>absurd h oQ,
          fun _=>f,fun _=>g,fun h=>absurd h oQ,trivial⟩
private lemma wz{k r e w a H G c b v i p T u z L l o s yJ m sp M P:Int}
    (h:uba k r e w a H G c b v i p T u z L l)(f:ubJ P H):
    ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,l,o,s,yJ,m,sp,M]
      (aWD P):=by
  have B:=wB h f
  obtain⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩ := h.aCM
  have hH:=h.q.hH;have hL:=h.q.hL;have hX:=h.q.hX
  have x:=h.q.he.2;have y:=h.q.hv.2;have hK:=h.q.hK;have hs:=h.q.hs
  have bi:=h.bi;have so:=h.so;have A:=h.limit;have n:=h.bGs;have t:=h.pay.floor
  have d:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,l,o,s,yJ,m,sp,M]
      [fkI,eOL,eOM,fkJ,fkK,fkG,fkN,eON,eCu,eOK,
       fkM,fkQ,fkS,fkT,fkE,fkP,fkR,fkO,fkU,fkF,fkH,fkL]:=by
    refine⟨wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),trivial⟩
  unfold aWD cPS
  unfold ubJ at f
  refine⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega), ?_⟩
  by_cases g:P=2048
  · subst g
    simp only[↓reduceIte] at f
    simp only[beq_self_eq_true, ↓reduceIte,List.cons_append,List.nil_append]
    exact⟨wu (by simp[lA,kY];omega),d⟩
  · have j:(P== 2048)=false:=beq_false_of_ne g
    simp only[j,Bool.false_eq_true, ↓reduceIte,List.cons_append,List.nil_append]
    simp only[g, ↓reduceIte] at f
    exact⟨wu (by simp[lA,kY];omega),
           wu (by simp[lA,kY];omega),d⟩
structure bhR (k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M:Int)(fld:ar6):Prop where
 hG0:0<=G
 hmt0:0<=mt
 hsp0:0<=sp
 hmtEq:eyg fld=true->mt=max (T-2) 0
 hhb0:dzM fld=true->H∣4*(k-r+w)
 hZero:aEY fld=true->G=0/\aUU k r e w v i
 hHG:aEY fld=false->H<=G
 hFar:bG9 fld=true->(2*G-i<=r\/2*G+a<=w+r) /\
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w))
 hNear:bsJ fld=true->(4*(a+2*G-w-r)<=M\/4*G-2*(r+i)<=M) /\
  (4*G-H < M->4*G<=L/\4*G<=M)
 hMain:bsI fld=true->High53 k r e w a H G b v i
 h2H:b1R fld=true->4*(k-r+w)<=9*H\/(4*(k-r+w)=10*H/\0<=L)\/11*H<=4*(k-r+w)
 h3H:b1S fld=true->4*(k-r+w)<=15*H\/(4*(k-r+w)=16*H/\0<=L/\-H<=xT)\/17*H<=4*(k-r+w)
private lemma wv{k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M:Int}{fld:ar6}
    (h:uba k r e w a H G c b v i p T u z L xT)
    (n:bhR k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M fld)
    {paid:Bool}(V:paid=true->b<=0\/p<=0\/1<=T\/1<=sp)
    (B:O9):
    ∀ (o:List KH),
      ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,sp,M] o ->
      ae4 paid fld o B=true->False:=by
  have U:bt8 [k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,sp,M]
      (Nat.shiftRight cSE 1):=by
    obtain⟨_,un,_,_,_,_,_,_,_,yn,_,_,_,_⟩ := h.aCM
    exact ua h.q.hr h.q.he.1 h.q.ha yn (by have:=h.q.hH;omega) n.hG0
      h.q.hc h.b0 h.q.hv.1 h.q.hi h.pay.pos h.pay.OY.1 un h.cz n.hmt0 n.hsp0
  induction B with
  | L wpack=>
    intro o f d
    exact dwc f U d
  | P code=>
    intro o f d
    exact fEZ f U d
  | Q sp pp=>
    intro o f d
    exact fE0 f U d
  | B2 op t ta tb iha ihb=>
    intro o f d
    unfold ae4 at d
    by_cases s:op < 24
    · simp only[s, ↓reduceIte,Bool.and_eq_true] at d
      set wj:=Nat.add op 1
      rcases le_or_gt (kY [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,sp,M] wj) t with wl | wk
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[s, ↓reduceIte] at d
    by_cases W:(op== 30)=true
    · simp only[W, ↓reduceIte,Bool.and_eq_true] at d
      rcases ubS h.q.hp oQ t with g | j
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[W,Bool.false_eq_true, ↓reduceIte] at d
    by_cases F:(op== 31)=true
    · simp only[F, ↓reduceIte,Bool.and_eq_true] at d
      rcases a2L a t with g | j
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[F,Bool.false_eq_true, ↓reduceIte] at d
    by_cases wa:(op== 32)=true
    · simp only[wa, ↓reduceIte,Bool.and_eq_true] at d
      rcases ubS h.fjz oQ t with g | j
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[wa,Bool.false_eq_true, ↓reduceIte] at d
    by_cases wb:(op== 33)=true
    · simp only[wb, ↓reduceIte,Bool.and_eq_true] at d
      rcases h.alj with g | ⟨g,j,m,x,A,h6⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[wb,Bool.false_eq_true, ↓reduceIte] at d
    by_cases wc:(op== 34)=true
    · simp only[wc, ↓reduceIte,Bool.and_eq_true] at d
      rcases h.bH7 with g | ⟨g,j,m,x,A⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[wc,Bool.false_eq_true, ↓reduceIte] at d
    by_cases wd:(op== 35)=true
    · simp only[wd, ↓reduceIte,Bool.and_eq_true] at d
      rcases h.fix with g | ⟨g,j,m⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[wd,Bool.false_eq_true, ↓reduceIte] at d
    by_cases we:(op== 36)=true
    · simp only[we, ↓reduceIte,Bool.and_eq_true] at d
      rcases h.btz with g | ⟨g,j⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[we,Bool.false_eq_true, ↓reduceIte] at d
    by_cases C:((op== 41) && aEY fld)=true
    · simp only[C, ↓reduceIte,Bool.and_eq_true] at d
      have R:aEY fld=true:=(Bool.and_eq_true _ _).mp C |>.2
      obtain⟨hGe,hz⟩ := n.hZero R
      subst hGe
      rcases h.neg hz with g | ⟨g,j⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[C,Bool.false_eq_true, ↓reduceIte] at d
    by_cases D:((op== 42) && aEY fld)=true
    · simp only[D, ↓reduceIte,Bool.and_eq_true] at d
      have R:aEY fld=true:=(Bool.and_eq_true _ _).mp D |>.2
      obtain⟨hGe,hz⟩ := n.hZero R
      subst hGe
      rcases h.alj with g | ⟨g,j,m,x,A,h6⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · obtain⟨he0,hr2,hw0,_⟩ := hz.hv g
        apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[D,Bool.false_eq_true, ↓reduceIte] at d
    by_cases E:((op== 43) && dzM fld)=true
    · simp only[E, ↓reduceIte,Bool.and_eq_true] at d
      have wh:=n.hhb0 ((Bool.and_eq_true _ _).mp E |>.2)
      rcases ubV wh (by have:=h.q.hH;omega) t with g | j
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];linarith),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];linarith),f⟩
    simp only[E,Bool.false_eq_true, ↓reduceIte] at d
    by_cases I:((op== 44) && bG9 fld)=true
    · simp only[I, ↓reduceIte,Bool.and_eq_true] at d
      rcases(n.hFar ((Bool.and_eq_true _ _).mp I |>.2)).1 with g | j
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[I,Bool.false_eq_true, ↓reduceIte] at d
    by_cases J:((op== 45) && bsJ fld)=true
    · simp only[J, ↓reduceIte,Bool.and_eq_true] at d
      rcases(n.hNear ((Bool.and_eq_true _ _).mp J |>.2)).1 with g | j
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[J,Bool.false_eq_true, ↓reduceIte] at d
    by_cases K:((op== 46) && bsJ fld)=true
    · simp only[K, ↓reduceIte,Bool.and_eq_true] at d
      rcases uca (n.hNear ((Bool.and_eq_true _ _).mp K |>.2)).2 with g | ⟨g,j⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[K,Bool.false_eq_true, ↓reduceIte] at d
    by_cases N:((op== 47) && eyg fld)=true
    · simp only[N, ↓reduceIte,Bool.and_eq_true] at d
      have wm:=n.hmtEq ((Bool.and_eq_true _ _).mp N |>.2)
      rcases le_or_gt T 2 with hT | hT
      · apply iha _ _ d.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[N,Bool.false_eq_true, ↓reduceIte] at d
    by_cases wf:((op== 48) && !aEY fld)=true
    · simp only[wf, ↓reduceIte,Bool.and_eq_true] at d
      rcases ubV h.hg (by have:=h.q.hH;omega) t with g | j
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];linarith),f⟩
      ·apply ihb _ _ d.2;exact⟨wu (by simp[lA,kY];linarith),f⟩
    simp only[wf,Bool.false_eq_true, ↓reduceIte] at d
    by_cases S:((op== 49) && (aEY fld))=true
    . simp only[S, ↓reduceIte,Bool.and_eq_true] at d
      obtain⟨hGe,_⟩ := n.hZero ((Bool.and_eq_true _ _).mp S |>.2)
      rcases h.pay.three78 hGe with g|⟨g,j,m,x,A,h6⟩
      ·apply iha _ _ d.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[S,Bool.false_eq_true, ↓reduceIte] at d
  | B3 op _ ta tb tc iha ihb ihc=>
    intro o f d
    unfold ae4 at d
    by_cases j:((op== 2) && aEY fld)=true
    · simp only[j, ↓reduceIte,Bool.and_eq_true] at d
      obtain⟨hGe,_⟩ := n.hZero ((Bool.and_eq_true _ _).mp j |>.2)
      subst hGe
      rcases h.ceM with s | ⟨g,j⟩ | m
      ·apply iha _ _ d.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihc _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[j,Bool.false_eq_true, ↓reduceIte] at d
    by_cases m:((op== 3) && bG9 fld)=true
    · simp only[m, ↓reduceIte,Bool.and_eq_true] at d
      rcases(n.hFar ((Bool.and_eq_true _ _).mp m |>.2)).2 with s | ⟨g,j⟩ | m
      ·apply iha _ _ d.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihc _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[m,Bool.false_eq_true, ↓reduceIte] at d
    by_cases x:((op== 4) && b1R fld)=true
    · simp only[x, ↓reduceIte,Bool.and_eq_true] at d
      rcases n.h2H ((Bool.and_eq_true _ _).mp x |>.2) with s | ⟨g,j⟩ | m
      ·apply iha _ _ d.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihc _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[x,Bool.false_eq_true, ↓reduceIte] at d
    by_cases A:((op== 5) && b1S fld)=true
    · simp only[A, ↓reduceIte,Bool.and_eq_true] at d
      rcases n.h3H ((Bool.and_eq_true _ _).mp A |>.2) with s | ⟨g,j,m⟩ | x
      ·apply iha _ _ d.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihb _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihc _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[A,Bool.false_eq_true, ↓reduceIte] at d
  | B4 op ta tb tc td iha ihb ihc ihd=>
    intro o f d
    unfold ae4 at d
    by_cases y:((op== 90) && paid)=true
    . simp only[y, ↓reduceIte,Bool.and_eq_true] at d
      rcases V ((Bool.and_eq_true _ _).mp y |>.2) with O|O|O|O
      . apply iha _ _ d.1.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      . apply ihc _ _ d.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      . apply ihd _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[y,Bool.false_eq_true, ↓reduceIte] at d
    by_cases s:((op== 0) && !aEY fld)=true
    · simp only[s, ↓reduceIte,Bool.and_eq_true] at d
      have wi:aEY fld=false:=by
        have:=(Bool.and_eq_true _ _).mp s |>.2;simpa using this
      rcases h.bucket (n.hHG wi) with O | ⟨O,hc⟩ | ⟨O,hc⟩ | ⟨O,hc⟩
      · apply iha _ _ d.1.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihb _ _ d.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihc _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihd _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[s,Bool.false_eq_true, ↓reduceIte] at d
    by_cases g:((op== 1) && bsI fld)=true
    · simp only[g, ↓reduceIte,Bool.and_eq_true] at d
      have l:=n.hMain ((Bool.and_eq_true _ _).mp g |>.2)
      rcases h.ueM l with ⟨g,j⟩ | g | ⟨g,j,m,x⟩ | ⟨g,j,m,x⟩
      · apply iha _ _ d.1.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihb _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihc _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihd _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[g,Bool.false_eq_true, ↓reduceIte] at d
    by_cases j:((op== 2) && bsI fld)=true
    · simp only[j, ↓reduceIte,Bool.and_eq_true] at d
      have l:=n.hMain ((Bool.and_eq_true _ _).mp j |>.2)
      rcases wV h l with ⟨g,j⟩ | g | ⟨g,j,m,x⟩ | ⟨g,j,m,x⟩
      · apply iha _ _ d.1.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihb _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihc _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihd _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[j,Bool.false_eq_true, ↓reduceIte] at d
  | B5 op ta tb tc td te iha ihb ihc ihd ihe=>
    intro o f d
    unfold ae4 at d
    by_cases s:((op== 0) && bsI fld)=true
    · simp only[s, ↓reduceIte,Bool.and_eq_true] at d
      have l:=n.hMain ((Bool.and_eq_true _ _).mp s |>.2)
      rcases h.ubv l with ⟨g,j⟩ | ⟨g,j,m,x⟩ | ⟨g,j,m,x⟩ | ⟨g,j,m,x,A⟩ | ⟨g,j,m,x,A⟩
      · apply iha _ _ d.1.1.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihb _ _ d.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihc _ _ d.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihd _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihe _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[s,Bool.false_eq_true, ↓reduceIte] at d
    by_cases S:((op== 1) && aEY fld)=true
    . simp only[S, ↓reduceIte,Bool.and_eq_true] at d
      obtain⟨hGe,_⟩ := n.hZero ((Bool.and_eq_true _ _).mp S |>.2)
      subst hGe
      have wg:2<=T\/r<=2\/4<=r\/w<=1\/(5<=a/\1<=k/\40*k+5*a-60<=p):=by
        have hh:=h.pay.cx6 rfl
        have:=h.pay.OY.1
        obtain⟨_,par,_⟩ := h.pay.OY
        by_cases t:T=0
        · by_cases r3:r=3
          · by_cases w2:2<=w
            ·exact .inr (.inr (.inr (.inr (hh t r3 w2))))
            omega
          omega
        omega
      rcases wg with g | g | g | g | ⟨g,j,m⟩
      . apply iha _ _ d.1.1.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      . apply ihb _ _ d.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      . apply ihc _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      . apply ihd _ _ d.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihe _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[S,Bool.false_eq_true, ↓reduceIte] at d
  | B7 op ta tb tc td te tf tg iha ihb ihc ihd ihe ihf ihg=>
    intro o f d
    unfold ae4 at d
    by_cases s:((op== 0) && aEY fld)=true
    · simp only[s, ↓reduceIte,Bool.and_eq_true] at d
      obtain⟨hGe,_⟩ := n.hZero ((Bool.and_eq_true _ _).mp s |>.2)
      subst hGe
      rcases h.ucJ with ⟨g,j⟩ | ⟨g,j⟩ | ⟨g,j,m,x⟩ | ⟨g,j,m,x⟩ | ⟨g,j,m,x⟩ | ⟨g,j,m,x⟩ | ⟨g,j,m,x⟩
      · apply iha _ _ d.1.1.1.1.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihb _ _ d.1.1.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihc _ _ d.1.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihd _ _ d.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihe _ _ d.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihf _ _ d.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      · apply ihg _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[s,Bool.false_eq_true, ↓reduceIte] at d
    by_cases g:((op== 1) && aEY fld)=true
    · simp only[g, ↓reduceIte,Bool.and_eq_true] at d
      obtain⟨hGe,_⟩ := n.hZero ((Bool.and_eq_true _ _).mp g |>.2)
      subst hGe
      rcases h.cfj with g | g | g | ⟨g,j⟩ | g | g | g
      ·apply iha _ _ d.1.1.1.1.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.1.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihc _ _ d.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihd _ _ d.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihe _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihf _ _ d.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihg _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[g,Bool.false_eq_true, ↓reduceIte] at d
    by_cases g:((op== 3) && aEY fld)=true
    · simp only[g, ↓reduceIte,Bool.and_eq_true] at d
      obtain⟨hGe,_⟩ := n.hZero ((Bool.and_eq_true _ _).mp g |>.2)
      subst hGe
      rcases h.zero81 with g | g | g | ⟨g,j⟩ | g | g | g
      ·apply iha _ _ d.1.1.1.1.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.1.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihc _ _ d.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihd _ _ d.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihe _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihf _ _ d.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihg _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[g,Bool.false_eq_true, ↓reduceIte] at d
    by_cases j:((op== 2) && bsI fld)=true
    · simp only[j, ↓reduceIte,Bool.and_eq_true] at d
      have l:=n.hMain ((Bool.and_eq_true _ _).mp j |>.2)
      rcases wW h l with ⟨g,j⟩ | g | g | g | g | g | ⟨g,j,m,x,A,h6⟩
      · apply iha _ _ d.1.1.1.1.1.1
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihb _ _ d.1.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihc _ _ d.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihd _ _ d.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihe _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihf _ _ d.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihg _ _ d.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
    simp only[j,Bool.false_eq_true, ↓reduceIte] at d
  | B8 op ta tb tc td te tf tg th iha ihb ihc ihd ihe ihf ihg ihh=>
    intro o f d
    unfold ae4 at d
    by_cases s:((op== 0) && aEY fld)=true
    · simp only[s, ↓reduceIte,Bool.and_eq_true] at d
      obtain⟨hGe,_⟩ := n.hZero ((Bool.and_eq_true _ _).mp s |>.2)
      subst hGe
      rcases h.ucM with g | g | g | g | ⟨g,j⟩ | g | g | g
      ·apply iha _ _ d.1.1.1.1.1.1.1;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihb _ _ d.1.1.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihc _ _ d.1.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihd _ _ d.1.1.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      · apply ihe _ _ d.1.1.1.2
        exact aaz ⟨wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ f
      ·apply ihf _ _ d.1.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihg _ _ d.1.2;exact⟨wu (by simp[lA,kY];omega),f⟩
      ·apply ihh _ _ d.2;exact⟨wu (by simp[lA,kY];omega),f⟩
    simp only[s,Bool.false_eq_true, ↓reduceIte] at d
private lemma ww{k r e w a H G c b v i p T u z L f j l yJ g sp M:Int}{fld:ar6}
  (h:uba k r e w a H G c b v i p T u z L f)
  (m:bhR k r e w a H G c b v i p T u z L f j l yJ g sp M fld)
  (d:O9):
  ∀ (ctx:List KH),
   ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,f,j,l,yJ,g,sp,M] ctx ->
   dw3 fld ctx d=true->False:=by
 exact wv h m (paid:=false) (fun n=>by cases n) d
def bFp(fld:ar6)(a:List KH):List (List KH)->List O9->Bool
 | [],[]=>true
 | r::rs,t::ts=>dw3 fld (aep r a) t && bFp fld a rs ts
 | _,_=>false
def byQ:KH:=Rw [(7,1),(2,-4),(3,4),(12,-8)]
def b2D(useSp:Bool):List KH:=match useSp with | true=>[k2P] | false=>[]
def eCc(m:TU):Int:=match m with | .g=>-8 | .f=>-9 | _=>-6
private lemma wx{xs:List Int}{a b:List KH}
  (h1:ama xs a)(h2:ama xs b):ama xs (a ++ b):=by
 induction a with
 | nil=>exact h2
 | cons r rs ih=>exact⟨h1.1,ih h1.2⟩
private lemma wP{k r e w a H G c b v i p T u z L g h j yJ f sp M:Int}{useSp:Bool}
  (d:useSp=true->2*r-w+2*i-4*v-u<=sp):
  ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,g,h,j,yJ,f,sp,M] (b2D useSp):=by
 cases useSp
 ·trivial
 ·exact⟨aks (by have:=d rfl;simp[lA,kY];omega),trivial⟩
def csC(m:TU):List (List KH):=
 match m with
 | .g=>[
   [chZ,chY,a1z,blr,adt 19 0],
   [aqs 1,aqN 1,adt 19 (-4)],
   [aqs 2,aqN 2,adt 19 (-8)],
   [aqN 3,adt 19 (-12)],
   [aqs (-1),aGf 19 0 3,byQ]
  ]
 | .f=>[
   [chZ,chY,a1z,blr,adt 19 0],
   [aqN 1,aGf 19 0 (-9)],
   [aqs (-1),aGf 19 0 11,byQ]
  ]
 | _=>
  let s:=m.spec
  [
   [chZ,chY,a1z,blr,adt 19 0],
   [chZ,chY,a1z,blr,b9G,adt 19 s.zero],
   [aqs 1,aqN 1,adt 19 s.one],
   [aqs 1,aqN 1,b9G,adt 19 s.zero],
   [aqN 2,adt 19 s.low],
   [aqs (-1),aqN (-1),bSy,adt 19 s.minus,byQ],
   [aqs (-1),aqN (-1),b9G,adt 19 s.zero,byQ],
   [aqs (-2),aGf 19 s.low s.penalty,byQ]
  ]
def ctj(m:TU):List (List KH):=
 match m with
 | .g=>[
   [aqs 0,aqN 0,aGf 19 (-12) 3],
   [aqs (-1),aGf 19 (-12) 3,eyQ],
   [aqs (-1),aGf 19 (-12) 3,eyR],
   [aqs 1,aqN 1,adt 19 (-12),blr],
   [aqs 1,aqN 1,adt 19 (-12),dNJ],
   [aqN 2,aqs 4,aGf 19 (-15) 3],
   [aqN 5,aqs 6,adt 19 (-4)],
   [aqN 7,adt 19 (-12)]
  ]
 | .f=>[
   [aqs (-1),aGf 19 (-15) 11,eyQ],
   [aqs (-1),aGf 19 (-15) 11,eyR],
   [aqN 0,adt 19 (-15)]
  ]
 | _=>
  let s:=m.spec
  [
   [aqs 0,aGf 19 s.low s.penalty],
   [aqN 0,aqs 1,adt 19 s.low],
   [aqs 2,aqN 2,a1z,adt 19 s.low],
   [aqN 3,adt 19 s.low]
  ]
def en5(m:TU):List (List KH):=
 let s:=m.spec
 [
  [aIX,aIW,cBF 1,adt 19 s.near1],
  [aIX,aIW,cBF 2,bBU,blr,adt 19 s.near2],
  [aIX,aIW,cBF 3,bBU,hyx,adt 19 s.near3],
  [aIX,aIW,gy9,gza,adt 19 s.near4],
  [dNJ,dDA 19 s.Tj s.multi]
 ]
def enF(m:TU):List (ar6×List KH):=
 let s:=m.spec
 let a:Int:=eCc m
 [
  (.main,[aIX,aIW,aqs 0,aqN 0,a1z,bSy,adt 19 s.main0]),
  (.main,[aIX,aIW,aqs 1,aqN 1,blr,adt 19 s.main1]),
  (.main,[aIX,aIW,aqs 2,aqN 2,a1z,adt 19 s.main2]),
  (.main,[aIX,aIW,aqs 3,aqN 3,adt 19 s.main3]),
  (.main,[aIX,aIW,aqs 4,aqN 4,a1z,bSy,adt 19 s.main4]),
  (.main,[aIX,aIW,aqs 5,aqN 5,blr,adt 19 s.main5]),
  (.main,[aIX,aIW,aqs 6,aqN 6,a1z,adt 19 s.main6]),
  (.main,[aIX,aIW,aqs 7,aqN 7,adt 19 s.main7,adt 19 a]),
  (.main,[aIX,aIW,aqN 8,adt 19 s.main7]),
  (.main2H,[dHE,dHD,dNN,dNM,adt 19 s.Tj]),
  (.main3H,[dHG,dHF,dHB,adt 19 s.Tj]),
  (.main,[dNK,dNL,adt 19 s.Tj])
 ]
def ikA(a:List KH):List (ar6×List KH)->List O9->Bool
 | [],[]=>true
 | (fld,r)::rs,t::ts=>dw3 fld (aep r a) t && ikA a rs ts
 | _,_=>false
def a8t(paid:Bool)(fld:ar6)(a:List KH):List (List KH)->List O9->Bool
 | [],[]=>true
 | r::rs,t::ts=>ae4 paid fld (aep r a) t && a8t paid fld a rs ts
 | _,_=>false
def duh(paid:Bool)(a:List KH):List (ar6×List KH)->List O9->Bool
 | [],[]=>true
 | (fld,r)::rs,t::ts=>ae4 paid fld (aep r a) t && duh paid a rs ts
 | _,_=>false
def cPh(paid:Bool)(c:Int)(m:TU)(P:Int)(d:jA)(S:Int)(useSp:Bool)
  (h e g f:List O9):Bool:=
 let a:=aWD P
 let b:=b2D useSp
 a8t paid .zero (awW d false 0 0 0 c::aep bl4 a) (csC m) h &&
 a8t paid .HZ (awW d true 0 0 0 S::aep (b ++ bFE) a) (ctj m) e &&
 a8t paid .KI (awW d true 0 0 0 S::aep (b ++ bFt) a) (en5 m) g &&
 duh paid (awW d true 0 0 0 S::aep (b ++ bl3) a) (enF m) f
abbrev cqY:=cPh false 0
private lemma wH{k r e w a H c b v i p T u z L B C sp S P:Int}(O:0<=sp){m:TU}{d:jA}{U:List O9}
    (M:m ≠ .even)(h:uba k r e w a H 0 c b v i p T u z L B)(wa:ubJ P H)(V:H∣4*(k-r+w))
    (hz:aUU k r e w v i)(n:m.zero H (k-r+w) z L B C)
    {paid:Bool}(l:paid=true->b<=0\/p<=0\/1<=T\/1<=sp)
    (x:a8t paid .zero (awW d false 0 0 0 S::aep bl4 (aWD P)) (csC m) U=true):
    0<=d.MS k r e w a 0 c b v i p T u z L B C 0+S*sp:=by
  by_contra N
  have D:azk [1,k,r,e,w,a,a-a % 2,H,0,c,b,v,i,p,T,u,z,L,B,C,0,0,0,sp,0]
      (awW d false 0 0 0 S):=by
    refine aks ?_
    simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add] at N
    simp only[awW,lA,kY,Bool.false_eq_true, ↓reduceIte]
    linarith
  obtain⟨n1,n2,n3,n4,n5,n6,_⟩ := h.noG hz
  have wd:=hz.hw
  have F:ama [1,k,r,e,w,a,a-a % 2,H,0,c,b,v,i,p,T,u,z,L,B,C,0,0,0,sp,0] bl4:=by
    unfold bl4
    exact⟨wu (by simp[lA,kY]),
     wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
     wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
     wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
     wu (by simp[lA,kY];omega),trivial⟩
  have j:ama [1,k,r,e,w,a,a-a % 2,H,0,c,b,v,i,p,T,u,z,L,B,C,0,0,0,sp,0]
      (awW d false 0 0 0 S::aep bl4 (aWD P)):=
    ⟨D,aaz F (wz h wa)⟩
  have s:bhR k r e w a H 0 c b v i p T u z L B C 0 0 0 sp 0 .zero:=
    ⟨le_rfl,le_rfl,O,(by intro h;cases h),fun _=>V,fun _=>⟨rfl,hz⟩,
     (by intro h;cases h),(by intro h;cases h),(by intro h;cases h),(by intro h;cases h),
     (by intro h;cases h),(by intro h;cases h)⟩
  have y:4*(k-r+w) <=-H->H<=4*r-4*e+8*i:=by
    intro J
    obtain⟨qH,hqH⟩ := h.hd
    have wc:=h.q.hp;have wb:=h.q.he.1;have we:=h.q.hi;have wf:=h.q.hv.1
    omega
  cases m with
  | g=>
    rcases U with _ | ⟨E,_ | ⟨G,_ | ⟨I,_ | ⟨Q,_ | ⟨R,_ | _⟩⟩⟩⟩⟩<;>
      simp only[csC,a8t,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at x<;>try contradiction
    obtain⟨h0,h1,h2,h3,J⟩ := x
    change aS9 H (k-r+w) L B C at n
    rcases n with ⟨o,t,A,K⟩ | ⟨o,t⟩ | ⟨o,t⟩ | ⟨o,t⟩ | ⟨o,t⟩
    . apply wv h s l E _ _ h0
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
    . apply wv h s l G _ _ h1
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
    . apply wv h s l I _ _ h2
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
    . apply wv h s l Q _ _ h3
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ j
    · have:=y o
      apply wv h s l R _ _ J
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
  | f=>
    rcases U with _ | ⟨E,_ | ⟨G,_ | ⟨I,_ | _⟩⟩⟩<;>
      simp only[csC,a8t,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at x<;>try contradiction
    obtain⟨h0,h1,h2⟩ := x
    change udL H (k-r+w) L B C at n
    rcases n with ⟨o,t,A,K⟩ | ⟨o,t⟩ | ⟨o,t⟩
    . apply wv h s l E _ _ h0
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
    . apply wv h s l G _ _ h1
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ j
    · have hH:=h.q.hH
      have W:4*(k-r+w) <=-H:=by rcases o with o | o<;>omega
      have:=y W
      apply wv h s l I _ _ h2
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
  | p=>
    rcases U with _ | ⟨E,_ | ⟨G,_ | ⟨I,_ | ⟨Q,_ | ⟨R,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | _⟩⟩⟩⟩⟩⟩⟩⟩<;>
      simp only[csC,a8t,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at x<;>try contradiction
    obtain⟨h0,h1,h2,h3,J,h5,h6,h7⟩ := x
    change jZ.jY.Zero TU.p.spec H (k-r+w) z L B C at n
    simp[jZ.jY.Zero,TU.spec] at n
    rcases n with ⟨o,t,A,K⟩ | ⟨o,t,A,K,c5⟩ | ⟨o,t⟩ | ⟨o,t,A⟩ | ⟨o,t⟩ | ⟨o,t,A⟩ | ⟨o,t,A⟩ | ⟨o,t⟩
    . apply wv h s l E _ _ h0
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
    . apply wv h s l G _ _ h1
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    . apply wv h s l I _ _ h2
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    . apply wv h s l Q _ _ h3
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    . apply wv h s l R _ _ J
      exact aaz ⟨wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    · have:=y oT
      apply wv h s l t5 _ _ h5
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
    · have:=y oT
      apply wv h s l t6 _ _ h6
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
    · have hH:=h.q.hH;have:=y oT
      apply wv h s l t7 _ _ h7
      exact aaz ⟨wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
  | a=>
    rcases U with _ | ⟨E,_ | ⟨G,_ | ⟨I,_ | ⟨Q,_ | ⟨R,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | _⟩⟩⟩⟩⟩⟩⟩⟩<;>
      simp only[csC,a8t,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at x<;>try contradiction
    obtain⟨h0,h1,h2,h3,J,h5,h6,h7⟩ := x
    change jZ.jY.Zero TU.a.spec H (k-r+w) z L B C at n
    simp[jZ.jY.Zero,TU.spec] at n
    rcases n with ⟨o,t,A,K⟩ | ⟨o,t,A,K,c5⟩ | ⟨o,t⟩ | ⟨o,t,A⟩ | ⟨o,t⟩ | ⟨o,t,A⟩ | ⟨o,t,A⟩ | ⟨o,t⟩
    . apply wv h s l E _ _ h0
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
    . apply wv h s l G _ _ h1
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    . apply wv h s l I _ _ h2
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    . apply wv h s l Q _ _ h3
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    . apply wv h s l R _ _ J
      exact aaz ⟨wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    · have:=y oT
      apply wv h s l t5 _ _ h5
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
    · have:=y oT
      apply wv h s l t6 _ _ h6
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
    · have hH:=h.q.hH;have:=y oT
      apply wv h s l t7 _ _ h7
      exact aaz ⟨wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
  | even=>exact(M rfl).elim
private lemma wM{k r e w a H G c b v i p T u z L J A sp P S:Int}
    {m:TU}{d:jA}{useSp:Bool}{V:List O9}
    (N:m ≠ .even)
    (Q:0<=sp)(R:useSp=true->2*r-w+2*i-4*v-u<=sp)
    (h:uba k r e w a H G c b v i p T u z L J)(wc:ubJ P H)(M:H∣4*(k-r+w))
    (W:H<=G)(ie:i+v<=e)(hw:w<=r)
    (hf:2*G-i<=r\/2*G+a<=w+r)
    (hp:4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w))
    (o:m.HZ H (k-r+w) G a k r w i J A)
    {paid:Bool}(l:paid=true->b<=0\/p<=0\/1<=T\/1<=sp)
    (t:a8t paid .HZ (awW d true 0 0 0 S::aep (b2D useSp ++ bFE) (aWD P)) (ctj m) V=true):
    0<=d.MS k r e w a G c b v i p T u z L J A e+S*sp:=by
  by_contra O
  have C:azk [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,J,A,0,0,0,sp,0]
      (awW d true 0 0 0 S):=by
    refine aks ?_
    simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add] at O
    simp only[awW,lA,kY, ↓reduceIte]
    linarith
  obtain⟨ef,gr,her,lf⟩ := h.outside W hw hf
  have B:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,J,A,0,0,0,sp,0] bFE:=by
    unfold bFE
    exact⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),trivial⟩
  have j:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,J,A,0,0,0,sp,0]
      (awW d true 0 0 0 S::aep (b2D useSp ++ bFE) (aWD P)):=
    ⟨C,aaz (wx (wP R) B) (wz h wc)⟩
  have hH:=h.q.hH
  have s:bhR k r e w a H G c b v i p T u z L J A 0 0 0 sp 0 .HZ:=
    ⟨by omega,le_rfl,Q,(by intro h;cases h),fun _=>M,(by intro h;cases h),
     fun _=>W,fun _=>⟨hf,hp⟩,(by intro h;cases h),(by intro h;cases h),
     (by intro h;cases h),(by intro h;cases h)⟩
  cases m with
  | g=>
    rcases V with _ | ⟨D,_ | ⟨E,_ | ⟨I,_ | ⟨U,_ | ⟨t4,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | _⟩⟩⟩⟩⟩⟩⟩⟩<;>
      simp only[ctj,a8t,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at t<;>try contradiction
    obtain⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := t
    obtain⟨qf,more⟩ := o
    change bt7 H (k-r+w) A at qf
    rcases qf with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y,K⟩ | ⟨x,y,K⟩ | ⟨x,y⟩
    · rcases ubV M oT (-1) with wb | we
      · rcases more.2 oT with F | wa
        . apply wv h s l E _ _ h1
          exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),trivial⟩ j
        . apply wv h s l I _ _ h2
          exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),trivial⟩ j
      . apply wv h s l D _ _ h0
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ j
    · rcases h.cEE W more x with wf | wd
      . apply wv h s l U _ _ h3
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ j
      . apply wv h s l t4 _ _ h4
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ j
    . apply wv h s l t5 _ _ h5
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
    . apply wv h s l t6 _ _ h6
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),trivial⟩ j
    . apply wv h s l t7 _ _ h7
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ j
  | f=>
    rcases V with _ | ⟨D,_ | ⟨E,_ | ⟨I,_ | _⟩⟩⟩<;>
      simp only[ctj,a8t,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at t<;>try contradiction
    obtain⟨h0,h1,h2⟩ := t
    obtain⟨qf,fx⟩ := o
    change cd3 H (k-r+w) A at qf
    rcases qf with ⟨x,y⟩ | ⟨x,y⟩
    · rcases fx oT with F | wa
      . apply wv h s l D _ _ h0
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ j
      . apply wv h s l E _ _ h1
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),trivial⟩ j
    . apply wv h s l I _ _ h2
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ j
  | p=>
    rcases V with _ | ⟨D,_ | ⟨E,_ | ⟨I,_ | ⟨U,_ | _⟩⟩⟩⟩<;>
      simp only[ctj,a8t,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at t<;>try contradiction
    obtain⟨h0,h1,h2,h3⟩ := t
    change TU.p.spec.low*H+TU.p.spec.penalty*min 0 (4*(k-r+w))<=A at o
    have n:=ucN o hp
    simp[TU.spec] at n
    rcases n with ⟨x,y⟩ | ⟨x,y,K⟩ | ⟨x,y,K⟩ | ⟨x,y⟩
    . apply wv h s l D _ _ h0
      exact aaz ⟨wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    . apply wv h s l E _ _ h1
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    . apply wv h s l I _ _ h2
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    . apply wv h s l U _ _ h3
      exact aaz ⟨wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
  | a=>
    rcases V with _ | ⟨D,_ | ⟨E,_ | ⟨I,_ | ⟨U,_ | _⟩⟩⟩⟩<;>
      simp only[ctj,a8t,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at t<;>try contradiction
    obtain⟨h0,h1,h2,h3⟩ := t
    change TU.a.spec.low*H+TU.a.spec.penalty*min 0 (4*(k-r+w))<=A at o
    have n:=ucN o hp
    simp[TU.spec] at n
    rcases n with ⟨x,y⟩ | ⟨x,y,K⟩ | ⟨x,y,K⟩ | ⟨x,y⟩
    . apply wv h s l D _ _ h0
      exact aaz ⟨wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    . apply wv h s l E _ _ h1
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    . apply wv h s l I _ _ h2
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
    . apply wv h s l U _ _ h3
      exact aaz ⟨wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec];omega),trivial⟩ j
  | even=>exact(N rfl).elim
private lemma wG{k r e w a H G c b v i p T u z L l o sp P S:Int}
    {m:TU}{d:jA}{useSp:Bool}{O:List O9}
    (A:0<=sp)(B:useSp=true->2*r-w+2*i-4*v-u<=sp)
    (h:uba k r e w a H G c b v i p T u z L l)(I:ubJ P H)
    (N:H<=G)(ie:i+v<=e)(hk:k=r-w)(hs:3*w<=2*r+3*i-4*v)
    (R:v=1->2<=r)(hL:0<=L)(hX:-H<=l)
    (s:aqf m.spec G H a r w i L l o)
    {paid:Bool}(g:paid=true->b<=0\/p<=0\/1<=T\/1<=sp)
    (y:a8t paid .KI (awW d true 0 0 0 S::aep (b2D useSp ++ bFt) (aWD P)) (en5 m) O=true):
    0<=d.MS k r e w a G c b v i p T u z L l o e+S*sp:=by
  by_contra x
  rcases O with _ | ⟨U,_ | ⟨V,_ | ⟨W,_ | ⟨F,_ | ⟨t4,_ | _⟩⟩⟩⟩⟩<;>
    simp only[en5,a8t,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at y<;>try contradiction
  obtain⟨h0,h1,h2,h3,h4⟩ := y
  obtain⟨M,nu,lmu,xmu,nuq,Tj,eqn⟩ := s
  have rv:2*v<=r:=h.cVX R
  have hH:=h.q.hH
  have n:azk [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,l,o,0,0,0,sp,M]
      (awW d true 0 0 0 S):=by
    refine aks ?_
    simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add] at x
    simp only[awW,lA,kY, ↓reduceIte]
    linarith
  have j:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,l,o,0,0,0,sp,M] bFt:=by
    unfold bFt
    exact⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩
  have f:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,l,o,0,0,0,sp,M]
      (awW d true 0 0 0 S::aep (b2D useSp ++ bFt) (aWD P)):=
    ⟨n,aaz (wx (wP B) j) (wz h I)⟩
  have t:bhR k r e w a H G c b v i p T u z L l o 0 0 0 sp M .KI:=
    ⟨by omega,le_rfl,A,(by intro h;cases h),(by intro h;cases h),(by intro h;cases h),
     fun _=>N,(by intro h;cases h),fun _=>⟨nu,nuq⟩,(by intro h;cases h),
     (by intro h;cases h),(by intro h;cases h)⟩
  rcases h.step N with E | K
  · rcases eqn E with ⟨C,D⟩ | ⟨C,D,J,Q⟩ | ⟨C,D,J,Q⟩ | ⟨C,D,J⟩
    . apply wv h t g U _ _ h0
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];linarith),trivial⟩ f
    . apply wv h t g V _ _ h1
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];linarith),trivial⟩ f
    . apply wv h t g W _ _ h2
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];linarith),trivial⟩ f
    . apply wv h t g F _ _ h3
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];linarith),trivial⟩ f
  · have hy:=Tj oT
    apply wv h t g t4 _ _ h4
    exact aaz ⟨wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];linarith),trivial⟩ f
private lemma wF{k r e w a H G c b v i p T u z L s t sp P S:Int}
    {m:TU}{d:jA}{useSp:Bool}{tm:List O9}
    (o:0<=sp)(K:useSp=true->2*r-w+2*i-4*v-u<=sp)
    (h:uba k r e w a H G c b v i p T u z L s)(U:ubJ P H)(A:H∣4*(k-r+w))
    (l:High53 k r e w a H G b v i)(D:m.main H (k-r+w) G L s t)
    {paid:Bool}(j:paid=true->b<=0\/p<=0\/1<=T\/1<=sp)
    (J:duh paid (awW d true 0 0 0 S::aep (b2D useSp ++ bl3) (aWD P)) (enF m) tm=true):
    0<=d.MS k r e w a G c b v i p T u z L s t e+S*sp:=by
  by_contra I
  rcases tm with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | ⟨t8,_ | ⟨t9,_ | ⟨V,_ | ⟨W,_ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩<;>
    simp only[enF,duh,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at J<;>try contradiction
  obtain⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,rR,lW⟩ := J
  have B:azk [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,s,t,0,0,0,sp,0]
      (awW d true 0 0 0 S):=by
    refine aks ?_
    simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add] at I
    simp only[awW,lA,kY, ↓reduceIte]
    linarith
  have M:=l.hi;have ie:=l.src;have hw:=l.hw
  have wf:=l.eq;have wg:=l.w2;have wh:=l.w5
  obtain⟨lm,la,lb⟩ := h.amH l
  have n:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,s,t,0,0,0,sp,0] bl3:=by
    unfold bl3
    exact⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩
  have g:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,s,t,0,0,0,sp,0]
      (awW d true 0 0 0 S::aep (b2D useSp ++ bl3) (aWD P)):=
    ⟨B,aaz (wx (wP K) n) (wz h U)⟩
  have hH:=h.q.hH
  obtain⟨Tj,hb2,hb3,one,se⟩ := D
  have f:bhR k r e w a H G c b v i p T u z L s t 0 0 0 sp 0 .main:=
    ⟨by omega,le_rfl,o,(by intro h;cases h),fun _=>A,(by intro h;cases h),
     fun _=>M,(by intro h;cases h),(by intro h;cases h),fun _=>l,
     (by intro h;cases h),(by intro h;cases h)⟩
  rcases h.bucket M with E | ⟨Q,we⟩ | ⟨R,wc⟩ | ⟨wb,wd⟩
  · rcases one E with ⟨x,y,C,c4⟩ | ⟨x,y,C⟩ | ⟨x,y,C⟩ | ⟨x,y⟩ | ⟨x,y,C,c4⟩ | ⟨x,y,C⟩ | ⟨x,y,C,_⟩ | ⟨x,y⟩
    . apply wv h f j t0 _ _ h0
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];linarith),trivial⟩ g
    . apply wv h f j t1 _ _ h1
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];linarith),trivial⟩ g
    . apply wv h f j t2 _ _ h2
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];linarith),trivial⟩ g
    . apply wv h f j t3 _ _ h3
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];linarith),trivial⟩ g
    . apply wv h f j t4 _ _ h4
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];linarith),trivial⟩ g
    . apply wv h f j t5 _ _ h5
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];linarith),trivial⟩ g
    . apply wv h f j t6 _ _ h6
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];linarith),trivial⟩ g
    · rcases se E x with ⟨e7,y7⟩ | wa
      · have wi:eCc m*H<=t:=by
          cases m<;>simpa [eCc] using y7
        apply wv h f j t7 _ _ h7
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ g
      . apply wv h f j t8 _ _ h8
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];linarith),trivial⟩ g
  · have F:=Tj oT
    have N:bhR k r e w a H G c b v i p T u z L s t 0 0 0 sp 0 .main2H:=
      ⟨by omega,le_rfl,o,(by intro h;cases h),fun _=>A,(by intro h;cases h),
       fun _=>M,(by intro h;cases h),(by intro h;cases h),fun _=>l,
       fun _=>hb2 Q,(by intro h;cases h)⟩
    apply wv h N j t9 _ _ h9
    exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];linarith),trivial⟩ g
  · have F:=Tj oT
    have O:bhR k r e w a H G c b v i p T u z L s t 0 0 0 sp 0 .main3H:=
      ⟨by omega,le_rfl,o,(by intro h;cases h),fun _=>A,(by intro h;cases h),
       fun _=>M,(by intro h;cases h),(by intro h;cases h),fun _=>l,
       (by intro h;cases h),fun _=>hb3 R⟩
    apply wv h O j V _ _ rR
    exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];linarith),trivial⟩ g
  · have F:=Tj oT
    apply wv h f j W _ _ lW
    exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];linarith),trivial⟩ g
lemma iqo(m:TU)(P:Int)(d:jA)(S O R Q:List O9)
    (o:m ≠ .even)
    (j:cqY m P d 0 false S O R Q=true):Rules53 m P d:=by
  unfold cqY cPh at j
  simp only[Bool.and_eq_true] at j
  refine⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L y A h g l N f
    simpa using wH (sp:=0) le_rfl o h g l N f (paid:=false) (fun q=>by cases q) j.1.1.1
  · intro k r e w a H G c b v i p T u z L y A h g l t x M D I f
    have n:=wM (useSp:=false) o le_rfl (fun h=>by cases h) h g l t x M D I f (paid:=false) (fun q=>by cases q) j.1.1.2
    simpa using n
  · intro k r e w a H G c b v i p T u z L y A h g t x E J K B C f
    have n:=wG (useSp:=false) le_rfl (fun h=>by cases h) h g t x E J K B C f (paid:=false) (fun q=>by cases q) j.1.2
    simpa using n
  · intro k r e w a H G c b v i p T u z L y A h g l s f
    have n:=wF (useSp:=false) le_rfl (fun h=>by cases h) h g l s f (paid:=false) (fun q=>by cases q) j.2
    simpa using n
lemma iiB(m:TU)(P:Int)(d:jA)(x:Int)(V R U S:List O9)
    (q:m ≠ .even)
    (n:cqY m P d x true V R U S=true):adu m P d x:=by
  unfold cqY cPh at n
  simp only[Bool.and_eq_true] at n
  refine⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L B C h l o Q f
    simpa using wH (sp:=0) le_rfl q h l o Q f (paid:=false) (fun s=>by cases s) n.1.1.1
  · intro k r e w a H G c b v i p T u z L B C sp g j h l o y A O I K f
    exact wM (useSp:=true) q g (fun _=>j) h l o y A O I K f (paid:=false) (fun s=>by cases s) n.1.1.2
  · intro k r e w a H G c b v i p T u z L B C sp g j h l y A J M N D E f
    exact wG (useSp:=true) g (fun _=>j) h l y A J M N D E f (paid:=false) (fun s=>by cases s) n.1.2
  · intro k r e w a H G c b v i p T u z L B C sp g j h l o t f
    exact wF (useSp:=true) g (fun _=>j) h l o t f (paid:=false) (fun s=>by cases s) n.2
lemma brX(m:TU)(P:Int)(d:jA)(S:Int)(R N Q O:List O9)
    (o:m ≠ .even)
    (j:cPh true S m P d S false R N Q O=true):bdv m P d S:=by
  unfold cPh at j
  simp only[Bool.and_eq_true] at j
  refine⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L x y h g l M f
    exact wH (dxB b p T) o h g l M f (paid:=true) (fun _=>dwB h.pay.OY.1) j.1.1.1
  · intro k r e w a H G c b v i p T u z L x y h g l s t K C E f
    have n:=wM (useSp:=false) o (dxB b p T) (fun h=>by cases h) h g l s t K C E f (paid:=true) (fun _=>dwB h.pay.OY.1) j.1.1.2
    simpa using n
  · intro k r e w a H G c b v i p T u z L x y h g s t D I J A B f
    have n:=wG (useSp:=false) (dxB b p T) (fun h=>by cases h) h g s t D I J A B f (paid:=true) (fun _=>dwB h.pay.OY.1) j.1.2
    simpa using n
  · intro k r e w a H G c b v i p T u z L x y h g l q f
    have n:=wF (useSp:=false) (dxB b p T) (fun h=>by cases h) h g l q f (paid:=true) (fun _=>dwB h.pay.OY.1) j.2
    simpa using n
end Full24AndRules53
section MixJetAndUAos
open ProximityPrize.SubmissionBinaryLower.jZ ProximityPrize.SubmissionBinaryLower.jZ.jY
def fkV:KH:=Rw [(16,1)]
def eCv:KH:=Rw [(0,1),(16,1),(7,-1)]
def ga5:KH:=Rw [(0,1),(18,1),(7,1)]
def bHT(useMt:Bool):List KH:=match useMt with | true=>[f2N] | false=>[]
def aHk(useMt:Bool):Int:=match useMt with | true=>25 | false=>0
def bHU(b:Bool)(r:KH):List KH:=match b with | true=>[r] | false=>[]
private lemma wC{k r e w a H G c b v i p T u z L g h j yJ f sp M:Int}{useMt:Bool}
  (d:useMt=true->T-2<=f):
  ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,g,h,j,yJ,f,sp,M] (bHT useMt):=by
 cases useMt
 ·trivial
 ·exact⟨aks (by have:=d rfl;simp[lA,kY];omega),trivial⟩
private lemma wy{env:List Int}{b:Bool}{r:KH}(h:b=true->azk env r):
  ama env (bHU b r):=by
 cases b
 ·trivial
 ·exact⟨h rfl,trivial⟩
def cca:Gj.Branch->Bool | .d=>true | _=>false
def cud:Gj.Branch->Bool | .z=>true | _=>false
def ctJ:Gj.KO->Bool | .psi=>true | _=>false
def a5x(s:Spec):Prop:=
 s.near1<=s.near2/\s.near2<=s.near3/\s.near3<=s.near4/\0<=s.multi
private lemma wT{s:Spec}{H t z L d y:Int}
    (f:16<=H)(e:jZ.jY.Zero s H t z L d y):
    (t=0->z < H->0<=y) /\
    (t=0->H<=z->min 0 s.zero*H<=y) /\
    (4*t=H->z < H->s.one*H<=y) /\
    (4*t=H->H<=z->min s.one s.zero*H<=y) /\
    (2*H<=4*t->s.low*H<=y) /\
    (4*t=-H->z < H -> -H<=d/\s.minus*H<=y) /\
    (4*t=-H->H<=z->min s.minus s.zero*H<=y) /\
    (4*t=-H->H<=z->d < -H->s.zero*H<=y) /\
    (4*t <=-2*H->s.low*H+s.penalty*(4*t)<=y):=by
  rcases e with ⟨a,_,_,b⟩ | ⟨a,_,_,c,b⟩ | ⟨a,b⟩ | ⟨a,c,b⟩ | ⟨a,b⟩ | ⟨a,c,b⟩ | ⟨a,c,b⟩ | ⟨a,b⟩
  · refine⟨fun _ _=>b,fun _ _=>by have:=min_le_left 0 s.zero;nlinarith,
      fun h _=>by omega,fun h _=>by omega,fun h=>by omega,
      fun h _=>by omega,fun h _=>by omega,fun h _ _=>by omega,fun h=>by omega⟩
  · refine⟨fun _ h=>by omega,fun _ _=>by have:=min_le_right 0 s.zero;nlinarith,
      fun h _=>by omega,fun h _=>by omega,fun h=>by omega,
      fun h _=>by omega,fun h _=>by omega,fun h _ _=>by omega,fun h=>by omega⟩
  · refine⟨fun h _=>by omega,fun h _=>by omega,
      fun _ _=>b,fun _ _=>by have:=min_le_left s.one s.zero;nlinarith,
      fun h=>by omega,fun h _=>by omega,fun h _=>by omega,fun h _ _=>by omega,fun h=>by omega⟩
  · refine⟨fun h _=>by omega,fun h _=>by omega,
      fun _ h=>by omega,fun _ _=>by have:=min_le_right s.one s.zero;nlinarith,
      fun h=>by omega,fun h _=>by omega,fun h _=>by omega,fun h _ _=>by omega,fun h=>by omega⟩
  · refine⟨fun h _=>by omega,fun h _=>by omega,
      fun h _=>by omega,fun h _=>by omega,
      fun _=>b,fun h _=>by omega,fun h _=>by omega,fun h _ _=>by omega,fun h=>by omega⟩
  · refine⟨fun h _=>by omega,fun h _=>by omega,
      fun h _=>by omega,fun h _=>by omega,fun h=>by omega,
      fun _ _=>⟨c,b⟩,fun _ _=>by have:=min_le_left s.minus s.zero;nlinarith,
      fun _ _ h=>by omega,fun h=>by omega⟩
  · refine⟨fun h _=>by omega,fun h _=>by omega,
      fun h _=>by omega,fun h _=>by omega,fun h=>by omega,
      fun _ h=>by omega,fun _ _=>by have:=min_le_right s.minus s.zero;nlinarith,
      fun _ _ _=>b,fun h=>by omega⟩
  · refine⟨fun h _=>by omega,fun h _=>by omega,
      fun h _=>by omega,fun h _=>by omega,fun h=>by omega,
      fun h _=>by omega,fun h _=>by omega,fun h _ _=>by omega,fun _=>b⟩
private lemma wO{s:Spec}{H L b y M U:Int}
    (j:0 < H)(g:a5x s)(k:U<=M)
    (f:(M<=H/\s.near1*H<=y) \/
           (M<=2*H/\2*H<=L/\0<=b/\s.near2*H<=y) \/
           (M<=3*H/\2*H<=L/\H<=b/\s.near3*H<=y) \/
           (4*H<=L/\3*H<=b/\s.near4*H<=y)):
    (U<=H->s.near1*H<=y) /\
    (H < U->U<=2*H->2*H<=L/\0<=b/\s.near2*H<=y) /\
    (2*H < U->U<=3*H->2*H<=L/\H<=b/\s.near3*H<=y) /\
    (3*H < U->4*H<=L/\3*H<=b/\s.near4*H<=y):=by
  obtain⟨qG,My,h34,_⟩ := g
  rcases f with ⟨d,a⟩ | ⟨d,a,c,e⟩ | ⟨d,a,c,e⟩ | ⟨d,a,c⟩
  ·exact⟨fun _=>a,fun h _=>by omega,fun h _=>by omega,fun h=>by omega⟩
  ·exact⟨fun _=>by nlinarith,fun _ _=>⟨a,c,e⟩,fun h _=>by omega,fun h=>by omega⟩
  · exact⟨fun _=>by nlinarith,fun _ _=>⟨a,by omega,by nlinarith⟩,
           fun _ _=>⟨a,c,e⟩,fun h=>by omega⟩
  · exact⟨fun _=>by nlinarith,fun _ _=>⟨by omega,by omega,by nlinarith⟩,
           fun _ _=>⟨by omega,by omega,by nlinarith⟩,fun _=>⟨d,a,c⟩⟩
private lemma wS{s:Spec}{H t L e y:Int}
    (f:16<=H)(c:ase s H t L e y):
    (4*t=0->s.main0*H<=y) /\
    (4*t=H->s.main1*H<=y) /\
    (4*t=2*H->s.main2*H<=y) /\
    (4*t=3*H->s.main3*H<=y) /\
    (4*t=4*H->s.main4*H<=y) /\
    (4*t=5*H->s.main5*H<=y) /\
    (4*t=6*H->s.main6*H<=y/\s.skip=false) /\
    (7*H<=4*t->s.main7*H<=y):=by
  rcases c with ⟨a,_,_,b⟩ | ⟨a,_,b⟩ | ⟨a,_,b⟩ | ⟨a,b⟩ | ⟨a,_,_,b⟩ | ⟨a,_,b⟩ | ⟨a,_,b,d⟩ | ⟨a,b⟩
  · exact⟨fun _=>b,fun h=>by omega,fun h=>by omega,fun h=>by omega,
           fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega⟩
  · exact⟨fun h=>by omega,fun _=>b,fun h=>by omega,fun h=>by omega,
           fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega⟩
  · exact⟨fun h=>by omega,fun h=>by omega,fun _=>b,fun h=>by omega,
           fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega⟩
  · exact⟨fun h=>by omega,fun h=>by omega,fun h=>by omega,fun _=>b,
           fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega⟩
  · exact⟨fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega,
           fun _=>b,fun h=>by omega,fun h=>by omega,fun h=>by omega⟩
  · exact⟨fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega,
           fun h=>by omega,fun _=>b,fun h=>by omega,fun h=>by omega⟩
  · exact⟨fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega,
           fun h=>by omega,fun h=>by omega,fun _=>⟨b,d⟩,fun h=>by omega⟩
  · exact⟨fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega,
           fun h=>by omega,fun h=>by omega,fun h=>by omega,fun _=>b⟩
def emS(a sJ:Spec)(useHz useD usePsi:Bool):List (List KH):=
 let b:KH:=if useHz then fkV else eCv
 let c:=bHU (useHz && useD) (adt 21 2)
 let d:=bHU (useHz && useD) (adt 21 4)
 let e:=bHU (useHz && usePsi) (adt 20 (-4))
 [
  [chZ,chY,a1z,blr,adt 19 0,b,adt 20 0,adt 21 0],
  [chZ,chY,a1z,blr,adt 19 0,b9G,adt 20 (min 0 a.zero),adt 21 (min 0 sJ.zero)],
  [aqs 1,aqN 1,adt 19 (-4),b,adt 20 a.one,adt 21 sJ.one],
  [aqs 1,aqN 1,adt 19 (-4),b9G,adt 20 (min a.one a.zero),adt 21 (min sJ.one sJ.zero)],
  [aqs 2,aqN 2,adt 19 (-8),adt 20 a.low,adt 21 sJ.low],
  [aqN 3,adt 19 (-12),adt 20 a.low,adt 21 sJ.low],
  [aqs (-1),aqN (-1),aGf 19 0 3,byQ,b,bSy,adt 20 a.minus,adt 21 sJ.minus] ++ c,
  [aqs (-1),aqN (-1),aGf 19 0 3,byQ,b9G,bSy,adt 20 (min a.minus a.zero),adt 21 (min sJ.minus sJ.zero)],
  [aqs (-1),aqN (-1),aGf 19 0 3,byQ,b9G,ga5,adt 20 a.zero,adt 21 sJ.zero],
  [aqs (-2),aqN (-2),aGf 19 0 3,byQ,b,aGf 20 a.low a.penalty,aGf 21 sJ.low sJ.penalty] ++ e ++ d,
  [aqs (-2),aqN (-2),aGf 19 0 3,byQ,b9G,aGf 20 a.low a.penalty,aGf 21 sJ.low sJ.penalty],
  [aqs (-3),aGf 19 0 3,byQ,aGf 20 a.low a.penalty,aGf 21 sJ.low sJ.penalty]
 ]
def enE(a sJ:Spec):List (List KH):=[
 [aqs 0,aqN 0,aGf 19 (-12) 3,aGf 20 a.low a.penalty,adt 21 sJ.low],
 [aqs (-1),aGf 19 (-12) 3,eyQ,aGf 20 a.low a.penalty,adt 21 sJ.low],
 [aqs (-1),aGf 19 (-12) 3,eyR,aGf 20 a.low a.penalty,adt 21 sJ.low],
 [aqs 1,aqN 1,adt 19 (-12),blr,adt 20 a.low,adt 21 sJ.low],
 [aqs 1,aqN 1,adt 19 (-12),dNJ,adt 20 a.low,adt 21 sJ.low],
 [aqN 2,aqs 4,aGf 19 (-15) 3,adt 20 a.low,adt 21 sJ.low],
 [aqN 5,aqs 6,adt 19 (-4),adt 20 a.low,adt 21 sJ.low],
 [aqN 7,adt 19 (-12),adt 20 a.low,adt 21 sJ.low]
]
def emR(a sJ:Spec)(useJLogZ:Bool):List (List KH):=
 let b:=bHU useJLogZ bBU
 let c:=bHU useJLogZ eOJ
 [
  [aIX,aIW,cBF 1,adt 19 (-5),adt 20 a.near1,adt 21 sJ.near1] ++ b,
  [aIX,aIW,cBF 2,bBU,blr,adt 19 2,adt 20 a.near2,adt 21 sJ.near2] ++ b,
  [aIX,aIW,cBF 3,bBU,hyx,adt 19 9,adt 20 a.near3,adt 21 sJ.near3] ++ b,
  [aIX,aIW,gy9,gza,adt 19 9,adt 20 a.near4,adt 21 sJ.near4] ++ b ++ c,
  [dNJ,dDA 19 (-3) 3,dDA 20 a.Tj a.multi,dDA 21 sJ.Tj sJ.multi]
 ]
def dua(a:List KH):List (ar6×List KH×Bool)->List O9->Bool
 | [],[]=>true
 | (fld,r,sk)::rs,t::ts=>
  (if sk then true else dw3 fld (aep r a) t) && dua a rs ts
 | _,_=>false
def elT(a sJ:Spec)(useJLogZ usePsi3H useMt:Bool):List (ar6×List KH×Bool):=
 let b:=if useMt then ar6.mainMt else ar6.main
 let e:=if useMt then ar6.main2HMt else ar6.main2H
 let f:=if useMt then ar6.main3HMt else ar6.main3H
 let c:=bHU useJLogZ bBU
 let g:=bHU usePsi3H (adt 20 (-3))
 let d:=a.skip || sJ.skip
 [
  (b,[aIX,aIW,aqs 0,aqN 0,a1z,bSy,adt 19 (-12),adt 20 a.main0,adt 21 sJ.main0] ++ c,false),
  (b,[aIX,aIW,aqs 1,aqN 1,blr,adt 19 (-12),adt 20 a.main1,adt 21 sJ.main1],false),
  (b,[aIX,aIW,aqs 2,aqN 2,a1z,adt 19 (-9),adt 20 a.main2,adt 21 sJ.main2] ++ c,false),
  (b,[aIX,aIW,aqs 3,aqN 3,adt 19 (-6),adt 20 a.main3,adt 21 sJ.main3] ++ g,false),
  (b,[aIX,aIW,aqs 4,aqN 4,a1z,bSy,adt 19 (-3),adt 20 a.main4,adt 21 sJ.main4] ++ c,false),
  (b,[aIX,aIW,aqs 5,aqN 5,blr,adt 19 0,adt 20 a.main5,adt 21 sJ.main5],false),
  (b,[aIX,aIW,aqs 6,aqN 6,a1z,adt 19 (-4),adt 20 a.main6,adt 21 sJ.main6] ++ c,d),
  (b,[aIX,aIW,aqs 7,aqN 7,adt 19 (-12),adt 19 (-8),adt 20 a.main7,adt 21 sJ.main7],false),
  (b,[aIX,aIW,aqN 8,adt 19 (-12),adt 20 a.main7,adt 21 sJ.main7],false),
  (e,[dHE,dHD,dNN,dNM,adt 19 (-3),adt 20 a.Tj,adt 21 sJ.Tj],false),
  (f,[dHG,dHF,dHB,adt 19 (-3),adt 20 a.Tj,adt 21 sJ.Tj],false),
  (b,[dNK,dNL,adt 19 (-3),adt 20 a.Tj,adt 21 sJ.Tj],false)
 ]
def bNW(e sJ:Spec)(useHz useD usePsi useJLogZ useMt:Bool)
  (P:Int)(d:jA)(C E:Int)(m j l k:List O9):Bool:=
 let a:=aWD P
 let b:=bHT useMt
 let c:=aHk useMt
 let h:=if useMt then ar6.zeroMt else ar6.zero
 let f:=if useMt then ar6.farMt else ar6.HZ
 let g:=if useMt then ar6.nearMt else ar6.KI
 bFp h (awW d false c C E 0::aep (b ++ bl4) a) (emS e sJ useHz useD usePsi) m &&
 bFp f (awW d true c C E 0::aep (b ++ bFE) a) (enE e sJ) j &&
 bFp g (awW d true c C E 0::aep (b ++ bFt) a) (emR e sJ useJLogZ) l &&
 dua (awW d true c C E 0::aep (b ++ bl3) a) (elT e sJ useJLogZ (useHz && usePsi && useD) useMt) k
private lemma wL{k r e w a H c b v i p T u z L x J K yJ P C E:Int}{d:jA}
    {sW sJ:Spec}{useHz useD usePsi useMt:Bool}{tz:List O9}
    (h:uba k r e w a H 0 c b v i p T u z L x)(wh:ubJ P H)(Q:H∣4*(k-r+w))
    (hz:aUU k r e w v i)(D:TU.g.zero H (k-r+w) z L x J)
    (wi:jZ.jY.Zero sW H (k-r+w) z L x K)(wg:jZ.jY.Zero sJ H (k-r+w) z L x yJ)
    (M:useHz=true->H∣z)
    (wa:(useHz && useD)=true->z=0->4*(k-r+w)=-H->2*H<=yJ)
    (wb:(useHz && useD)=true->z=0->4*(k-r+w)=-2*H->4*H<=yJ)
    (we:(useHz && usePsi)=true->z=0->4*(k-r+w)=-2*H -> -4*H<=K)
    (W:bFp (if useMt then ar6.zeroMt else ar6.zero)
      (awW d false (aHk useMt) C E 0::aep (bHT useMt ++ bl4) (aWD P))
      (emS sW sJ useHz useD usePsi) tz=true):
    0<=d.MS k r e w a 0 c b v i (p+aHk useMt*max (T-2) 0) T u z L x J 0+C*K+E*yJ:=by
  by_contra V
  rcases tz with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | ⟨t8,_ | ⟨t9,_ | ⟨wj,_ | ⟨wk,_ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩<;>
    simp only[emS,bFp,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at W<;>try contradiction
  obtain⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,rR,lW⟩ := W
  set O:Int:=max (T-2) 0
  have S:0<=O:=le_max_right _ _
  have U:T-2<=O:=le_max_left _ _
  have N:azk [1,k,r,e,w,a,a-a % 2,H,0,c,b,v,i,p,T,u,z,L,x,J,K,yJ,O,0,0]
      (awW d false (aHk useMt) C E 0):=by
    refine aks ?_
    simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add] at V
    simp only[awW,lA,kY,Bool.false_eq_true, ↓reduceIte]
    linarith
  obtain⟨n1,n2,n3,n4,n5,n6,_⟩ := h.noG hz
  have wo:=hz.hw
  have wc:ama [1,k,r,e,w,a,a-a % 2,H,0,c,b,v,i,p,T,u,z,L,x,J,K,yJ,O,0,0] bl4:=by
    unfold bl4
    exact⟨wu (by simp[lA,kY]),
     wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
     wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
     wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
     wu (by simp[lA,kY];omega),trivial⟩
  have f:ama [1,k,r,e,w,a,a-a % 2,H,0,c,b,v,i,p,T,u,z,L,x,J,K,yJ,O,0,0]
      (awW d false (aHk useMt) C E 0::aep (bHT useMt ++ bl4) (aWD P)):=
    ⟨N,aaz (wx (wC (fun _=>U)) wc) (wz h wh)⟩
  have y:bhR k r e w a H 0 c b v i p T u z L x J K yJ O 0 0 (if useMt then ar6.zeroMt else ar6.zero):=
    ⟨le_rfl,S,le_rfl,(fun _=>rfl),(fun _=>Q),(fun _=>⟨rfl,hz⟩),
     (by cases useMt<;>simp[aEY]),(by cases useMt<;>simp[bG9]),
     (by cases useMt<;>simp[bsJ]),(by cases useMt<;>simp[bsI]),
     (by cases useMt<;>simp[b1R]),(by cases useMt<;>simp[b1S])⟩
  have hH:=h.q.hH;have ws:=h.cz
  have wf:4*(k-r+w) <=-H->H<=4*r-4*e+8*i:=by
    intro h4;obtain⟨qH,hqH⟩ := h.hd
    have wn:=h.q.hp;have wm:=h.q.he.1;have wp:=h.q.hi;have wr:=h.q.hv.1;omega
  have m:z < H->useHz=true->z=0:=by
    intro R s;obtain⟨qz,hqz⟩ := M s;have:qz=0:=by nlinarith
    rw[hqz,this,mul_zero]
  have j:z < H ->
      azk [1,k,r,e,w,a,a-a % 2,H,0,c,b,v,i,p,T,u,z,L,x,J,K,yJ,O,0,0]
        (if useHz then fkV else eCv):=by
    intro R
    by_cases s:useHz=true
    ·rw[if_pos s];have:=m R s;exact aks (by simp[fkV,lA,kY];omega)
    ·rw[if_neg s];exact aks (by simp[eCv,lA,kY];omega)
  obtain⟨w0,w0z,w1,w1z,w2p,wm1,wm1z,wm1x,wm2⟩ := wT hH wi
  obtain⟨j0,j0z,j1,j1z,j2p,jm1,jm1z,jm1x,jm2⟩ := wT hH wg
  change aS9 H (k-r+w) L x J at D
  rcases D with ⟨t,F,c3,c4⟩ | ⟨t,F⟩ | ⟨t,F⟩ | ⟨t,F⟩ | ⟨t,F⟩
  · by_cases l:z < H
    · have:=w0 t l;have:=j0 t l
      apply ww h y t0 _ _ h0
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),j l,
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩ f
    · have o:H<=z:=by omega
      have:=w0z t o;have:=j0z t o
      apply ww h y t1 _ _ h1
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
  · by_cases l:z < H
    · have:=w1 t l;have:=j1 t l
      apply ww h y t2 _ _ h2
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),j l,
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
    · have o:H<=z:=by omega
      have:=w1z t o;have:=j1z t o
      apply ww h y t3 _ _ h3
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
  · have:=w2p oT;have:=j2p oT
    apply ww h y t4 _ _ h4
    exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
  · have:=w2p oT;have:=j2p oT
    apply ww h y t5 _ _ h5
    exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
  · have wd:=wf t
    obtain⟨qt,hqt⟩ := Q
    have A:qt=-1\/qt=-2\/qt <=-3:=by
      have:qt <=-1:=by nlinarith
      omega
    rcases A with rfl | rfl | wq
    · have n:4*(k-r+w)=-H:=by linarith
      by_cases l:z < H
      · obtain⟨hx,hyw⟩ := wm1 n l
        obtain⟨_,hyj⟩ := jm1 n l
        apply ww h y t6 _ _ h6
        refine aaz (wx ?_ (wy fun s=> ?_)) f
        · exact⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            j l,wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩
        · have B:z=0:=m l (Bool.and_eq_true_iff.mp s).1
          have:=wa s B n
          exact wu (by simp[lA,kY];omega)
      · have o:H<=z:=by omega
        by_cases hx:-H<=x
        · have:=wm1z n o;have:=jm1z n o
          apply ww h y t7 _ _ h7
          exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
        · have I:x < -H:=by omega
          have:=wm1x n o I;have:=jm1x n o I
          apply ww h y t8 _ _ h8
          exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),aks (by simp[ga5,lA,kY];omega),
            wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
    · have G:4*(k-r+w)=-2*H:=by linarith
      have:=wm2 oT;have:=jm2 oT
      by_cases l:z < H
      · apply ww h y t9 _ _ h9
        refine aaz (wx (wx ?_ (wy fun s=> ?_)) (wy fun s=> ?_)) f
        · exact⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            j l,
            wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩
        · have B:z=0:=m l (Bool.and_eq_true_iff.mp s).1
          have:=we s B G
          exact wu (by simp[lA,kY];omega)
        · have B:z=0:=m l (Bool.and_eq_true_iff.mp s).1
          have:=wb s B G
          exact wu (by simp[lA,kY];omega)
      · have o:H<=z:=by omega
        apply ww h y wj _ _ rR
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
    · have wl:4*(k-r+w) <=-3*H:=by nlinarith
      have:=wm2 oT;have:=jm2 oT
      apply ww h y wk _ _ lW
      exact aaz ⟨wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
private lemma wN{k r e w a H G c b v i p T u z L y A t yJ P C E:Int}{d:jA}
    {I sJ:Spec}{useMt:Bool}{tf:List O9}
    (h:uba k r e w a H G c b v i p T u z L y)(F:ubJ P H)(K:H∣4*(k-r+w))
    (S:H<=G)(ie:i+v<=e)(hw:w<=r)
    (hf:2*G-i<=r\/2*G+a<=w+r)
    (hp:4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w))
    (J:TU.g.HZ H (k-r+w) G a k r w i y A)
    (o:I.low*H+I.penalty*min 0 (4*(k-r+w))<=t)
    (wf:sJ.low*H<=yJ)
    (Q:bFp (if useMt then ar6.farMt else ar6.HZ)
      (awW d true (aHk useMt) C E 0::aep (bHT useMt ++ bFE) (aWD P))
      (enE I sJ) tf=true):
    0<=d.MS k r e w a G c b v i (p+aHk useMt*max (T-2) 0) T u z L y A e+C*t+E*yJ:=by
  by_contra O
  rcases tf with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | _⟩⟩⟩⟩⟩⟩⟩⟩<;>
    simp only[enE,bFp,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at Q<;>try contradiction
  obtain⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := Q
  set D:Int:=max (T-2) 0
  have M:0<=D:=le_max_right _ _
  have N:T-2<=D:=le_max_left _ _
  have x:azk [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,y,A,t,yJ,D,0,0]
      (awW d true (aHk useMt) C E 0):=by
    refine aks ?_
    simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add] at O
    simp only[awW,lA,kY, ↓reduceIte]
    linarith
  obtain⟨ef,gr,her,lf⟩ := h.outside S hw hf
  have l:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,y,A,t,yJ,D,0,0] bFE:=by
    unfold bFE
    exact⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),trivial⟩
  have f:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,y,A,t,yJ,D,0,0]
      (awW d true (aHk useMt) C E 0::aep (bHT useMt ++ bFE) (aWD P)):=
    ⟨x,aaz (wx (wC (fun _=>N)) l) (wz h F)⟩
  have hH:=h.q.hH
  have s:bhR k r e w a H G c b v i p T u z L y A t yJ D 0 0 (if useMt then ar6.farMt else ar6.HZ):=
    ⟨by omega,M,le_rfl,(fun _=>rfl),(fun _=>K),(by cases useMt<;>simp[aEY]),
     (fun _=>S),(fun _=>⟨hf,hp⟩),(by cases useMt<;>simp[bsJ]),
     (by cases useMt<;>simp[bsI]),(by cases useMt<;>simp[b1R]),(by cases useMt<;>simp[b1S])⟩
  have m:4*(k-r+w)<=0->I.low*H+I.penalty*(4*(k-r+w))<=t:=by
    intro V;rw[min_eq_right V] at o;exact o
  have j:0<=4*(k-r+w)->I.low*H<=t:=by
    intro U;rw[min_eq_left U,mul_zero,add_zero] at o;exact o
  obtain⟨qf,more⟩ := J
  change bt7 H (k-r+w) A at qf
  rcases qf with ⟨B,R⟩ | ⟨B,R⟩ | ⟨B,R,c3⟩ | ⟨B,R,c3⟩ | ⟨B,R⟩
  · have n:=m B
    rcases ubV K oT (-1) with W | wb
    · rcases more.2 oT with wc | wd
      · apply ww h s t1 _ _ h1
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
      · apply ww h s t2 _ _ h2
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
    · apply ww h s t0 _ _ h0
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
  · have n:=j oT
    rcases h.cEE S more B with we | wa
    · apply ww h s t3 _ _ h3
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
    · apply ww h s t4 _ _ h4
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
  · have n:=j oT
    apply ww h s t5 _ _ h5
    exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
  · have n:=j oT
    apply ww h s t6 _ _ h6
    exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
  · have n:=j oT
    apply ww h s t7 _ _ h7
    exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ f
private lemma wK{k r e w a H G c b v i p T u z L l o s yJ P C E:Int}{d:jA}
    {F sJ:Spec}{useJLogZ useMt:Bool}{tn:List O9}
    (K:a5x F)(J:a5x sJ)
    (h:uba k r e w a H G c b v i p T u z L l)(wf:ubJ P H)
    (hg:H<=G)(ie:i+v<=e)(hk:k=r-w)(hs:3*w<=2*r+3*i-4*v)
    (hv:v=1->2<=r)(hL:0<=L)(hX:-H<=l)
    (A:aqf TU.g.spec G H a r w i L l o)
    (wg:aqf F G H a r w i L l s)
    (we:aqf sJ G H a r w i L l yJ)
    (D:useJLogZ=true->G=H->(0<=L->2*H<=L)/\(4*H<=L->6*H<=L))
    (Q:bFp (if useMt then ar6.nearMt else ar6.KI)
      (awW d true (aHk useMt) C E 0::aep (bHT useMt ++ bFt) (aWD P))
      (emR F sJ useJLogZ) tn=true):
    0<=d.MS k r e w a G c b v i (p+aHk useMt*max (T-2) 0) T u z L l o e+C*s+E*yJ:=by
  by_contra O
  rcases tn with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | _⟩⟩⟩⟩⟩<;>
    simp only[emR,bFp,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at Q<;>try contradiction
  obtain⟨h0,h1,h2,h3,h4⟩ := Q
  set t:Int:=max (T-2) 0
  have M:0<=t:=le_max_right _ _
  have N:T-2<=t:=le_max_left _ _
  obtain⟨M1,nu1,lmu1,xmu1,nuq1,rest1,eqn1⟩ := A
  obtain⟨M2,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩ := wg
  obtain⟨M3,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩ := we
  set U:Int:=min M1 (min M2 M3)
  have wb:U<=M1:=min_le_left _ _
  have wc:U<=M2:=le_trans (min_le_right _ _) (min_le_left _ _)
  have wd:U<=M3:=le_trans (min_le_right _ _) (min_le_right _ _)
  have wh:4*(a+2*G-w-r)<=U\/4*G-2*(r+i)<=U:=by
    by_cases wm:4*(a+2*G-w-r)<=4*G-2*(r+i)
    · left;have:4*(a+2*G-w-r)<=M1:=by rcases nu1 with h | h<;>omega
      have:4*(a+2*G-w-r)<=M2:=by rcases nu2 with h | h<;>omega
      have:4*(a+2*G-w-r)<=M3:=by rcases nu3 with h | h<;>omega
      exact le_min ‹_› (le_min ‹_› ‹_›)
    · right;have:4*G-2*(r+i)<=M1:=by rcases nu1 with h | h<;>omega
      have:4*G-2*(r+i)<=M2:=by rcases nu2 with h | h<;>omega
      have:4*G-2*(r+i)<=M3:=by rcases nu3 with h | h<;>omega
      exact le_min ‹_› (le_min ‹_› ‹_›)
  have R:4*G-H < U->4*G<=L/\4*G<=U:=by
    intro wn
    have⟨qL,S⟩ := nuq1 oT
    have⟨_,V⟩ := nuq2 oT
    have⟨_,W⟩ := nuq3 oT
    exact⟨qL,le_min S (le_min V W)⟩
  have rv:2*v<=r:=h.cVX hv
  have hH:=h.q.hH
  have x:azk [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,l,o,s,yJ,t,0,U]
      (awW d true (aHk useMt) C E 0):=by
    refine aks ?_
    simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add] at O
    simp only[awW,lA,kY, ↓reduceIte]
    linarith
  have n:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,l,o,s,yJ,t,0,U] bFt:=by
    unfold bFt
    exact⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩
  have f:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,l,o,s,yJ,t,0,U]
      (awW d true (aHk useMt) C E 0::aep (bHT useMt ++ bFt) (aWD P)):=
    ⟨x,aaz (wx (wC (fun _=>N)) n) (wz h wf)⟩
  have B:bhR k r e w a H G c b v i p T u z L l o s yJ t 0 U (if useMt then ar6.nearMt else ar6.KI):=
    ⟨by omega,M,le_rfl,(fun _=>rfl),(by cases useMt<;>simp[dzM,bsJ]),
     (by cases useMt<;>simp[aEY]),(fun _=>hg),(by cases useMt<;>simp[bG9]),
     (fun _=>⟨wh,R⟩),(by cases useMt<;>simp[bsI]),
     (by cases useMt<;>simp[b1R]),(by cases useMt<;>simp[b1S])⟩
  rcases h.step hg with m | wj
  · have wa:a5x TU.g.spec:=by simp[a5x,TU.spec,ubL]
    obtain⟨g1,g2,g3,g4⟩ := wO oT wa wb (eqn1 m)
    obtain⟨w1,w2,w3,w4⟩ := wO oT K wc (eqn2 m)
    obtain⟨j1,j2,j3,j4⟩ := wO oT J wd (eqn3 m)
    have j:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,l,o,s,yJ,t,0,U] (bHU useJLogZ bBU):=
      wy fun hu=>aks (by have:=(D hu m).1 hL;simp[lA,kY];omega)
    by_cases S:U<=H
    · have:=g1 S;have:=w1 S;have:=j1 S
      apply ww h B t0 _ _ h0
      exact aaz (wx ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ j) f
    · by_cases V:U<=2*H
      · obtain⟨l2,x2,y2⟩ := g2 oT V
        have⟨_,_,wy2⟩ := w2 oT V
        have⟨_,_,jy2⟩ := j2 oT V
        apply ww h B t1 _ _ h1
        exact aaz (wx ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
          wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ j) f
      · by_cases W:U<=3*H
        · obtain⟨l3,x3,y3⟩ := g3 oT W
          have⟨_,_,wy3⟩ := w3 oT W
          have⟨_,_,jy3⟩ := j3 oT W
          apply ww h B t2 _ _ h2
          exact aaz (wx ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
            wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ j) f
        · obtain⟨l4,x4,y4⟩ := g4 oT
          have⟨_,_,wy4⟩ := w4 oT
          have⟨_,_,jy4⟩ := j4 oT
          have I:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,l,o,s,yJ,t,0,U] (bHU useJLogZ eOJ):=
            wy fun hu=>aks (by have:=(D hu m).2 l4;simp[eOJ,lA,kY];omega)
          apply ww h B t3 _ _ h3
          exact aaz (wx (wx ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
            aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
            wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ j) I) f
  · have y:G≠H:=by omega
    have wi:=rest1 y;have wr:=rest2 y;have ws:=rest3 y
    have wl:=K.2.2.2;have wk:=J.2.2.2
    have wo:-3*H+3*U<=o:=by simp[TU.spec,ubL] at wi;nlinarith
    have wp:F.Tj*H+F.multi*U<=s:=by nlinarith
    have wq:sJ.Tj*H+sJ.multi*U<=yJ:=by nlinarith
    apply ww h B t4 _ _ h4
    exact aaz ⟨wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];linarith),
      wu (by simp[lA,kY];linarith),
      wu (by simp[lA,kY];linarith),trivial⟩ f
private lemma wJ{k r e w a H G c b v i p T u z L o A x yJ P C E:Int}{d:jA}
    {sW sJ:Spec}{useJLogZ usePsi3H useMt:Bool}{tm:List O9}
    (h:uba k r e w a H G c b v i p T u z L o)(wj:ubJ P H)(N:H∣4*(k-r+w))
    (l:High53 k r e w a H G b v i)(U:TU.g.main H (k-r+w) G L o A)
    (t:2*H<=G->sW.Tj*H<=x)(R:G=H->ase sW H (k-r+w) L o x)
    (s:2*H<=G->sJ.Tj*H<=yJ)(Q:G=H->ase sJ H (k-r+w) L o yJ)
    (K:useJLogZ=true->G=H->0<=L->2*H<=L)
    (wi:usePsi3H=true->G=H->4*(k-r+w)=3*H -> -3*H<=x)
    (F:dua
      (awW d true (aHk useMt) C E 0::aep (bHT useMt ++ bl3) (aWD P))
      (elT sW sJ useJLogZ usePsi3H useMt) tm=true):
    0<=d.MS k r e w a G c b v i (p+aHk useMt*max (T-2) 0) T u z L o A e+C*x+E*yJ:=by
  by_contra W
  rcases tm with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | ⟨t8,_ | ⟨t9,_ | ⟨wk,_ | ⟨wl,_ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩<;>
    simp only[elT,dua,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at F<;>try contradiction
  obtain⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,rR,lW⟩ := F
  set y:Int:=max (T-2) 0
  have I:0<=y:=le_max_right _ _
  have V:T-2<=y:=le_max_left _ _
  have O:azk [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,o,A,x,yJ,y,0,0]
      (awW d true (aHk useMt) C E 0):=by
    refine aks ?_
    simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add] at W
    simp only[awW,lA,kY, ↓reduceIte]
    linarith
  have hg:=l.hi;have ie:=l.src;have hw:=l.hw
  have wr:=l.eq;have ws:=l.w2;have wt:=l.w5
  obtain⟨lm,la,lb⟩ := h.amH l
  have D:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,o,A,x,yJ,y,0,0] bl3:=by
    unfold bl3
    exact⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),trivial⟩
  have j:ama [1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,o,A,x,yJ,y,0,0]
      (awW d true (aHk useMt) C E 0::aep (bHT useMt ++ bl3) (aWD P)):=
    ⟨O,aaz (wx (wC (fun _=>V)) D) (wz h wj)⟩
  have hH:=h.q.hH
  obtain⟨Tj,hb2,hb3,one,se⟩ := U
  have f:bhR k r e w a H G c b v i p T u z L o A x yJ y 0 0 (if useMt then ar6.mainMt else ar6.main):=
    ⟨by omega,I,le_rfl,(fun _=>rfl),(fun _=>N),(by cases useMt<;>simp[aEY]),
     (fun _=>hg),(by cases useMt<;>simp[bG9]),(by cases useMt<;>simp[bsJ]),
     (fun _=>l),(by cases useMt<;>simp[b1R]),(by cases useMt<;>simp[b1S])⟩
  rcases h.bucket hg with n | ⟨wg,wq⟩ | ⟨wh,wo⟩ | ⟨wn,wp⟩
  · obtain⟨w0,w1,w2,w3,w4,w5,w6,w7⟩ := wS hH (R n)
    obtain⟨j0,j1,j2,j3,j4,j5,j6,j7⟩ := wS hH (Q n)
    rcases one n with ⟨J,B,S,c4⟩ | ⟨J,B,S⟩ | ⟨J,B,S⟩ | ⟨J,B⟩ | ⟨J,B,S,c4⟩ | ⟨J,B,S⟩ | ⟨J,B,S,_⟩ | ⟨J,B⟩
    · have:=w0 oT;have:=j0 oT
      have m:=wy (b:=useJLogZ) (r:=bBU) (env:=[1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,o,A,x,yJ,y,0,0])
        (fun M=>aks (by have:=K M n B;simp[lA,kY];omega))
      apply ww h f t0 _ _ h0
      exact aaz (wx ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ m) j
    · have:=w1 oT;have:=j1 oT
      apply ww h f t1 _ _ h1
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),
        aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ j
    · have:=w2 oT;have:=j2 oT
      have m:=wy (b:=useJLogZ) (r:=bBU) (env:=[1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,o,A,x,yJ,y,0,0])
        (fun M=>aks (by have:=K M n B;simp[lA,kY];omega))
      apply ww h f t2 _ _ h2
      exact aaz (wx ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),
        aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ m) j
    · have:=w3 oT;have:=j3 oT
      have wa:=wy (b:=usePsi3H) (r:=adt 20 (-3)) (env:=[1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,o,A,x,yJ,y,0,0])
        (fun M=>aks (by have:=wi M n oT;simp[lA,kY];omega))
      apply ww h f t3 _ _ h3
      exact aaz (wx ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ wa) j
    · have:=w4 oT;have:=j4 oT
      have m:=wy (b:=useJLogZ) (r:=bBU) (env:=[1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,o,A,x,yJ,y,0,0])
        (fun M=>aks (by have:=K M n B;simp[lA,kY];omega))
      apply ww h f t4 _ _ h4
      exact aaz (wx ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ m) j
    · have:=w5 oT;have:=j5 oT
      apply ww h f t5 _ _ h5
      exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),
        aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ j
    · obtain⟨wy6,skW⟩ := w6 oT
      obtain⟨jy6,skJ⟩ := j6 oT
      have wb:(sW.skip || sJ.skip)=false:=by rw[skW,skJ];rfl
      rw[if_neg (by rw[wb];decide)] at h6
      have m:=wy (b:=useJLogZ) (r:=bBU) (env:=[1,k,r,e,w,a,a-a % 2,H,G,c,b,v,i,p,T,u,z,L,o,A,x,yJ,y,0,0])
        (fun M=>aks (by have:=K M n B;simp[lA,kY];omega))
      apply ww h f t6 _ _ h6
      exact aaz (wx ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
        wu (by simp[lA,kY];omega),
        aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
        wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ m) j
    · have:=w7 J;have:=j7 J
      rcases se n J with ⟨e7,y7⟩ | wm
      · apply ww h f t7 _ _ h7
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
          aks (by simp[lA,kY] at *;linarith),
          wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ j
      · apply ww h f t8 _ _ h8
        exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
          wu (by simp[lA,kY];omega),
          aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
          wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ j
  · have hy:=Tj oT;have wd:=t oT;have wc:=s oT
    have we:bhR k r e w a H G c b v i p T u z L o A x yJ y 0 0 (if useMt then ar6.main2HMt else ar6.main2H):=
      ⟨by omega,I,le_rfl,(fun _=>rfl),(fun _=>N),(by cases useMt<;>simp[aEY]),
       (fun _=>hg),(by cases useMt<;>simp[bG9]),(by cases useMt<;>simp[bsJ]),
       (fun _=>l),(fun _=>hb2 wg),(by cases useMt<;>simp[b1S])⟩
    apply ww h we t9 _ _ h9
    exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
      wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ j
  · have hy:=Tj oT;have wd:=t oT;have wc:=s oT
    have wf:bhR k r e w a H G c b v i p T u z L o A x yJ y 0 0 (if useMt then ar6.main3HMt else ar6.main3H):=
      ⟨by omega,I,le_rfl,(fun _=>rfl),(fun _=>N),(by cases useMt<;>simp[aEY]),
       (fun _=>hg),(by cases useMt<;>simp[bG9]),(by cases useMt<;>simp[bsJ]),
       (fun _=>l),(by cases useMt<;>simp[b1R]),(fun _=>hb3 wh)⟩
    apply ww h wf wk _ _ rR
    exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      wu (by simp[lA,kY];omega),
      aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
      wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ j
  · have hy:=Tj oT;have wd:=t oT;have wc:=s oT
    apply ww h f wl _ _ lW
    exact aaz ⟨wu (by simp[lA,kY];omega),wu (by simp[lA,kY];omega),
      aks (by simp[lA,kY,TU.spec,ubL] at *;omega),
      wu (by simp[lA,kY];linarith),wu (by simp[lA,kY];linarith),trivial⟩ j
lemma idG(sel:Gj.KO)(P:Int)(d:jA)(C:Int)
    (tz tf tn tm:List O9)
    (l:bNW (ubq sel) ujE false false false false false P d C 0 tz tf tn tm=true):
    aeg sel P d C:=by
  unfold bNW at l
  simp only[Bool.and_eq_true] at l
  have B:a5x (ubq sel):=by cases sel<;>simp[a5x,ubq,a5I,bh7,a80]
  have A:a5x ujE:=by simp[a5x,ujE]
  refine⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L t K N h g n hz f m
    have I:jZ.jY.Zero ujE H (k-r+w) z L t 0:=by
      rcases m with ⟨a,b,c,_⟩|⟨a,b,c,d,_⟩|⟨a,_⟩|⟨a,d,_⟩|⟨a,_⟩|⟨a,c,_⟩|⟨a,d,_⟩|⟨a,_⟩
      ·exact .inl ⟨a,b,c,le_rfl⟩
      ·exact .inr (.inl ⟨a,b,c,d,by simp[ujE]⟩)
      ·exact .inr (.inr (.inl ⟨a,by simp[ujE]⟩))
      ·exact .inr (.inr (.inr (.inl ⟨a,d,by simp[ujE]⟩)))
      ·exact .inr (.inr (.inr (.inr (.inl ⟨a,by simp[ujE]⟩))))
      ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,c,by simp[ujE]⟩)))))
      ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,d,by simp[ujE]⟩))))))
      ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a,by simp[ujE]⟩))))))
    have j:=wL (useHz:=false) (useD:=false) (usePsi:=false) (useMt:=false)
      h g n hz f m I (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h) l.1.1.1
    simpa [aHk] using j
  · intro k r e w a H G c b v i p T u z L t K N h g n y J F R U f m
    have j:=wN (useMt:=false) (sJ:=ujE) (yJ:=0)
      h g n y J F R U f m (by simp[ujE]) l.1.1.2
    simpa [aHk] using j
  · intro k r e w a H G c b v i p T u z L t K N h g y J S V W O Q f m
    have E:aqf ujE G H a r w i L t 0:=by
      obtain⟨M,nu,lmu,xmu,nuq,_,eqn⟩ := f
      refine⟨M,nu,lmu,xmu,nuq,fun _=>by simp[ujE],fun o=> ?_⟩
      rcases eqn o with ⟨a,_⟩|⟨a,b,c,_⟩|⟨a,b,c,_⟩|⟨a,b,_⟩
      ·exact .inl ⟨a,by simp[ujE]⟩
      ·exact .inr (.inl ⟨a,b,c,by simp[ujE]⟩)
      ·exact .inr (.inr (.inl ⟨a,b,c,by simp[ujE]⟩))
      ·exact .inr (.inr (.inr ⟨a,b,by simp[ujE]⟩))
    have j:=wK (useJLogZ:=false) (useMt:=false) B A
      h g y J S V W O Q f m E (fun h=>by cases h) l.1.2
    simpa [aHk] using j
  · intro k r e w a H G c b v i p T u z L t K N h g n x f s q _
    have D:G=H->ase ujE H (k-r+w) L t 0:=fun o=>by
      rcases f.2.2.2.1 o with ⟨a,b,c,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,_⟩|⟨a,b,c,_⟩|⟨a,b,_⟩|⟨a,b,_,_⟩|⟨a,_⟩
      ·exact .inl ⟨a,b,c,by simp[ujE]⟩
      ·exact .inr (.inl ⟨a,b,by simp[ujE]⟩)
      ·exact .inr (.inr (.inl ⟨a,b,by simp[ujE]⟩))
      ·exact .inr (.inr (.inr (.inl ⟨a,by simp[ujE]⟩)))
      ·exact .inr (.inr (.inr (.inr (.inl ⟨a,b,c,by simp[ujE]⟩))))
      ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,by simp[ujE]⟩)))))
      ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,by simp[ujE],rfl⟩))))))
      ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a,by simp[ujE]⟩))))))
    have j:=wJ (useJLogZ:=false) (usePsi3H:=false) (useMt:=false)
      h g n x f s q (fun _=>by simp[ujE]) D (fun h=>by cases h) (fun h=>by cases h) l.2
    simpa [aHk] using j
lemma ihS(mode:Gj.Branch)(sel:Gj.KO)(P:Int)(d:jA)(C E:Int)
    (tz tf tn tm:List O9)
    (l:bNW (ubq sel) (urn mode) true (cca mode) (ctJ sel) (cud mode) true P d C E tz tf tn tm=true):
    adp mode sel P d C E:=by
  unfold bNW at l
  simp only[Bool.and_eq_true] at l
  have R:a5x (ubq sel):=by cases sel<;>simp[a5x,ubq,a5I,bh7,a80]
  have Q:a5x (urn mode):=by cases mode<;>simp[a5x,urn,cg8,b4j,ujE]
  refine⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L U W F V h g n hz f x s I J A
    have j:=wL (useHz:=true) (useD:=cca mode) (usePsi:=ctJ sel) (useMt:=true)
      h g n hz f x s (fun _=>J)
      (fun o q y=>by cases mode<;>simp[cca] at o;exact(I rfl q).1 y)
      (fun o q y=>by cases mode<;>simp[cca] at o;exact(I rfl q).2 y)
      (fun o q y=>by cases sel<;>simp[ctJ] at o;exact A rfl q y)
      l.1.1.1
    simpa [aHk] using j
  · intro k r e w a H G c b v i p T u z L U W F V h g n O S hw hf hp f x s
    have j:=wN (useMt:=true) h g n O S hw hf hp f x s l.1.1.2
    simpa [aHk] using j
  · intro k r e w a H G c b v i p T u z L U W F V h g O S hk hs hv N hX f x s t
    have j:=wK (useJLogZ:=cud mode) (useMt:=true) R Q
      h g O S hk hs hv N hX f x s
      (fun o m=>by cases mode<;>simp[cud] at o;exact t rfl m)
      l.1.2
    simpa [aHk] using j
  · intro k r e w a H G c b v i p T u z L U W F V h g n K f D B jr jm t M
    have j:=wJ (useJLogZ:=cud mode) (usePsi3H:=true && ctJ sel && cca mode) (useMt:=true)
      h g n K f D B jr jm
      (fun o m N=>by cases mode<;>simp[cud] at o;exact(t rfl m).1 N)
      (fun o m y=>by cases sel<;>cases mode<;>simp[ctJ,cca] at o;exact M rfl rfl m y)
      l.2
    simpa [aHk] using j
lemma iIL(sel:Gj.KO)(P:Int)(d:jA)(C E:Int)
    (tz tf tn tm:List O9)
    (l:bNW (ubq sel) urj false false false false false P d C E tz tf tn tm=true):
    a4N sel P d C E:=by
  unfold bNW at l
  simp only[Bool.and_eq_true] at l
  have A:a5x (ubq sel):=by cases sel<;>simp[a5x,ubq,a5I,bh7,a80]
  have y:a5x urj:=by simp[a5x,urj]
  refine⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L D J K I h g m W f o n _
    have j:=wL (useHz:=false) (useD:=false) (usePsi:=false) (useMt:=false)
      h g m W f o n (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h) l.1.1.1
    simpa [aHk] using j
  · intro k r e w a H G c b v i p T u z L D J K I h g m x B V O R f o n
    have j:=wN (useMt:=false) h g m x B V O R f o n l.1.1.2
    simpa [aHk] using j
  · intro k r e w a H G c b v i p T u z L D J K I h g x B Q S U M N f o n _
    have j:=wK (useJLogZ:=false) (useMt:=false) A y
      h g x B Q S U M N f o n (fun h=>by cases h) l.1.2
    simpa [aHk] using j
  · intro k r e w a H G c b v i p T u z L D J K I h g m t f s q jr F _
    have j:=wJ (useJLogZ:=false) (usePsi3H:=false) (useMt:=false)
      h g m t f s q jr F (fun h=>by cases h) (fun h=>by cases h) l.2
    simpa [aHk] using j
lemma evC{P:Int}{d:jA}(e c b:O9)
  (a:cqW P d e c b=true):aeO P d:=
 icE P d e c b a
lemma rC{m:TU}{P:Int}{d:jA}(f b e c:List O9)
  (a:(m != .even) && cqY m P d 0 false f b e c=true):Rules53 m P d:=by
 simp only[Bool.and_eq_true,bne_iff_ne] at a
 exact iqo m P d f b e c a.1 a.2
lemma spC{m:TU}{P:Int}{d:jA}{b:Int}(g c f e:List O9)
  (a:(m != .even) && cqY m P d b true g c f e=true):adu m P d b:=by
 simp only[Bool.and_eq_true,bne_iff_ne] at a
 exact iiB m P d b g c f e a.1 a.2
lemma mC{sel:Gj.KO}{P:Int}{d:jA}{C:Int}(f b e c:List O9)
  (a:bNW (ubq sel) ujE false false false false false P d C 0 f b e c=true):aeg sel P d C:=
 idG sel P d C f b e c a
lemma jC{mode:Gj.Branch}{sel:Gj.KO}{P:Int}{d:jA}{C E:Int}(f b e c:List O9)
  (a:bNW (ubq sel) (urn mode) true (cca mode) (ctJ sel) (cud mode) true P d C E f b e c=true):adp mode sel P d C E:=
 ihS mode sel P d C E f b e c a
lemma aC{sel:Gj.KO}{P:Int}{d:jA}{C E:Int}(f b e c:List O9)
  (a:bNW (ubq sel) urj false false false false false P d C E f b e c=true):a4N sel P d C E:=
 iIL sel P d C E f b e c a
end MixJetAndUAos
end ProximityPrize.SubmissionBinaryLower.Fj
end ZCert76Sec
section ProofsUDBG
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
open ProximityPrize.SubmissionBinaryLower.Fj
open ProximityPrize.SubmissionBinaryLower.Fj.O9
set_option maxHeartbeats 16000000
namespace fLw
def z0:=P 0x1631471aa2059
def z1:=P 0x163a95210158e0cc28988103
def z2:=L 0x803600880810054071000801
def z3:=L 0x803600840810054061000801
def z4:=Q 0x2d4d502eb81c40e 0x58cc404010242477266c4c7d2a893884b
def z5:=P 0x1db99b131f4ac65448213888022a12ce
def z6:=Q 0x2d4d502eb81c40e 0x58cc404010242477266c597d2a893884b
def z7:=P 0x1db99b165f4ac65448213888022a12ce
def z8:=P 0x1633243c2838a40e31004619
end fLw
open fLw
lemma nXB:Rules53 .g 128 ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩:=
 rC [(P 0x4c4884b254ba062141605),z1,z1,(P 0x16329420e154e04c189680c2),(P 0x5baa54e784922c318414c18988103)] [(B2 44 0 (Q 0xae3e967b744404 0x2c652a73c45042987131eea00) (Q 0x4e6fa6b2e845404 0x58ca544004138b30e263de)),(Q 0x4e6fa6b2e845403 0x58aa50211c410130625bdd),(Q 0xae3e967b744403 0x2c55287384484098312dee202),(B2 44 0 (Q 0xae3e967b744405 0x2c752c74045841987135ef200) (B2 30 70 (Q 0x7c338e7f3845406 0x1d1989139f029740e20460042) (B4 0 (Q 0x400c62d2e81dc4 0x1652993a42082d4c68a0f8100268) (Q 0x4e6fa6b2e84540a 0x383322292cc7c8a6c42846) (Q 0x4e6fa6b2e845409 0x38331e28acb7c6a6842045) (Q 0x4e6fa6b2e845408 0x1c098d141653e253290441844)))),(Q 0xae3e967b744404 0x2c652a73d0188908130a263dd),(B3 3 0 (P 0x39e1001) (Q 0xae3e967b744406 0x2c852e7444604198b109efa0b) (Q 0xae3e967b744404 0x2c652a73c45040987131eea09)),(Q 0xae3e967b744403 0x2c55287384484198512dee208),(Q 0x8005f35489b5c0 0x1cd983129623db52622103846)] [(B2 45 0 (Q 0x70104988a0ed200 0x1639c340422c854c489cf894c85a) (P 0x1d3c07312272c77c2a65010802141685)),(B2 45 0 (Q 0x11f1f2a4720407 0xe1c4498cb25f229b11a4310005c) (P 0x1d5c0731a222c97c6a6d010802181707)),(B2 45 0 (P 0xc0731a282c97c8a6c4690c4001707) (P 0x1d5c0731a2822a100b35f1a9b2181707)),(Q 0x176c329405 0xe14c47c029165a994009a08505a),(B2 45 0 (P 0x58a2248460038330a253e052e1603) (P 0x2c53a280444e00985131efa972101603))] [z2,z3,(Q 0xd07728a3751006 0xea4c5888a690088929610967be2),(B2 30 57 (P 0x3a931628a9a4042008584359ef8c6) (B4 1 (Q 0x47f447055811408 0xb294e1d5408174a888598f14df2b80) (P 0xea4c68a4f8964a9b4049a8a00812161147) (B2 31 0 (P 0x30050ad) (B2 30 58 (P 0x1da99715df3aa041050c40111092b84c) (Q 0xc0084988991d609 0x1672a03b220030ccb8ae555f4a11))) (Q 0x1010802 0xc6cec08d0be818a78da))),(Q 0x47f447055811407 0x164a9b3aa8042e15010531a223e3),(B2 30 44 (P 0x98c7562929b404200860435a0f907) (B4 2 (Q 0x47f447055811409 0xb2d4e9d6408178a9085991151f3380) (B2 30 45 (B2 2 0 (P 0x6030c3b0814a108121e17c6) (Q 0x47f44705581140a 0x3016629e3ae8142f95310d3262abe7)) (Q 0xb0b722c1750409 0x1320eb454596a74400452a4f990726c)) (P 0x2651d88acb34a0be853e8153708421e120b) (P 0x3b05046d88420411d4))),(B4 2 (Q 0x13938df25819808 0xb28eaa0211d31e233807c6a7135845) (B2 33 0 (B5 0 (Q 0x13938df2581980a 0xb08eba04121326243807caa7936847) (Q 0x13938df2580cc0c 0x5887650314519c20665c4a7cea8137849) (Q 0x13938df2581980c 0xb10eca0618224a65c4a7cea8137849) (B2 30 43 z4 z5) (B2 30 43 z4 z5)) (Q 0x13938df2580cc0f 0x5827710494212b33a26bea5469c86884c)) (B2 30 42 (P 0x1d999512440213224b45f429f4dc120b) (P 0xec4ca892b34a13e853e8153708021e120b)) (Q 0x2711d1c613c2baa42 0x3ae810a088e5a034a64c487caa7936847)),(B4 2 (Q 0x13938df25819808 0xb28eaa0211d31e29b807c6a7135845) (B2 33 0 (B5 0 (Q 0x13938df2581980a 0xb08eba041213262ab807caa7936847) (Q 0x13938df2580cc0c 0x5887650314519c20665c577cea8137849) (Q 0x13938df2581980c 0xb10eca0618224a65c577cea8137849) (B2 30 43 z6 z7) (B2 30 43 z6 z7)) (Q 0x13938df2580cc0f 0x5827710494212b33a2d3ea5469c86884c)) (B2 30 42 (P 0x1d999515840213224b45f429f4dc120b) (P 0xec4ca8acb34a13e853e8153708021e120b)) (Q 0x2711d1c613c2baa42 0x3ae810a088e5a034a64c557caa7936847)),(Q 0x13938df25819804 0x1631d240022a61c4f7c0a6133842),(B3 4 0 (Q 0x47f447055811406 0xb214d1d440416ca788098b145f1244) (Q 0x47f447055811408 0xb294e1d6408174a888098f109f2246) (Q 0x13938df25819806 0x1641d440223262c517c4a6922040)),(B3 5 0 (Q 0x47f447055811405 0xb1d4c9d3404168a7080989141f0a43) (Q 0x801858f2b03dc1 0xb294e1d611c17663c422a2f9506a46) (Q 0x3460db411c44011626ae9edc0 0x14c9d3116169f0a012c531228243)),(Q 0xeeaf85588803 0x21964a973a29042c14c41130a273df)] (by decide+kernel)
lemma nXC:Rules53 .g 256 ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩:=
 rC [(Q 0x1f40348405 0x138b254b90a08331221206),(P 0x38563a95210158e0cc28988103),(Q 0x1f40348403 0xa158ea54e790808330a26204),(Q 0x1f40348402 0x9958ca50e710708130625a03),(Q 0x40f8df44e2521810091bab06f602 0x39e31843a9509530626204)] [(B2 44 0 (Q 0x207c6fa27844c04 0x2d252a108e7cc3898f75000ca) (Q 0x2743ff5be844c04 0x16929539e34445042987130af200)),(Q 0x2743ff5be844c03 0x168a9439c3404484098312caea02),(Q 0x207c6fa27844c03 0x2d1528738204c1896f71010c9),(B2 44 0 (Q 0xc00d35137aedc1 0x1d098713569bde52c80065857) (Q 0x5011214b80ba600 0x169a963a0818af85710330e268d2)),(Q 0xc00d35137aedc0 0x73e6144c5a4f754aa034c834444856),(B2 33 0 (Q 0x207c6fa27844c04 0xb014a9cf1a222820cc3898f7504a64) (B2 44 0 (Q 0x207c6fa27844c0c 0x2c153a75c24ccb8a8f95000d2) (B3 3 0 (P 0x3b0100a) (Q 0x2743ff5be844c0f 0x1622a03b43704a84199d108b4a03) (Q 0x2743ff5be844c0d 0x16129e3b036849840999154b3a01)))),(Q 0xc00535137aedc1 0x73a6144b5a2f714a0d011282131855),(Q 0xcba179e170c802 0xb41499cd0a8200644c1894f6d03a62)] [(B2 45 0 (Q 0x14111214b80ba600 0x74f01ae1404588454c489ca646a85a) (P 0x1d3c07312272e15328084010a1aa1685)),(B2 45 0 (P 0xeae0398d11171a9b2c8234862001ae1707) (P 0x1d5c0731a222e35368084010c1ae1707)),(B2 45 0 (P 0xeae0398d14171a9b2c8234862001ae1707) (P 0xeae0398d1411508059af8d4d90c1ae1707)),(B2 45 0 (P 0xb88ea2012c623085e0098b13d4d2691ac16c6) (B2 33 0 (P 0xeacc6888b00468e07cea6d0126a2181707) (B2 30 0 (P 0xdf100b095) (P 0xeecce898b05f5aa34149c84a914180190f)))),(B2 45 0 (P 0x16a1d140258044908c0130a252971a61603) (P 0x16a1d1402227004c2898f7d4b9081a61603))] [z2,z3,(Q 0x648998b5750806 0x2256629a3a810a62c447c4804a58cf),(B2 33 0 (Q 0x4852e02e9811406 0xb014d1d44043582d94f10731628be2) (B2 30 115 (P 0x1dc4145106f080226118b) (Q 0xc008498db57a60b 0xb05511db1a020031ccd8b2fa8aba13))),(Q 0x4852e02e9811407 0x171a9b3aa8046b85c2a020a63444),(B2 33 0 (B4 2 (Q 0x4852e02e9811409 0x584a74eba041b2178a9085991151f2b80) (B2 30 89 (P 0x18d1d74085046c88021c1785) (Q 0xcafdd266710409 0xb094e9d6408178428c02a53222a3e4)) (Q 0x7050945140b 0xb114f9d940c50448047995159f40d4) (Q 0x202c414 0x765031411b624181047)) (B2 30 89 (P 0x1dd4145106f880228118b) (P 0x1338ee45a582fad51a094e450c68880226130f))),(B2 33 0 (B4 2 (Q 0x1334f4c91819809 0x58475d018d911f32223be5700a7536046) (P 0x75a63c467c6b054e2024d65006c0902181148) (B2 30 85 (Q 0x1023abee67d5c3 0x3b48184031458a44265c4a7d2a8137849) (Q 0x22db56bf080cc0c 0x58a7650314212532e253e95409bc60049)) (B2 30 84 (P 0xc74ed2071b82014) (B2 0 213 (Q 0x807302100a 0x50c40a15222b10e3840) (Q 0x100c803163c5c9 0x58c7684984099912d038dd2aafa950a70)))) (B5 0 (P 0xe008) (B2 30 85 z8 (Q 0x22db56bf080cc13 0x7dcbbcf020d28e2666945154e9d860050)) (P 0x1629461c42602) z0 z0)),(B2 33 0 (B4 2 (Q 0x1334f4c91819809 0x58475d018d911f3222a3e5700a7536046) (P 0x75a63c537c6b054e2024d65006c0902181148) (B2 30 85 (Q 0x1023abee67d5c3 0x3b48184031458a44265c577d2a8137849) (Q 0x22db56bf080cc0c 0x58a7650314212532e2bbe95409bc60049)) (B2 30 84 (P 0xc74ed2071b82014) (B2 0 277 (Q 0x19133004 0x3b681ca18401143058aad3) (Q 0x100c803163c5c9 0x58c76849840999161038dd2aafa950a70)))) (B5 0 (P 0xe008) (B2 30 85 z8 (Q 0x22db56bf080cc13 0x7dcbbcf020d28e2666945e54e9d860050)) (P 0x1629461c42602) z0 z0)),(Q 0x1334f4c91819804 0xb54e92001a822a61c4f7c0a6133842),(B3 4 0 (Q 0x4852e02e9811406 0xb894d1d44043582d94f10131628a44) (Q 0x4852e02e9811408 0x5b2a70eb2041b0174a888098f109f2246) (B2 33 0 (Q 0x1334f4c9181cc07 0x5807550108d29635e634527c4a6d22841) (Q 0x1334f4c9180cc0e 0x582771049421293362cbe95449306f048))),(B3 5 0 (Q 0x4852e02e9811405 0x5aca64e9a021aa168a7080989141f0a43) (B2 33 0 (Q 0x80185a259aadc2 0x580a74eb88f0bd32221be41b254907247) (Q 0x1334f4c9180cc10 0x5827790614212d33e253eb54893870049)) (Q 0x351e0d939c84011c7f54d55c0 0xa64e988b0b5312283e140290c6a94d)),(Q 0x6e1cb73e720403 0x10cb254b9d140052069858985139efa41)] (by decide+kernel)
