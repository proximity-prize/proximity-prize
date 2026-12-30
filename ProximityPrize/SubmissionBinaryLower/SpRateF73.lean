import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsSpRateF73
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure Aub (m:ALz) (P:ℤ) (d:Ka) (u73:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  Ccs k r e w v i ->m.zero H (k-r+w) z L xT yT ->
  0<=d.X7 k r e w a 0 c b v i p T u z L xT yT 0
 X4:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0<=sp ->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  H<=G ->i+v<=e ->w<=r ->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  m.X4 H (k-r+w) G a k r w i xT yT ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e+u73*sp
 Wu:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0<=sp ->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->
  H<=G ->i+v<=e ->k=r-w ->3*w<=2*r+3*i-4*v ->(v=1 ->2<=r) ->0<=L -> -H<=xT ->
  BHH m.spec G H a r w i L xT yT ->0<=d.X7 k r e w a G c b v i p T u z L xT yT e+u73*sp
 main:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0<=sp ->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  B1H k r e w a H G b v i ->m.main H (k-r+w) G L xT yT ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e+u73*sp
end ProximityPrize.SubmissionBinaryLower.ube.MY
end ProofsSpRateF73
section ProofsScoreGUpper70
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem H9j {P:ℤ} (hp0:128<=P):vG .g P ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩:=by
 constructor
 .intro k r e w a H c b v i p T u z L xT yT h OA hb0 hz cost
  have AVb:128<=H:=by unfold ubJ at OA;split at OA<;>omega
  obtain ⟨⟨m,W,um,I,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,C,D,j,F,J,s,S,_,_,_,N,Q,_,_,l,_,_,_,_,_⟩:=h.udq
  simp only[Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have Lo:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change CRY _ _ _ _ _ at cost
  rcases cost with ⟨A,B,x,K⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  .rcases h.ucJ with ⟨R,E⟩|⟨R,E⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,l,F,S,D,m,ezr,A,B,K,R]
   .obtain d|d:=Aab k (-1)
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,l,S,D,Q,m,I,A,B,K,d]
    .rcases h.A8P with V|⟨V,n,A0,B0,C0,o⟩
     .obtain f|f:=Aab e 0
      .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,s,l,F,D,Q,I,A,B,K,d,V,f]
      .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,F,D,Q,m,I,ez,erz,A,B,K,f]
     .obtain ⟨ve,vr,vw,_⟩:=hz.hv V
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,s,F,D,Q,A,B,K,E,V,n,o,ve,vr]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,j,J,N,l,F,D,W,I,AVb,erz,hz.hw,A,B]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,j,J,N,F,D,W,I,AVb,ez,ezr,hz.hw,A,B]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,j,J,N,F,D,W,I,AVb,ez,ezr,hz.hw,A,B]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,j,J,N,F,S,D,W,I,AVb,ez,kwz,A,B]
 .intro k r e w a H G c b v i p T u z L xT yT h OA hb0 hg ie hw hf hp cost
  have AVb:128<=H:=by unfold ubJ at OA;split at OA<;>omega
  obtain ⟨⟨re,F,um,I,x,av,uk,ur,ue,yn,ya,ay,U,rb⟩,W,J,K,O,Q,C0,N,D,_,_,E,_,B0,_,_,_,S,_,_,E0⟩:=h.udq
  simp only[Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have Lo:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.AOM hg hw hf
  obtain ⟨cost,ABc⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,d⟩|⟨A,B,d⟩|⟨A,B⟩
  .rcases hf with C|C
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,D,E,E0,O,N,J,F,I,x,AVb,hg,B,C]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,D,Q,E,S,O,N,J,F,I,AVb,hg,A,B,C]
  .rcases hf with C|C
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,D,Q,E,O,N,J,F,I,AVb,hg,A,B,C]
   .rcases h.EMp hg ABc A with A0|A0
    .obtain f|f:=ubV Lo (by decide) 85
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[D,Q,E,S,B0,N,AVb,hg,A,C,f]
     .obtain j|j:=h.EIq 8
      .rcases h.bucket hg with R|⟨R,V⟩|⟨R,V⟩|⟨R,V⟩
       .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,Q,E,O,N,J,F,I,ie,A,B,f,j,R]
       .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,AVb,A,B,C,R,V]
       .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,AVb,A,B,C,R,V]
       .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,AVb,A,B,C,R,V]
      .obtain R|R:=ubV Lo (by decide) 96
       .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[D,Q,E,S,B0,N,hg,A,C,j,R]
       .obtain l|l:=h.EIq 9
        .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,U,A,B,C,R,l]
        .obtain m|m:=ubV Lo (by decide) 107
         .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[D,Q,E,S,B0,N,hg,A,C,l,m]
         .obtain n|n:=h.EIq 10
          .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,U,A,B,C,m,n]
          .obtain o|o:=Aab k 78
           .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,D,Q,E,S,N,J,F,I,hg,A,B,C,n,o]
           .obtain s|s:=h.EIq 11
            .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,E,O,N,J,F,I,av,U,hg,A,B,C,o,s]
            .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,D,Q,E,S,O,N,J,F,I,hg,A,B,C,s]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,U,AVb,A,B,C,A0]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,E,O,J,F,I,U,AVb,ef,gr,her,hw,A,d]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,C0,O,J,F,I,x,U,AVb,gr,her,hw,A,d]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,C0,O,J,F,I,x,U,AVb,gr,her,hw,A,B]
 .intro k r e w a H G c b v i p T u z L xT yT h OA hg ie hk hs hv hL hX cost
  have AVb:128<=H:=by unfold ubJ at OA;split at OA<;>omega
  obtain ⟨⟨f,E,um,F,uv,av,n,ur,ue,yn,ya,ay,j,rb⟩,J,C,_,D,O,_,I,K,_,_,Q,B0,_,_,m,_,d,_,_,_⟩:=h.udq
  simp only[Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=m;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,ADd,eqn⟩:=cost
  obtain N|N:=h.step hg
  .specialize eqn N
   simp only[ALz.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,R⟩|⟨B,R,S,U⟩|⟨B,R,S,U⟩|⟨B,R,S⟩
   .rcases nu with A|A
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,d,D,I,C,E,F,AVb,hg,ie,hk,lmu,B,R,A]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,Q,D,I,C,E,F,AVb,hg,hk,lmu,B,R,A]
   .rcases nu with A|A
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,Q,d,D,I,C,E,F,AVb,hg,hk,B,R,U,A]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,Q,D,I,C,E,F,AVb,hg,hk,B,R,U,A]
   .rcases nu with A|A
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,Q,d,D,I,C,E,F,AVb,hg,hk,lmu,B,U,A]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,Q,D,I,C,E,F,AVb,hg,hk,lmu,B,U,A]
   .obtain A|A:=Aab w 1
    .rcases h.A8P with V|⟨V,o,s,x,A0,l⟩
     .obtain W|W:=Aab e 0
      .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,m,D,C,E,F,n,AVb,ie,hs,N,B,S,V,W]
      .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,D,I,C,f,E,F,AVb,hk,N,B,S,A,V,W]
     .have vr:=hv V
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,Q,D,I,C,B0,AVb,hs,N,B,S,V,l,vr]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,Q,D,I,C,E,F,AVb,hk,N,B,S,A]
  .have y:=ADd (by omega)
   simp only[ALz.spec,ubL,ubM] at y
   rcases nu with A|A
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,O,Q,d,D,I,C,E,F,j,AVb,hk,hL,lmu,N,y,A]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,O,Q,D,I,C,f,E,F,j,AVb,hk,lmu,N,y,A]
 .intro k r e w a H G c b v i p T u z L xT yT h OA hb0 high cost
  have AVb:128<=H:=by unfold ubJ at OA;split at OA<;>omega
  obtain ⟨⟨re,O,um,E,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,d,D,K,I,F,_,U,N,_,J0,C,j,E0,_,_,_,l,_,_,_⟩:=h.udq
  simp only[Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have Lo:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.AY9 high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have DIe:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have A5C:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have Q4:4∣k+a+2*e:=by omega
  have Q3:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨ADd,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,S⟩|⟨A,S⟩|⟨A,S⟩
  .specialize one A
   simp only[Main,ALz.spec,ubL,ubM] at one
   rcases one with ⟨J,Q,V,C0⟩|⟨J,Q,V⟩|⟨J,Q,V⟩|⟨J,Q⟩|⟨J,Q,V,C0⟩|⟨J,Q,V⟩|⟨J,Q,V,_⟩|⟨J,Q⟩
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[F,C,l,E0,U,AVb,hg,hw,high.eq,J]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[F,C,l,E0,U,AVb,hg,hw,high.eq,J]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,F,C,U,D,O,E,AVb,hg,ie,la,hw,high.eq,J,Q,V]
   .obtain B|B:=ubV Q3 (by decide) (-44)
    .obtain R|R:=h.EIq 8
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,F,C,I,U,D,O,E,ie,high.eq,A,J,Q,B,R]
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,N,F,C,I,U,D,O,E,hg,la,high.eq,J,Q,R]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,N,F,C,I,D,O,E,AVb,hg,la,high.eq,J,Q,B]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,N,F,C,I,U,D,O,E,AVb,hg,la,high.eq,J,Q,C0]
   .obtain B|B:=ubV hrp (by decide) (-20)
    .obtain R|R:=h.EIq 8
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,N,F,C,D,O,E,yn,ya,la,high.eq,A,J,V,B,R]
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,N,F,C,I,U,D,O,E,hg,la,high.eq,J,V,R]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,F,C,I,U,D,O,E,AVb,hg,ie,J,V,B]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,N,F,C,I,D,O,E,AVb,lm,high.eq,high.w2,A,J,Q,V]
   .rcases se A J with ⟨eq7,y7⟩|ge8
    .try simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,N,F,C,I,D,O,E,AVb,lm,high.eq,high.w2,A,J,y7]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,N,F,C,I,D,O,E,AVb,lm,high.eq,high.w2,A,Q,ge8]
  .have y:=ADd (by omega)
   simp only[ALz.spec,ubL,ubM] at y
   rcases hb2 A with B|⟨B,m⟩|B
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,F,C,I,U,D,O,E,AVb,la,high.eq,A,S,y,B]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,F,C,I,U,D,O,E,AVb,la,high.eq,A,S,y,B,m]
   .rcases h.ubv high with ⟨R,W⟩|⟨R,W,f,n⟩|⟨R,W,f,n⟩|⟨R,W,f,n,D0⟩|⟨R,W,f,n,D0⟩
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,F,C,I,D,av,AVb,lm,high.eq,high.w2,A,S,y,B,R]
    .obtain o|o:=ubV Q4 (by decide) 45
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J0,l,AVb,high.eq,A,B,W,o]
     .obtain s|s:=h.EIq 8
      .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,C,I,D,j,E,high.eq,high.w2,A,S,y,B,f,o,s]
      .obtain x|x:=ubV hrp (by decide) (-49)
       .obtain A0|A0:=h.EIq 9
        .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,F,C,l,lm,A,x,A0]
        .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,C,l,I,D,j,E,high.eq,high.w2,A,S,y,B,W,A0]
       .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,I,D,j,E,ie,high.eq,high.w2,A,S,y,B,W,f,s,x]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,C,I,D,j,E,AVb,lm,high.eq,high.w2,A,S,y,B,W]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,F,C,I,D,j,E,AVb,ie,lm,high.eq,A,S,y,B,W]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,F,C,I,D,j,E,AVb,ie,lm,high.eq,A,S,y,B,W]
  .have y:=ADd (by omega)
   simp only[ALz.spec,ubL,ubM] at y
   rcases hb3 A with B|⟨B,m,I0⟩|B
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,F,C,I,U,D,O,E,cm,AVb,la,high.eq,A,y,B]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,F,C,I,U,D,O,E,cm,AVb,la,high.eq,A,y,B,m]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,F,C,I,D,O,E,cm,AVb,lm,high.eq,high.w2,A,y,B]
  .have y:=ADd (by omega)
   simp only[ALz.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,F,C,I,D,O,E,AVb,lm,la,high.eq,high.w2,A,S,y]
theorem JiT {P:ℤ} (hp0:128<=P):vG .g P ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩:=by
 constructor
 .intro k r e w a H c b v i p T u z L xT yT h OA hb0 hz cost
  have AVb:128<=H:=by unfold ubJ at OA;split at OA<;>omega
  obtain ⟨⟨V,C,W,D,d,f,j,l,m,n,o,s,x,rb⟩,E,F,K,I,R,J,S,_,_,N,_,_,_,_,U,_,_,_,_,_⟩:=h.udq
  simp only[Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have Lo:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change CRY _ _ _ _ _ at cost
  rcases cost with ⟨A,B,Q,O⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,J,R,I,F,C,D,ezr,erz,kz,A,B,O]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,N,J,U,I,F,C,D,AVb,ezr,erz,A,B]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,N,J,I,F,C,D,AVb,ezr,erz,hz.hw,A,B]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,N,J,I,F,C,D,AVb,ezr,erz,hz.hw,A,B]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,J,I,S,F,C,D,AVb,ez,kz,kwz,A,B]
 .intro k r e w a H G c b v i p T u z L xT yT h OA hb0 hg ie hw hf hp cost
  have AVb:128<=H:=by unfold ubJ at OA;split at OA<;>omega
  obtain ⟨⟨f,D,j,E,N,U,l,m,n,o,s,x,R,rb⟩,S,F,K,I,_,J,Q,_,_,W,_,_,_,_,_,_,_,_,_,d⟩:=h.udq
  simp only[Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have Lo:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.AOM hg hw hf
  obtain ⟨cost,ABc⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩
  .rcases hf with A|A
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,K,J,d,I,Q,F,D,E,N,AVb,hg,ie,C,A]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,K,W,J,I,Q,F,D,E,U,AVb,hg,ie,B,C,A]
  .rcases hf with A|A
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,K,J,I,Q,F,D,E,N,AVb,hg,ie,B,C,A]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,K,W,J,I,Q,F,D,E,U,AVb,hg,ie,B,C,A]
  .rcases id hp with A|⟨A,V⟩|A
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[AVb,B,A]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,I,Q,F,D,E,N,R,AVb,ie,gr,her,B,O,V]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,J,I,F,D,E,N,R,AVb,ie,gr,her,hw,O,A]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,J,I,F,D,E,N,R,AVb,ie,gr,her,hw,B,O]
  .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,J,I,F,D,E,N,R,AVb,ie,gr,her,hw,B,C]
 .intro k r e w a H G c b v i p T u z L xT yT h OA hg ie hk hs hv hL hX cost
  have AVb:128<=H:=by unfold ubJ at OA;split at OA<;>omega
  obtain ⟨⟨j,C,l,D,R,S,m,n,o,s,x,ay,W,rb⟩,N,E,_,F,_,I,J,_,_,V,_,_,_,_,d,_,f,_,_,_⟩:=h.udq
  simp only[Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=d;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,ADd,eqn⟩:=cost
  obtain O|O:=h.step hg
  .specialize eqn O
   simp only[ALz.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,K⟩|⟨B,K,U,Q⟩|⟨B,K,U,Q⟩|⟨B,K,U⟩
   .rcases nu with A|A
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,V,I,F,J,E,C,D,S,AVb,hg,ie,hs,hL,B,K,A]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,F,J,E,C,D,R,AVb,hg,ie,hk,hL,B,K,A]
   .rcases nu with A|A
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,V,I,F,J,E,C,D,S,AVb,hg,ie,hs,B,K,Q,A]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,F,J,E,C,D,R,AVb,hg,ie,hk,B,K,Q,A]
   .rcases nu with A|A
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,V,I,F,J,E,C,D,S,AVb,hg,ie,hs,lmu,B,Q,A]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,F,J,E,C,D,R,AVb,hg,ie,hk,lmu,B,Q,A]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,V,I,d,F,J,E,C,D,AVb,hs,rv,O,B,U]
  .have y:=ADd (by omega)
   simp only[ALz.spec,ubL,ubM] at y
   rcases nu with A|A
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,f,F,J,E,C,D,S,W,AVb,ie,hs,hL,lmu,O,y,A]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,F,J,E,C,D,R,W,AVb,ie,hs,rv,lmu,O,y,A]
 .intro k r e w a H G c b v i p T u z L xT yT h OA hb0 high cost
  have AVb:128<=H:=by unfold ubJ at OA;split at OA<;>omega
  obtain ⟨⟨re,U,um,J,uv,j,uk,ur,ue,yn,ya,ay,cm,rb⟩,O,E,R,F,F0,C,V,G0,_,f,H0,W,I0,_,_,_,C0,_,_,_⟩:=h.udq
  simp only[Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have Lo:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.AY9 high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have DIe:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have A5C:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have Q4:4∣k+a+2*e:=by omega
  have Q3:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨ADd,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,l⟩|⟨A,l⟩|⟨A,l⟩
  .specialize one A
   simp only[Main,ALz.spec,ubL,ubM] at one
   rcases one with ⟨B,N,S,E0⟩|⟨B,N,S⟩|⟨B,N,S⟩|⟨B,N⟩|⟨B,N,S,E0⟩|⟨B,N,S⟩|⟨B,N,S,_⟩|⟨B,N⟩
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[F0,H0,C0,I0,V,AVb,hg,hw,high.eq,B]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[F0,H0,C0,I0,V,AVb,hg,hw,high.eq,B]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,F0,V,E,U,J,j,AVb,hg,ie,la,hw,high.eq,B,N,S]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,f,C,F,V,E,U,J,j,AVb,hg,ie,high.eq,B,N]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,f,C,F,V,E,U,J,j,AVb,hg,ie,high.eq,B,N,E0]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,f,C,F,V,E,U,J,j,AVb,hg,ie,high.eq,B,S]
   .rcases h.ubv high with ⟨D,I⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m,B0⟩|⟨D,I,Q,m,B0⟩
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,C,F,E,uv,AVb,ie,lm,high.eq,high.w2,high.w5,A,B,N,S,D]
    .rcases h.A8P with K|⟨K,d,o,s,x,n⟩
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,f,C,F,E,W,J,AVb,high.eq,high.w2,A,B,N,S,I,K]
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,C,F,E,W,AVb,ie,high.eq,high.w2,A,B,N,S,K,d,n]
    .rcases h.A8P with K|⟨K,d,o,s,x,n⟩
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,C,C0,F,E,W,J,AVb,lm,high.eq,A,B,N,S,I,K]
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[G0,C,high.w2,Q,K,d]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,C,F,E,W,J,AVb,ie,lm,high.eq,A,B,N,S,I,Q]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,C,F,E,W,J,AVb,ie,lm,high.eq,A,B,N,S,I,Q]
   .rcases se A B with ⟨eq7,y7⟩|ge8
    .try simp only at y7
     rcases h.ubv high with ⟨D,I⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m,B0⟩|⟨D,I,Q,m,B0⟩
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,C,F,E,uv,AVb,ie,lm,high.eq,high.w2,high.w5,A,B,y7,D]
     .rcases h.A8P with K|⟨K,d,o,s,x,n⟩
      .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,f,C,F,E,W,J,AVb,high.eq,high.w2,A,B,y7,I,K]
      .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,C,F,E,W,AVb,ie,high.eq,high.w2,A,B,y7,K,d,n]
     .rcases h.A8P with K|⟨K,d,o,s,x,n⟩
      .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,C,C0,F,E,W,J,AVb,lm,high.eq,A,B,y7,I,K]
      .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[G0,C,high.w2,Q,K,d]
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,C,F,E,W,J,AVb,ie,lm,high.eq,A,B,y7,I,Q]
     .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,C,F,E,W,J,AVb,ie,lm,high.eq,A,B,y7,I,Q]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,C,F,E,U,J,uv,AVb,ie,high.w2,high.w5,A,N,ge8]
  .have y:=ADd (by omega)
   simp only[ALz.spec,ubL,ubM] at y
   rcases hb2 A with D|⟨D,I⟩|D
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,f,C,F,V,E,U,J,j,AVb,ie,high.eq,A,l,y,D]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[f,C,F,V,E,U,J,j,AVb,ie,high.eq,A,l,y,D,I]
   .rcases h.A8P with K|⟨K,d,o,s,x,n⟩
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,f,C,F,E,U,J,AVb,lm,high.eq,high.w2,A,l,y,D,K]
    .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,C,F,E,W,AVb,ie,high.eq,high.w2,A,l,y,D,K,d,n]
  .have y:=ADd (by omega)
   simp only[ALz.spec,ubL,ubM] at y
   rcases hb3 A with D|⟨D,I,Q⟩|D
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,f,C,F,V,E,U,J,j,cm,AVb,ie,high.eq,A,y,D]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,F,V,E,U,J,j,cm,AVb,ie,lm,high.w2,A,y,D,I]
   .linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,C,F,E,U,J,uv,cm,AVb,ie,high.w2,high.w5,A,y,D]
  .have y:=ADd (by omega)
   simp only[ALz.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,f,C,F,V,E,U,J,j,AVb,ie,high.eq,high.w2,A,l,y]
end ProximityPrize.SubmissionBinaryLower.ube.MY
end ProofsScoreGUpper70
section ZCert76Sec
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ZCert76
open ProximityPrize.SubmissionBinaryLower.ube.MY
section Core
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
def SH:Nat:=80
def B80:Nat:=Nat.shiftLeft 1 SH
def M80:Nat:=Nat.sub B80 1
structure AAK where
  p:Nat
  n:Nat
  r:Nat
inductive ALE (B:Int):(Nat ->Int) ->Int ->Nat ->Prop where
  | done {m:Nat}:ALE B (fun _=>0) 0 m
  | step {f:Nat ->Int} {v:Int} {m:Nat} (c:Int):
      ALE B f v m -> |c| <=(m:Int) ->
      ALE B (fun j=>match j with | 0=>c | j+1=>f j) (c+B*v) m
theorem ALE.weaken {B:Int} {f:Nat ->Int} {v:Int} {m₁ m₂:Nat}
    (hf:ALE B f v m₁) (hle:m₁<=m₂):ALE B f v m₂:=by
  induction hf with
  | done=>exact .done
  | step c _ hc ih=>exact .step c (ih hle) (le_trans hc (Int.ofNat_le.mpr hle))
theorem ALE.add {B:Int} {f₁ f₂:Nat ->Int} {Bk9 BeN:Int} {m₁ m₂:Nat}
    (ACX:ALE B f₁ Bk9 m₁) (AM1:ALE B f₂ BeN m₂):
    ALE B (fun j=>f₁ j+f₂ j) (Bk9+BeN) (m₁+m₂):=by
  induction ACX generalizing f₂ BeN m₂ with
  | done=>
    simpa [zero_add] using AM1.weaken (Nat.le_add_left _ _)
  | @step f₁' v₁' Et9 c₁ hf₁ hc₁ ih=>
    cases AM1 with
    | done=>
      have h':=ALE.step c₁ hf₁ hc₁
      simpa [add_zero] using h'.weaken (Nat.le_add_right _ _)
    | @step f₂' v₂' m₂' c₂ hf₂ hc₂=>
      have Lx:(fun j=>(match j with | 0=>c₁ | j+1=>f₁' j)+
          (match j with | 0=>c₂ | j+1=>f₂' j))=
          (fun j=>match j with | 0=>c₁+c₂ | j+1=>f₁' j+f₂' j):=by
        funext j;cases j<;>rfl
      rw [Lx]
      have AeF:(c₁+B*v₁')+(c₂+B*v₂')=(c₁+c₂)+B*(v₁'+v₂'):=by ring
      rw [AeF]
      refine .step (c₁+c₂) (ih hf₂) ?_
      calc |c₁+c₂| <= |c₁| + |c₂| :=abs_add_le c₁ c₂
        _<=(Et9:Int)+(m₂:Int):=add_le_add hc₁ hc₂
        _=((Et9+m₂:Nat):Int):=by push_cast;rfl
theorem ALE.scale {B:Int} {f:Nat ->Int} {v:Int} {m:Nat} (k:Nat)
    (hf:ALE B f v m):ALE B (fun j=>(k:Int)*f j) ((k:Int)*v) (k*m):=by
  induction hf with
  | done=>
    have h0:(fun _:Nat=>(k:Int)*(0:Int))=fun _=>0:=by funext _;simp
    rw [h0,mul_zero];exact .done
  | @step f' v' m' c hf hc ih=>
    have Lx:(fun j=>(k:Int)*(match j with | 0=>c | j+1=>f' j))=
        (fun j=>match j with | 0=>(k:Int)*c | j+1=>(k:Int)*f' j):=by
      funext j;cases j<;>rfl
    rw [Lx]
    have AeF:(k:Int)*(c+B*v')=(k:Int)*c+B*((k:Int)*v'):=by ring
    rw [AeF]
    refine .step ((k:Int)*c) ih ?_
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg k)]
    have:=mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg k)
    simpa [Nat.cast_mul] using this
def AXY:List Int ->(Nat ->Int) ->Int
  | [],_=>0
  | x::xs,f=>f 0*x+AXY xs (fun j=>f (j+1))
theorem CWM (env:List Int):AXY env (fun _=>0)=0:=by
  induction env with
  | nil=>rfl
  | cons x xs ih=>simp [AXY,ih]
theorem DDy (env:List Int) (f₁ f₂:Nat ->Int):
    AXY env (fun j=>f₁ j+f₂ j)=AXY env f₁+AXY env f₂:=by
  induction env generalizing f₁ f₂ with
  | nil=>simp [AXY]
  | cons x xs ih=>
    simp only [AXY,ih]
    ring
theorem EVn (env:List Int) (k:Int) (f:Nat ->Int):
    AXY env (fun j=>k*f j)=k*AXY env f:=by
  induction env generalizing f with
  | nil=>simp [AXY]
  | cons x xs ih=>
    simp only [AXY,ih]
    ring
def Bc4 (env:List Int) (row:AAK):Prop:=
  ∃ f:Nat ->Int,
    ALE (B80:Int) f ((row.p:Int) -(row.n:Int)) row.r/\
    AXY env f<=0
theorem Ia1 (env:List Int):Bc4 env ⟨0,0,0⟩:=
  ⟨fun _=>0,by simpa using (ALE.done (B:=(B80:Int)) (m:=0)),by simp [CWM]⟩
theorem IZl {env:List Int} {acc row:AAK} {w:Nat}
    (ha:Bc4 env acc) (hr:Bc4 env row):
    Bc4 env ⟨Nat.add acc.p (Nat.mul w row.p),Nat.add acc.n (Nat.mul w row.n),Nat.add acc.r (Nat.mul w row.r)⟩:=by
  obtain ⟨fa,hfa,hea⟩:=ha
  obtain ⟨fr,hfr,her⟩:=hr
  refine ⟨fun j=>fa j+(w:Int)*fr j,?_,?_⟩
  . have AZ0:=hfa.add (hfr.scale w)
    have hv:((acc.p:Int) -(acc.n:Int))+(w:Int)*((row.p:Int) -(row.n:Int))=
        ((Nat.add acc.p (Nat.mul w row.p):Nat):Int) -((Nat.add acc.n (Nat.mul w row.n):Nat):Int):=by
      simp only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul];ring
    rw [hv] at AZ0
    exact AZ0
  . rw [DDy,EVn]
    exact add_nonpos hea (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg w) her)
def DoP:List Int ->Nat ->Prop
  | [],_=>True
  | x::xs,mask=>(Nat.land mask 1=1 ->0<=x)/\ DoP xs (Nat.shiftRight mask 1)
def HTW (m:Nat):Nat ->Nat ->Nat ->Bool
  | 0,_,D=>Nat.beq D 0
  | Nat.succ fuel,nnMask,D=>
    let d:=Nat.land D M80
    let ok:=@Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land nnMask 1) 1)
      (Nat.beq d 0) (Nat.ble d m)
    @Bool.casesOn (fun _=>Bool) ok false
      (HTW m fuel (Nat.shiftRight nnMask 1) (Nat.shiftRight D SH))
def Fkb (nVars nnMask vp vn m:Nat):Bool:=
  @Bool.casesOn (fun _=>Bool) (Nat.ble (Nat.add (Nat.mul 2 m) 1) B80) false
    (@Bool.casesOn (fun _=>Bool) (Nat.ble vn vp) false
      (let D:=Nat.sub vp vn
       let d0:=Nat.land D M80
       @Bool.casesOn (fun _=>Bool) (Nat.ble 1 d0) false
         (@Bool.casesOn (fun _=>Bool) (Nat.ble d0 m) false
           (HTW m nVars (Nat.shiftRight nnMask 1) (Nat.shiftRight D SH)))))
private theorem Po (D:Nat):Nat.land D M80=D % B80:=by
  have h1:M80=2 ^ SH -1:=by decide
  have h2:B80=2 ^ SH:=by decide
  rw [h1,h2]
  change D &&& (2 ^ SH -1)=D % 2 ^ SH
  exact Nat.and_two_pow_sub_one_eq_mod D SH
private theorem PR (D:Nat):Nat.shiftRight D SH=D/B80:=by
  have h2:B80=2 ^ SH:=by decide
  rw [h2]
  change D>>>SH=D/2 ^ SH
  exact Nat.shiftRight_eq_div_pow D SH
private theorem MZ:(0:Int)<(B80:Int):=by decide
private theorem M9 {x:Int} (hd:(B80:Int)∣x) (hs: |x| <(B80:Int)):x=0:=by
  by_contra UA
  have hda:(B80:Int)∣ |x| :=by
    rcases abs_choice x with h | h<;>rw [h]
    . exact hd
    . exact dvd_neg.mpr hd
  have hle:=Int.le_of_dvd (abs_pos.mpr UA) hda
  linarith
private theorem Q7 {f:Nat ->Int} {m:Nat}
    (hf:ALE (B80:Int) f 0 m) (hm:(m:Int)<(B80:Int)):
    ∀ j,f j=0:=by
  have aux:∀ {f:Nat ->Int} {v:Int} {m:Nat},ALE (B80:Int) f v m ->(m:Int)<(B80:Int) ->v=0 ->∀ j,f j=0:=by
    intro f v m h
    induction h with
    | done=>intro _ _ _;rfl
    | @step f' v' m' c hf' hc ih=>
      intro hm' hv
      have hc0:c=0:=M9 ⟨-v',by linarith⟩ (lt_of_le_of_lt hc hm')
      have hv':v'=0:=by
        rw [hc0,zero_add] at hv
        exact (mul_eq_zero.mp hv).resolve_left (ne_of_gt MZ)
      intro j;cases j with
      | zero=>exact hc0
      | succ j=>exact ih hm' hv' j
  exact aux hf hm rfl
private theorem N2:
    ∀ (fuel:Nat) (env:List Int) (nnMask D m:Nat) (f:Nat ->Int),
      ALE (B80:Int) f (D:Int) m ->
      2*(m:Int)<(B80:Int) ->
      DoP env nnMask ->
      HTW m fuel nnMask D=true ->
      0<=AXY env f
  | 0,env,_,D,m,f,hf,hm,_,AM9=>by
    have hD:D=0:=Nat.eq_of_beq_eq_true AM9
    subst hD
    have hz:=Q7 hf (by omega)
    have Rh:f=fun _=>0:=funext hz
    rw [Rh,CWM]
  | Nat.succ fuel,env,nnMask,D,m,f,hf,hm,hnn,AM9=>by
    unfold HTW at AM9
    rw [Po,PR] at AM9
    have GWZ:(D:Int)=((D % B80:Nat):Int)+(B80:Int)*((D/B80:Nat):Int):=by
      have:=Nat.mod_add_div D B80
      zify at this ⊢
      linarith
    cases hbit:Nat.beq (Nat.land nnMask 1) 1 with
    | false=>
      rw [hbit] at AM9;dsimp only at AM9
      cases hd0:Nat.beq (D % B80) 0 with
      | false=>rw [hd0] at AM9;cases AM9
      | true=>
        rw [hd0] at AM9;dsimp only at AM9
        have hd:D % B80=0:=Nat.eq_of_beq_eq_true hd0
        generalize hv_eq:(D:Int)=v at hf
        cases hf with
        | done=>
          rw [CWM]
        | @step f' v' _ c hf' hc=>
          have Mo:c+(B80:Int)*v'=(B80:Int)*((D/B80:Nat):Int):=by
            rw [hd] at GWZ;simp only [Nat.cast_zero,zero_add] at GWZ;linarith
          have hc0:c=0:=M9 ⟨((D/B80:Nat):Int) -v',by linarith⟩ (by omega)
          have hv':v'=((D/B80:Nat):Int):=by
            rw [hc0,zero_add] at Mo
            exact mul_left_cancel₀ (ne_of_gt MZ) Mo
          rw [hv'] at hf'
          cases env with
          | nil=>simp [AXY]
          | cons x xs=>
            simp only [AXY,hc0,zero_mul,zero_add]
            exact N2 fuel xs (Nat.shiftRight nnMask 1) (D/B80) m f' hf' hm hnn.2 AM9
    | true=>
      rw [hbit] at AM9;dsimp only at AM9
      cases hdm:Nat.ble (D % B80) m with
      | false=>rw [hdm] at AM9;cases AM9
      | true=>
        rw [hdm] at AM9;dsimp only at AM9
        have GcF:D % B80<=m:=Nat.le_of_ble_eq_true hdm
        generalize hv_eq:(D:Int)=v at hf
        cases hf with
        | done=>
          rw [CWM]
        | @step f' v' _ c hf' hc=>
          have Mo:c+(B80:Int)*v'=((D % B80:Nat):Int)+(B80:Int)*((D/B80:Nat):Int):=by
            linarith
          have C9h: |((D % B80:Nat):Int) -c| <(B80:Int):=by
            have h1: |((D % B80:Nat):Int)| <=(m:Int):=by
              rw [abs_of_nonneg (Int.natCast_nonneg _)];exact Int.ofNat_le.mpr GcF
            have h2: |((D % B80:Nat):Int) -c| <= |((D % B80:Nat):Int)| + |c| :=abs_sub _ _
            linarith
          have CRv:((D % B80:Nat):Int) -c=0:=
            M9 ⟨v' -((D/B80:Nat):Int),by linarith⟩ C9h
          have BLB:c=((D % B80:Nat):Int):=by linarith
          have hv':v'=((D/B80:Nat):Int):=by
            have:(B80:Int)*v'=(B80:Int)*((D/B80:Nat):Int):=by linarith
            exact mul_left_cancel₀ (ne_of_gt MZ) this
          rw [hv'] at hf'
          cases env with
          | nil=>simp [AXY]
          | cons x xs=>
            have hx0:0<=x:=hnn.1 (Nat.eq_of_beq_eq_true hbit)
            have DFk:=N2 fuel xs (Nat.shiftRight nnMask 1) (D/B80) m f' hf' hm hnn.2 AM9
            simp only [AXY,BLB]
            exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) hx0) DFk
theorem HRh {xs:List Int} {nVars nnMask:Nat} {acc:AAK}
    (hvalid:Bc4 (1::xs) acc)
    (hnn:DoP xs (Nat.shiftRight nnMask 1))
    (AM9:Fkb nVars nnMask acc.p acc.n acc.r=true):False:=by
  unfold Fkb at AM9
  cases hm_ok:Nat.ble (Nat.add (Nat.mul 2 acc.r) 1) B80 with
  | false=>rw [hm_ok] at AM9;cases AM9
  | true=>
    rw [hm_ok] at AM9;dsimp only at AM9
    cases hvp:Nat.ble acc.n acc.p with
    | false=>rw [hvp] at AM9;cases AM9
    | true=>
      rw [hvp] at AM9;dsimp only at AM9
      have GcT:2*(acc.r:Int)<(B80:Int):=by
        have hle:=Nat.le_of_ble_eq_true hm_ok
        simp only [Nat.add_eq,Nat.mul_eq] at hle
        omega
      have Td:acc.n<=acc.p:=Nat.le_of_ble_eq_true hvp
      set D:=Nat.sub acc.p acc.n
      have It8:((acc.p:Int) -(acc.n:Int))=(D:Int):=by
        dsimp [D];omega
      rw [Po,PR] at AM9
      cases hd1:Nat.ble 1 (D % B80) with
      | false=>rw [hd1] at AM9;cases AM9
      | true=>
        rw [hd1] at AM9;dsimp only at AM9
        cases hdm:Nat.ble (D % B80) acc.r with
        | false=>rw [hdm] at AM9;cases AM9
        | true=>
          rw [hdm] at AM9;dsimp only at AM9
          have Q0:1<=D % B80:=Nat.le_of_ble_eq_true hd1
          have GcF:D % B80<=acc.r:=Nat.le_of_ble_eq_true hdm
          obtain ⟨f,hf,FKJ⟩:=hvalid
          rw [It8] at hf
          have GWZ:(D:Int)=((D % B80:Nat):Int)+(B80:Int)*((D/B80:Nat):Int):=by
            have:=Nat.mod_add_div D B80;zify at this ⊢;linarith
          generalize hv_eq:(D:Int)=v at hf
          cases hf with
          | done=>
            have hD0:D=0:=by omega
            rw [hD0] at Q0;simp at Q0
          | @step f' v' _ c hf' hc=>
            have Mo:c+(B80:Int)*v'=((D % B80:Nat):Int)+(B80:Int)*((D/B80:Nat):Int):=by
              linarith
            have C9h: |((D % B80:Nat):Int) -c| <(B80:Int):=by
              have h1: |((D % B80:Nat):Int)| <=(acc.r:Int):=by
                rw [abs_of_nonneg (Int.natCast_nonneg _)];exact Int.ofNat_le.mpr GcF
              have h2: |((D % B80:Nat):Int) -c| <= |((D % B80:Nat):Int)| + |c| :=abs_sub _ _
              linarith
            have CRv:((D % B80:Nat):Int) -c=0:=
              M9 ⟨v' -((D/B80:Nat):Int),by linarith⟩ C9h
            have BLB:c=((D % B80:Nat):Int):=by linarith
            have hv':v'=((D/B80:Nat):Int):=by
              have:(B80:Int)*v'=(B80:Int)*((D/B80:Nat):Int):=by linarith
              exact mul_left_cancel₀ (ne_of_gt MZ) this
            rw [hv'] at hf'
            have DFk:=N2 nVars xs (Nat.shiftRight nnMask 1) (D/B80) acc.r f' hf' GcT hnn AM9
            simp only [AXY,BLB,mul_one] at FKJ
            have T8:((D % B80:Nat):Int)+AXY xs f'<=0:=FKJ
            omega
def CMd:Nat ->List AAK ->List AAK
  | 0,rs=>rs
  | Nat.succ _,[]=>[]
  | Nat.succ k,_::rs=>CMd k rs
def Ccg (nVars nnMask:Nat):Nat ->List AAK ->Nat ->AAK ->Bool
  | 0,_,_,acc=>Fkb nVars nnMask acc.p acc.n acc.r
  | Nat.succ fuel,ctx,A5j,acc=>
    @Bool.casesOn (fun _=>Bool) (Nat.beq A5j 0)
      (let skip:=Nat.land A5j 63
       let nb:=Nat.land (Nat.shiftRight A5j 6) 15
       let bits:=@Bool.casesOn (fun _=>Nat) (Nat.beq nb 15) (Nat.mul (Nat.add nb 1) 4) 128
       let C7e:=Nat.shiftRight A5j 10
       let w:=Nat.land C7e (Nat.sub (Nat.shiftLeft 1 bits) 1)
       let ADd:=Nat.shiftRight C7e bits
       @List.casesOn AAK (fun _=>Bool) (CMd skip ctx) false fun row tail=>
         Ccg nVars nnMask fuel tail ADd
           ⟨Nat.add acc.p (Nat.mul w row.p),Nat.add acc.n (Nat.mul w row.n),Nat.add acc.r (Nat.mul w row.r)⟩)
      (Fkb nVars nnMask acc.p acc.n acc.r)
def DPi (nVars nnMask:Nat) (ctx:List AAK) (A5j:Nat):Bool:=
  Ccg nVars nnMask 32 ctx A5j ⟨0,0,0⟩
def Auf (env:List Int):List AAK ->Prop
  | []=>True
  | r::rs=>Bc4 env r/\ Auf env rs
theorem HTS {env:List Int}:∀ (k:Nat) (rs:List AAK),Auf env rs ->Auf env (CMd k rs)
  | 0,_,h=>h
  | Nat.succ _,[],_=>True.intro
  | Nat.succ k,_::rs,⟨_,hrs⟩=>HTS k rs hrs
theorem Dyw {xs:List Int} {nVars nnMask:Nat}:
    ∀ (fuel:Nat) (ctx:List AAK) (A5j:Nat) (acc:AAK),
      Auf (1::xs) ctx ->Bc4 (1::xs) acc ->
      DoP xs (Nat.shiftRight nnMask 1) ->
      Ccg nVars nnMask fuel ctx A5j acc=true ->False
  | 0,_,_,acc,_,hacc,hnn,RI=>by
    unfold Ccg at RI
    exact HRh hacc hnn RI
  | Nat.succ fuel,ctx,A5j,acc,AF6,hacc,hnn,RI=>by
    unfold Ccg at RI
    cases hz:Nat.beq A5j 0 with
    | true=>
      rw [hz] at RI;dsimp only at RI
      exact HRh hacc hnn RI
    | false=>
      rw [hz] at RI;dsimp only at RI
      set skip:=Nat.land A5j 63
      have CjK:=HTS skip ctx AF6
      cases hdl:CMd skip ctx with
      | nil=>rw [hdl] at RI;cases RI
      | cons row tail=>
        rw [hdl] at RI CjK
        dsimp only at RI
        exact Dyw fuel tail _ _ CjK.2 (IZl hacc CjK.1) hnn RI
theorem HSB {xs:List Int} {nVars nnMask:Nat} {ctx:List AAK} {A5j:Nat}
    (AF6:Auf (1::xs) ctx) (hnn:DoP xs (Nat.shiftRight nnMask 1))
    (RI:DPi nVars nnMask ctx A5j=true):False:=
  Dyw 32 ctx A5j ⟨0,0,0⟩ AF6 (Ia1 _) hnn RI
theorem OVA {env:List Int} {acc row:AAK} {m1 m2:Nat}
    (ha:Bc4 env acc) (hr:Bc4 env row):
    Bc4 env ⟨Nat.add (Nat.mul m1 acc.p) (Nat.mul m2 row.p),
                Nat.add (Nat.mul m1 acc.n) (Nat.mul m2 row.n),
                Nat.add (Nat.mul m1 acc.r) (Nat.mul m2 row.r)⟩:=by
  obtain ⟨fa,hfa,hea⟩:=ha
  obtain ⟨fr,hfr,her⟩:=hr
  refine ⟨fun j=>(m1:Int)*fa j+(m2:Int)*fr j,?_,?_⟩
  . have AZ0:=(hfa.scale m1).add (hfr.scale m2)
    have hv:(m1:Int)*((acc.p:Int) -(acc.n:Int))+(m2:Int)*((row.p:Int) -(row.n:Int))=
        ((Nat.add (Nat.mul m1 acc.p) (Nat.mul m2 row.p):Nat):Int) -
        ((Nat.add (Nat.mul m1 acc.n) (Nat.mul m2 row.n):Nat):Int):=by
      simp only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul];ring
    rw [hv] at AZ0;exact AZ0
  . rw [DDy,EVn,EVn]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m1) hea)
      (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m2) her)
def Hrt (i:Nat) (ctx:List AAK):AAK:=
  @List.casesOn AAK (fun _=>AAK) (CMd i ctx) ⟨0,0,0⟩ (fun r _=>r)
theorem LHO {env:List Int} (i:Nat) (ctx:List AAK) (AF6:Auf env ctx):
    Bc4 env (Hrt i ctx):=by
  unfold Hrt
  have hd:=HTS i ctx AF6
  cases h:CMd i ctx with
  | nil=>exact Ia1 env
  | cons r rs=>rw [h] at hd;exact hd.1
def MDq:Nat ->Nat ->Nat ->Nat
  | 0,a,_=>a
  | Nat.succ k,a,b=>@Bool.casesOn (fun _=>Nat) (Nat.beq b 0) (MDq k b (Nat.mod a b)) a
def HZo (acc row:AAK) (a b:Nat):AAK:=
  @Bool.casesOn (fun _=>AAK) (Nat.beq b 1)
    (let g:=MDq 24 b (Nat.mod a b)
     let m1:=Nat.div b g
     let m2:=Nat.div a g
     ⟨Nat.add (Nat.mul m1 acc.p) (Nat.mul m2 row.p),
      Nat.add (Nat.mul m1 acc.n) (Nat.mul m2 row.n),
      Nat.add (Nat.mul m1 acc.r) (Nat.mul m2 row.r)⟩)
    ⟨Nat.add acc.p (Nat.mul a row.p),
     Nat.add acc.n (Nat.mul a row.n),
     Nat.add acc.r (Nat.mul a row.r)⟩
theorem LFe {env:List Int} {acc row:AAK} {a b:Nat}
    (ha:Bc4 env acc) (hr:Bc4 env row):Bc4 env (HZo acc row a b):=by
  unfold HZo
  cases Nat.beq b 1 with
  | false=>exact OVA ha hr
  | true=>exact IZl ha hr
def Iaw (acc row:AAK) (ap an rp rn:Nat):AAK:=
  @Bool.casesOn (fun _=>AAK) (Nat.ble ap an)
    (@Bool.casesOn (fun _=>AAK) (Nat.ble rn rp) (HZo acc row (Nat.sub ap an) (Nat.sub rn rp)) acc)
    (@Bool.casesOn (fun _=>AAK) (Nat.ble an ap)
      (@Bool.casesOn (fun _=>AAK) (Nat.ble rp rn) (HZo acc row (Nat.sub an ap) (Nat.sub rp rn)) acc)
      acc)
theorem OJa {env:List Int} {acc row:AAK} {ap an rp rn:Nat}
    (ha:Bc4 env acc) (hr:Bc4 env row):Bc4 env (Iaw acc row ap an rp rn):=by
  unfold Iaw
  cases Nat.ble ap an with
  | false=>
    cases Nat.ble rn rp with
    | false=>exact LFe ha hr
    | true=>exact ha
  | true=>
    cases Nat.ble an ap with
    | false=>
      cases Nat.ble rp rn with
      | false=>exact LFe ha hr
      | true=>exact ha
    | true=>exact ha
def LI2 (acc row:AAK) (v:Nat):AAK:=
  let sh:=Nat.mul v SH
  Iaw acc row
    (Nat.land (Nat.shiftRight acc.p sh) M80) (Nat.land (Nat.shiftRight acc.n sh) M80)
    (Nat.land (Nat.shiftRight row.p sh) M80) (Nat.land (Nat.shiftRight row.n sh) M80)
theorem OKx {env:List Int} {acc row:AAK} {v:Nat}
    (ha:Bc4 env acc) (hr:Bc4 env row):Bc4 env (LI2 acc row v):=
  OJa ha hr
def HTE:Nat ->List AAK ->Nat ->AAK ->AAK
  | 0,_,_,acc=>acc
  | Nat.succ fuel,ctx,A5j,acc=>
    @Bool.casesOn (fun _=>AAK) (Nat.beq A5j 0)
      (let skip:=Nat.land A5j 63
       let nb:=Nat.land (Nat.shiftRight A5j 6) 15
       let bits:=@Bool.casesOn (fun _=>Nat) (Nat.beq nb 15) (Nat.mul (Nat.add nb 1) 4) 128
       let C7e:=Nat.shiftRight A5j 10
       let w:=Nat.land C7e (Nat.sub (Nat.shiftLeft 1 bits) 1)
       let ADd:=Nat.shiftRight C7e bits
       @List.casesOn AAK (fun _=>AAK) (CMd skip ctx) acc fun row tail=>
         HTE fuel tail ADd
           ⟨Nat.add acc.p (Nat.mul w row.p),Nat.add acc.n (Nat.mul w row.n),Nat.add acc.r (Nat.mul w row.r)⟩)
      acc
theorem LEO {env:List Int}:
    ∀ (fuel:Nat) (ctx:List AAK) (A5j:Nat) (acc:AAK),
      Auf env ctx ->Bc4 env acc ->Bc4 env (HTE fuel ctx A5j acc)
  | 0,_,_,_,_,hacc=>hacc
  | Nat.succ fuel,ctx,A5j,acc,AF6,hacc=>by
    unfold HTE
    cases Nat.beq A5j 0 with
    | true=>exact hacc
    | false=>
      dsimp only
      have CjK:=HTS (Nat.land A5j 63) ctx AF6
      generalize CMd (Nat.land A5j 63) ctx=dl at CjK ⊢
      cases dl with
      | nil=>exact hacc
      | cons row tail=>exact LEO fuel tail _ _ CjK.2 (IZl hacc CjK.1)
def FlI (nVars nnMask:Nat):Nat ->List AAK ->Nat ->AAK ->Bool
  | 0,_,_,acc=>Fkb nVars nnMask acc.p acc.n acc.r
  | Nat.succ fuel,ctx,pp,acc=>
    @Bool.casesOn (fun _=>Bool) (Nat.beq pp 0)
      (let SE:=Nat.land pp 63
       let SF:=Nat.land (Nat.shiftRight pp 6) 31
       let ADd:=Nat.shiftRight pp 11
       FlI nVars nnMask fuel ctx ADd (LI2 acc (Hrt SE ctx) SF))
      (Fkb nVars nnMask acc.p acc.n acc.r)
theorem IZg {xs:List Int} {nVars nnMask:Nat}:
    ∀ (fuel:Nat) (ctx:List AAK) (pp:Nat) (acc:AAK),
      Auf (1::xs) ctx ->Bc4 (1::xs) acc ->
      DoP xs (Nat.shiftRight nnMask 1) ->
      FlI nVars nnMask fuel ctx pp acc=true ->False
  | 0,_,_,acc,_,hacc,hnn,RI=>by
    unfold FlI at RI;exact HRh hacc hnn RI
  | Nat.succ fuel,ctx,pp,acc,AF6,hacc,hnn,RI=>by
    unfold FlI at RI
    cases hz:Nat.beq pp 0 with
    | true=>rw [hz] at RI;dsimp only at RI;exact HRh hacc hnn RI
    | false=>
      rw [hz] at RI;dsimp only at RI
      exact IZg fuel ctx _ _ AF6 (OKx hacc (LHO _ ctx AF6)) hnn RI
def IfY (nVars nnMask:Nat) (ctx:List AAK) (code:Nat):Bool:=
  FlI nVars nnMask 32 ctx (Nat.shiftRight code 6) (Hrt (Nat.land code 63) ctx)
theorem LEu {xs:List Int} {nVars nnMask:Nat} {ctx:List AAK} {code:Nat}
    (AF6:Auf (1::xs) ctx) (hnn:DoP xs (Nat.shiftRight nnMask 1))
    (RI:IfY nVars nnMask ctx code=true):False:=
  IZg 32 ctx _ _ AF6 (LHO _ ctx AF6) hnn RI
def IfZ (nVars nnMask:Nat) (ctx:List AAK) (sp pp:Nat):Bool:=
  FlI nVars nnMask 32 ctx pp (HTE 16 ctx sp ⟨0,0,0⟩)
theorem LEv {xs:List Int} {nVars nnMask:Nat} {ctx:List AAK} {sp pp:Nat}
    (AF6:Auf (1::xs) ctx) (hnn:DoP xs (Nat.shiftRight nnMask 1))
    (RI:IfZ nVars nnMask ctx sp pp=true):False:=
  IZg 32 ctx pp _ AF6 (LEO 16 ctx sp ⟨0,0,0⟩ AF6 (Ia1 _)) hnn RI
def Buj (acc:AAK) (idx:Nat) (c:Int):AAK:=
  let sh:=Nat.mul idx SH
  @Int.casesOn (fun _=>AAK) c
    (fun k=>⟨Nat.add acc.p (Nat.shiftLeft k sh),acc.n,Nat.add acc.r k⟩)
    (fun k=>let k':=Nat.succ k;⟨acc.p,Nat.add acc.n (Nat.shiftLeft k' sh),Nat.add acc.r k'⟩)
def AID (ts:List (Nat × Int)):AAK:=
  @List.rec (Nat × Int) (fun _=>AAK) ⟨0,0,0⟩
    (fun t _ ih=>Buj ih t.1 t.2) ts
def NX:List Int ->Nat ->Int
  | [],_=>0
  | x::_,0=>x
  | _::xs,Nat.succ j=>NX xs j
def NY (env:List Int):List (Nat × Int) ->Int
  | []=>0
  | (idx,c)::ts=>c*NX env idx+NY env ts
private theorem Q8 (idx:Nat) (c:Int):
    ALE (B80:Int) (fun j=>if j=idx then c else 0) (c*(B80:Int) ^ idx) c.natAbs:=by
  induction idx with
  | zero=>
    have Lx:(fun j=>if j=0 then c else 0)=(fun j=>match j with | 0=>c | _+1=>0):=by
      funext j;cases j<;>rfl
    rw [Lx]
    simpa [Int.natAbs_eq] using ALE.step c (ALE.done (B:=(B80:Int)) (m:=c.natAbs)) (by rw [Int.abs_eq_natAbs])
  | succ k ih=>
    have Lx:(fun j=>if j=k+1 then c else 0)=
        (fun j=>match j with | 0=>0 | j+1=>if j=k then c else 0):=by
      funext j;cases j<;>simp
    rw [Lx]
    have AeF:c*(B80:Int) ^ (k+1)=0+(B80:Int)*(c*(B80:Int) ^ k):=by ring
    rw [AeF]
    exact ALE.step 0 ih (by simp)
private theorem EGL (env:List Int) (idx:Nat) (c:Int):
    AXY env (fun j=>if j=idx then c else 0)=c*NX env idx:=by
  induction env generalizing idx with
  | nil=>simp [AXY,NX]
  | cons x xs ih=>
    cases idx with
    | zero=>simp [AXY,NX,CWM]
    | succ k=>simp [AXY,NX,ih]
private theorem PL (k idx:Nat):
    ((Nat.shiftLeft k (Nat.mul idx SH):Nat):Int)=(k:Int)*(B80:Int) ^ idx:=by
  have h1:B80=2 ^ SH:=by decide
  change ((k<<<(idx*SH):Nat):Int)=(k:Int)*(B80:Int) ^ idx
  rw [Nat.shiftLeft_eq,h1,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow, <-pow_mul,mul_comm SH idx]
private theorem Q9 (env:List Int) (ts:List (Nat × Int)):
    ∃ f:Nat ->Int,
      ALE (B80:Int) f (((AID ts).p:Int) -((AID ts).n:Int)) (AID ts).r/\
      AXY env f=NY env ts:=by
  induction ts with
  | nil=>
    exact ⟨fun _=>0,by simpa [AID] using ALE.done (B:=(B80:Int)) (m:=0),CWM env⟩
  | cons t ts ih=>
    rcases t with ⟨idx,c⟩
    obtain ⟨f,hf,hev⟩:=ih
    refine ⟨fun j=>f j+(if j=idx then c else 0),?_,?_⟩
    . have AZ0:=hf.add (Q8 idx c)
      change ALE (B80:Int) _ _ _ at AZ0
      have heq:AID ((idx,c)::ts)=Buj (AID ts) idx c:=rfl
      rw [heq]
      cases c with
      | ofNat k=>
        dsimp only [Buj]
        have BHX:(Int.ofNat k).natAbs=k:=rfl
        rw [BHX] at AZ0
        have hv:(((AID ts).p:Int) -((AID ts).n:Int))+(Int.ofNat k)*(B80:Int) ^ idx=
            ((Nat.add (AID ts).p (Nat.shiftLeft k (Nat.mul idx SH)):Nat):Int) -((AID ts).n:Int):=by
          rw [Nat.add_eq,Nat.cast_add,PL,Int.ofNat_eq_natCast];ring
        rw [hv] at AZ0
        exact AZ0
      | negSucc k=>
        dsimp only [Buj]
        have BHX:(Int.negSucc k).natAbs=Nat.succ k:=rfl
        rw [BHX] at AZ0
        have Aum:Int.negSucc k= -((Nat.succ k:Nat):Int):=rfl
        have hv:(((AID ts).p:Int) -((AID ts).n:Int))+(Int.negSucc k)*(B80:Int) ^ idx=
            ((AID ts).p:Int) -((Nat.add (AID ts).n (Nat.shiftLeft (Nat.succ k) (Nat.mul idx SH)):Nat):Int):=by
          rw [Aum,Nat.add_eq,Nat.cast_add,PL];ring
        rw [hv] at AZ0
        exact AZ0
    . rw [DDy,hev,EGL,NY];ring
theorem Atu {env:List Int} {ts:List (Nat × Int)} (h:NY env ts<=0):
    Bc4 env (AID ts):=by
  obtain ⟨f,hf,hev⟩:=Q9 env ts
  exact ⟨f,hf,by rw [hev];exact h⟩
private abbrev K2:=@Atu
end Core
end ProximityPrize.SubmissionBinaryLower.ZCert76
namespace ProximityPrize.SubmissionBinaryLower.ZCert76
open ProximityPrize.SubmissionBinaryLower.ube.MY
section TreeAndEven53
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
inductive ALj where
  | L (w:Nat):ALj
  | P (c:Nat):ALj
  | Q (s p:Nat):ALj
  | B2 (op:Nat) (t:Int) (a b:ALj):ALj
  | B3 (op:Nat) (t:Int) (a b c:ALj):ALj
  | B4 (op:Nat) (a b c d:ALj):ALj
  | B5 (op:Nat) (a b c d e:ALj):ALj
  | B7 (op:Nat) (a b c d e f g:ALj):ALj
  | B8 (op:Nat) (a b c d e f g h:ALj):ALj
def GVq:Nat:=0b1111111111101100
def Jf9:AAK:=AID [(0,16),(7, -1)]
def IyY:AAK:=AID [(0, -1),(3,1)]
def IyZ:AAK:=AID [(0, -1),(12,1),(11,1)]
def JgA:AAK:=AID [(12, -1),(1, -1)]
def JgB:AAK:=AID [(4,2),(2, -1),(12, -6),(1, -4)]
def Jf7:AAK:=AID [(10,1),(12, -1)]
def JgE:AAK:=AID [(11,4),(12, -3),(10,1),(1, -2),(4,1)]
def Iya:AAK:=AID [(0, -1),(5,1),(2, -2),(12, -1)]
def Imd:AAK:=AID [(6,1),(2, -2),(12, -2)]
def IyX:AAK:=AID [(0, -34),(1,8),(4, -4),(12, -31),(5,1),(3,1),(13, -1)]
def JgD:AAK:=AID [(3,1),(2, -1)]
def JgH:AAK:=AID [(0, -1),(15,1)]
def JgJ:AAK:=AID [(15,2),(14, -1)]
def JgK:AAK:=AID [(0, -1),(11,1),(15,1)]
def Jf5:AAK:=AID [(11,1),(15,3),(5, -1)]
def JgG:AAK:=AID [(15,1),(1, -1),(12, -1)]
def JgI:AAK:=AID [(15,2),(2, -1),(12, -1)]
def JgF:AAK:=AID [(3,1),(15,1),(2, -1),(12, -1)]
def JgL:AAK:=AID [(6,1),(5, -1)]
def Jf6:AAK:=AID [(0, -1),(5,1),(6, -1)]
def Jf8:AAK:=AID [(8,1),(7, -1),(9, -1)]
def JgC:AAK:=AID [(0, -170),(1,40),(4, -20),(12, -155),(2, -40),(13, -3),(14, -24),(15, -12)]
def GSl (P:Int):List AAK:=
  let Dab:=if P==2048 then [AID [(0,2048),(7, -1)]]
                 else [AID [(0, -P),(7,1)],AID [(0,P),(7, -1)]]
  Dab++[Jf9,IyY,IyZ,JgA,JgB,Jf7,JgE,Iya,Imd,IyX,
              JgD,JgH,JgJ,JgK,Jf5,JgG,JgI,JgF,JgL,Jf6,Jf8,JgC]
def RTJ:AAK:=AID [(8,1)]
def LYJ:AAK:=AID [(4,1),(2, -1),(12, -1)]
def Pd1:AAK:=AID [(0, -1),(3,1),(12,1),(11,1)]
def Pd2:AAK:=AID [(3,1),(11,2),(15,2),(2, -1)]
def Pd3:AAK:=AID [(3,1),(11,2),(2, -1),(4,1),(12, -1)]
def Pd4:AAK:=AID [(11,2),(1, -1),(12, -1)]
def Pd5:AAK:=AID [(1, -1),(4, -1),(12, -1)]
def Pd6:AAK:=AID [(4,2),(12, -2),(5, -1)]
def DZC:List AAK:=[RTJ,LYJ,Pd1,Pd2,Pd3,Pd4,Pd5,Pd6]
def H9G:AAK:=AID [(7,1),(8, -1)]
def H9H:AAK:=AID [(12,1),(11,1),(3, -1)]
def IaK:List AAK:=[H9G,H9H,LYJ]
def RTP:AAK:=AID [(0,1),(2,1),(4, -1)]
def O3d:AAK:=AID [(4,1),(8, -2),(5, -1),(2,1)]
def O3c:AAK:=AID [(4, -1),(8,2),(5,1),(2, -1)]
def Pdy:AAK:=AID [(4,1),(2, -2),(12, -1),(11,4)]
def Pdz:AAK:=AID [(0, -2),(4,5),(8, -4),(2, -4),(3,2),(12, -5)]
def Pd9:AAK:=AID [(5,3),(12, -3),(3,1),(2, -6),(8,4)]
def PeA:AAK:=AID [(3,1),(10,2),(1, -2),(4,1),(12, -4),(11,4),(5, -1)]
def LqJ:AAK:=AID [(0, -104),(1,40),(4, -20),(12, -155),(2, -40),(13, -3),(14, -24),(15, -12)]
def DY9:List AAK:=[H9G,H9H,RTP,O3d,O3c,Pdy,Pdz,Pd9,PeA,LqJ]
def F8q:AAK:=AID [(11,1)]
def Hgw:AAK:=AID [(0, -1),(11,1)]
def Hgv:AAK:=AID [(0,1),(11, -1)]
def Hgs:AAK:=AID [(0, -1),(5,1)]
def Hgr:AAK:=AID [(0,1),(5, -1)]
def H9I:AAK:=AID [(0,1),(2, -1)]
def Hak:AAK:=AID [(0,4),(1, -2),(4,1)]
def Bby:AAK:=AID [(14,1)]
def F8p:AAK:=AID [(15,1)]
def H9F:AAK:=AID [(3,1)]
def MpE:AAK:=AID [(0,2),(2, -1)]
def MpG:AAK:=AID [(4,1)]
def MpF:AAK:=AID [(0,1),(15, -1)]
def CPM:AAK:=AID [(0,2),(14, -1)]
def MpC:AAK:=AID [(0,3),(5, -1)]
def LqK:AAK:=AID [(0,2),(2, -1),(12, -1)]
def LqI:AAK:=AID [(0,1),(1, -1),(12, -1)]
def DP5:AAK:=AID [(1,40),(4, -20),(5,5),(3,5),(14, -18),(15,10),(13, -1)]
def LqH:AAK:=AID [(0, -28),(1,40),(4, -20),(5,5),(3,5),(14, -4),(15,10),(12,48),(13, -1)]
def LYH:AAK:=AID [(4, -1)]
def LqM:AAK:=AID [(0,1),(4,1)]
def LqL:AAK:=AID [(11,1),(1, -1),(4, -1)]
def FLd:AAK:=AID [(1,1),(2, -1),(4,1)]
def FLc:AAK:=AID [(1, -1),(2,1),(4, -1)]
def RTK:AAK:=AID [(7,1),(1, -2),(2,2),(4, -2)]
def RTL:AAK:=AID [(7,1),(1,2),(2, -2),(4,2)]
def LX6:AAK:=AID [(0, -33),(1,8),(4, -4),(5,1),(3,1),(12, -31)]
def LX7:AAK:=AID [(0, -104),(1,40),(4, -20),(5,15),(3,5),(2, -40),(13, -3),(12, -93)]
def PeB:AAK:=AID [(4,5),(8, -4),(2, -4),(12, -7),(14, -2)]
def B1e:AAK:=AID [(8,1),(7, -1)]
def B1d:AAK:=AID [(8, -1),(7,1)]
def Ham:AAK:=AID [(8,1),(7, -2)]
def Hal:AAK:=AID [(8, -1),(7,2)]
def Hgu:AAK:=AID [(9,1),(8, -1)]
def Hgt:AAK:=AID [(9, -1),(8,1)]
def Hao:AAK:=AID [(8,1),(7, -3)]
def Han:AAK:=AID [(8, -1),(7,3)]
def Haj:AAK:=AID [(8,2),(9, -3)]
def Hgp:AAK:=AID [(7,4),(8, -1)]
def Hgq:AAK:=AID [(7,4),(9, -1)]
def FtY:AAK:=AID [(1,1),(5, -1),(4,2)]
def EJc:AAK:=AID [(0,1),(5,1),(4, -2),(1, -1)]
def EJd:AAK:=AID [(2,1),(4,2),(5, -2)]
def LX8:AAK:=AID [(0, -76),(1,40),(4, -20),(5, -10),(3,5),(12, -2),(11, -20),(13, -2)]
def LX9:AAK:=AID [(0, -76),(1,40),(4,60),(5, -30),(3,5),(12, -42),(13, -2)]
def LYA:AAK:=AID [(0, -76),(1,40),(4, -20),(5,30),(3,5),(12, -42),(2, -60),(13, -2)]
def LYB:AAK:=AID [(0, -46),(1,40),(4,100),(5, -80),(3,5),(12, -42),(2,40),(13, -2)]
def LYC:AAK:=AID [(0, -36),(1,40),(4,80),(5, -70),(3,5),(12, -42),(2,40),(13, -2)]
def Fna:AAK:=AID [(0, -1),(5,1)]
def FnZ:AAK:=AID [(0,2),(5, -1)]
def LYD:AAK:=AID [(0, -66),(1,40),(4, -20),(5, -10),(3,50),(12, -2),(11, -20),(13, -2)]
def LSG:AAK:=AID [(0, -66),(1,40),(4,60),(5, -30),(3,30),(12, -42),(13, -2)]
def LSH:AAK:=AID [(0, -66),(1,40),(4,20),(5, -10),(3,30),(12, -42),(2, -20),(13, -2)]
def LYE:AAK:=AID [(0, -66),(1,40),(4, -20),(5,30),(3,50),(12, -42),(2, -60),(13, -2)]
def LYF:AAK:=AID [(0, -396),(1,240),(4,120),(5, -40),(3,200),(12, -272),(2, -160),(13, -12)]
def LYG:AAK:=AID [(0, -772),(1,480),(4,160),(5, -40),(3,400),(12, -504),(2, -320),(13, -24)]
def LSI:AAK:=AID [(0, -76),(1,40),(4, -20),(5, -10),(3,50),(12, -2),(11, -20),(13, -2)]
def LKd:AAK:=AID [(0, -76),(1,40),(4,60),(5, -30),(3,30),(12, -42),(13, -2)]
def LKe:AAK:=AID [(0, -76),(1,40),(4,20),(5, -10),(3,30),(12, -42),(2, -20),(13, -2)]
def LSJ:AAK:=AID [(0, -76),(1,40),(4, -20),(5,30),(3,50),(12, -42),(2, -60),(13, -2)]
def LSK:AAK:=AID [(0, -456),(1,240),(4,120),(5, -40),(3,200),(12, -272),(2, -160),(13, -12)]
def LSL:AAK:=AID [(0, -892),(1,480),(4,160),(5, -40),(3,400),(12, -504),(2, -320),(13, -24)]
def LSE:AAK:=AID [(2, -2),(4,1),(3, -1),(5,1)]
def Fnb:AAK:=AID [(0, -1),(3,2),(11,1),(12, -2),(2, -2),(4,1),(5,1)]
def HXR:AAK:=AID [(0, -51),(1,40),(4,0),(5,10),(3,0),(12, -42),(2, -40),(13, -2)]
def LSF:AAK:=AID [(0,2),(3, -3),(11, -1),(12,2)]
def Fnc:AAK:=AID [(0,1),(2,2),(4, -1),(3, -2),(5, -1),(11, -1),(12,2)]
def HXS:AAK:=AID [(0, -31),(1,40),(4, -20),(5, -10),(3, -40),(12, -2),(11, -20),(13, -2)]
def HXT:AAK:=AID [(0,1),(2,2),(4, -1),(3,1),(5, -1)]
def HXU:AAK:=AID [(0, -1),(3,3),(11,1),(12, -2)]
def HXV:AAK:=AID [(0, -25),(1,40),(4, -20),(5,5),(3,40),(12, -21),(13, -1)]
def HXW:AAK:=AID [(0, -41),(1,40),(5,10),(12, -42),(2, -40),(13, -2)]
def HXX:AAK:=AID [(0, -21),(1,40),(4, -20),(5, -10),(3, -40),(12, -2),(11, -20),(13, -2)]
def HXQ:AAK:=AID [(5,1)]
def LR8:AAK:=AID [(0,1),(5, -1)]
def LR9:AAK:=AID [(0,2),(3, -1)]
def LSA:AAK:=AID [(0, -1),(3,1)]
def LSB:AAK:=AID [(0,1),(12, -1)]
def MpD:AAK:=AID [(12,1)]
def LSD:AAK:=AID [(5,1),(2, -2),(4,1)]
def LSC:AAK:=AID [(0,1),(2,2),(4, -1),(5, -1)]
def LKc:AAK:=AID [(0, -152),(1,80),(4,5),(5,40),(13, -4),(2, -90)]
private theorem Pq {k r e w a H G c b v i p T u z L xT:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (q:B1H k r e w a H G b v i):
    (2<=T/\ 40*k -20*w+5*a+5*e -18*T+10*u<=p) \/
    (1<=a) \/
    (T<=0/\ a<=0/\ 3*e+v -2*i<=2*r -w+1+e -a/\
      5*(8*k -4*w+a+e)+15*e -42*i -21 -15*a -20*(2*r -w+1+e -a)<=2*p) \/
    (T<=0/\ a<=0/\ 2*r -w+1+e -a<=3*e+v -2*i/\
      5*(8*k -4*w+a+e)+15*e -42*i -21 -15*a -20*(3*e+v -2*i)<=2*p):=by
  rcases h.fix with t | ⟨t,_,g⟩
  . right
    by_cases ha:1<=a
    . exact .inl ha
    right
    have ha0:a<=0:=by omega
    have UA:a ≠ 1:=by omega
    obtain ⟨l,_⟩:=h.KX.E1l (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.KX.Qw.1)
    unfold ProximityPrize.SubmissionBinaryLower.ubQ.uct.EWC at l
    rw [if_pos UA] at l
    rcases le_total (3*e+v -2*i) (2*r -w+1+e -a) with hle | hle
    . left;rw [max_eq_left hle] at l;exact ⟨t,ha0,hle,by omega⟩
    . right;rw [max_eq_right hle] at l;exact ⟨t,ha0,hle,by omega⟩
  . exact .inl ⟨t,by omega⟩
private theorem Py {k r e w a H G c b v i p T u z L xT:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (q:B1H k r e w a H G b v i):
    (2<=T/\ 40*k -20*w+5*a+5*e -18*T+10*u<=p) \/
    (e<=0) \/(2<=e) \/(1<=i) \/(a<=1) \/(a<=2*r -w) \/
    (T<=0/\ e<=1/\ i<=0/\ 2<=a/\ 2*r -w+1<=a/\
      80*k+5*w+40*a<=4*p+90*r+152):=by
  rcases h.fix with t | ⟨t,_,g⟩
  . right
    by_cases he0:e<=0
    . exact .inl he0
    right
    by_cases he2:2<=e
    . exact .inl he2
    right
    by_cases hi1:1<=i
    . exact .inl hi1
    right
    by_cases ha1:a<=1
    . exact .inl ha1
    right
    by_cases hrw:a<=2*r -w
    . exact .inl hrw
    right
    have he1:e=1:=by have:=h.q.he.1;omega
    have hi0:i=0:=by have:=h.q.hi;omega
    obtain ⟨_,_,h3⟩:=h.KX.E1l (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.KX.Qw.1)
    exact ⟨t,by omega,by omega,by omega,by omega,h3 he1 hi0 (by omega) (by omega)⟩
  . exact .inl ⟨t,by omega⟩
inductive LH7 where
  | zero | small | main
  deriving DecidableEq
def AaZ:List AAK ->List AAK ->List AAK
  | [],ctx=>ctx
  | r::rs,ctx=>r::AaZ rs ctx
theorem AOh {env:List Int}:∀ {rs ctx:List AAK},Auf env rs ->Auf env ctx ->Auf env (AaZ rs ctx)
  | [],_,_,AF6=>AF6
  | _::_,_,⟨hr,hrs⟩,AF6=>⟨hr,AOh hrs AF6⟩
def Apq (K3:LH7) (ctx:List AAK):ALj ->Bool
  | .L w=>DPi 15 GVq ctx w
  | .P c=>IfY 15 GVq ctx c
  | .Q s p=>IfZ 15 GVq ctx s p
  | .B2 op t a b=>
    if op<15 then
      let idx:=Nat.add op 1
      Apq K3 (AID [(0, -t),(idx,1)]::ctx) a &&
      Apq K3 (AID [(0,t+1),(idx, -1)]::ctx) b
    else if op==30 then
      Apq K3 (AID [(0, -(2*t)),(2,1),(3, -1)]::ctx) a &&
      Apq K3 (AID [(0,2*t+2),(2, -1),(3,1)]::ctx) b
    else if op==31 then
      Apq K3 (AID [(0, -(2*t)),(6,1)]::ctx) a &&
      Apq K3 (AID [(0,2*t+2),(6, -1)]::ctx) b
    else if op==32 then
      Apq K3 (AID [(0, -(4*t)),(14,1),(15, -2)]::ctx) a &&
      Apq K3 (AID [(0,4*t+4),(14, -1),(15,2)]::ctx) b
    else if op==33 then
      Apq K3 (F8q::ctx) a &&
      Apq K3 (AaZ [Hgw,Hgv,Hgs,Hgr,H9I,Hak,Bby,F8p] ctx) b
    else if op==34 then
      Apq K3 (F8p::ctx) a &&
      Apq K3 (AaZ [MpF,CPM,MpC,LqK,LqI] ctx) b
    else if op==35 then
      Apq K3 (Bby::ctx) a &&
      Apq K3 (AaZ [CPM,F8q,DP5] ctx) b
    else if op==36 then
      Apq K3 (Bby::ctx) a &&
      Apq K3 (AaZ [CPM,LqH] ctx) b
    else if op==40 then
      Apq K3 (AID [(1,2),(2, -2),(4,2),(7, -t)]::ctx) a &&
      Apq K3 (AID [(1, -2),(2,2),(4, -2),(7,t+1)]::ctx) b
    else if op==41 && K3== .zero then
      Apq K3 (LYH::ctx) a &&
      Apq K3 (AaZ [LqM,LqL] ctx) b
    else if op==42 && K3== .zero then
      Apq K3 (F8q::ctx) a &&
      Apq K3 (AaZ [Hgw,Hgv,Hgs,Hgr,H9I,Hak,Bby,F8p,H9F,MpE,MpG] ctx) b
    else if op==48 && K3 != .zero then
      Apq K3 (AID [(7, -t),(8,1)]::ctx) a &&
      Apq K3 (AID [(7,t+1),(8, -1)]::ctx) b
    else false
  | .B3 op t a b c=>
    if op==0 && K3== .zero then
      Apq K3 (AaZ [FLd,FLc] ctx) a &&
      Apq K3 (RTK::ctx) b &&
      Apq K3 (RTL::ctx) c
    else if op==1 && K3== .main then
      Apq K3 (PeB::ctx) a &&
      Apq K3 (AID [(0, -(4*t)),(5,1)]::ctx) b &&
      Apq K3 (AID [(0,4*t+4),(5, -1)]::ctx) c
    else if op==2 && K3== .zero then
      Apq K3 (LX6::ctx) a &&
      Apq K3 (AaZ [CPM,DP5] ctx) b &&
      Apq K3 (LX7::ctx) c
    else false
  | .B4 op a b c d=>
    if op==0 && K3 != .zero then
      Apq K3 (AaZ [B1e,B1d] ctx) a &&
      Apq K3 (AaZ [Ham,Hal,Hgu,Hgt] ctx) b &&
      Apq K3 (AaZ [Hao,Han,Haj] ctx) c &&
      Apq K3 (AaZ [Hgp,Hgq] ctx) d
    else if op==1 && K3== .main then
      Apq K3 (AaZ [CPM,DP5] ctx) a &&
      Apq K3 (Fna::ctx) b &&
      Apq K3 (AaZ [Bby,FnZ,Fnb,HXW] ctx) c &&
      Apq K3 (AaZ [Bby,FnZ,Fnc,HXX] ctx) d
    else if op==2 && K3== .main then
      Apq K3 (AaZ [CPM,DP5] ctx) a &&
      Apq K3 (LR8::ctx) b &&
      Apq K3 (AaZ [Bby,HXQ,Fnb,HXW] ctx) c &&
      Apq K3 (AaZ [Bby,HXQ,Fnc,HXX] ctx) d
    else false
  | .B5 op a b c d e=>
    if op==0 && K3== .main then
      Apq K3 (AaZ [CPM,DP5] ctx) a &&
      Apq K3 (AaZ [Bby,LSE,Fnb,HXR] ctx) b &&
      Apq K3 (AaZ [Bby,LSF,Fnc,HXS] ctx) c &&
      Apq K3 (AaZ [Bby,HXT,HXU,HXV,HXR] ctx) d &&
      Apq K3 (AaZ [Bby,HXT,HXU,HXV,HXS] ctx) e
    else false
  | .B7 op a b c d e f g=>
    if op==0 && K3== .zero then
      Apq K3 (AaZ [CPM,DP5] ctx) a &&
      Apq K3 (AaZ [Bby,FtY] ctx) b &&
      Apq K3 (AaZ [Bby,EJc,EJd,LX8] ctx) c &&
      Apq K3 (AaZ [Bby,EJc,EJd,LX9] ctx) d &&
      Apq K3 (AaZ [Bby,EJc,EJd,LYA] ctx) e &&
      Apq K3 (AaZ [Bby,EJc,EJd,LYB] ctx) f &&
      Apq K3 (AaZ [Bby,EJc,EJd,LYC] ctx) g
    else if op==1 && K3== .zero then
      Apq K3 (CPM::ctx) a &&
      Apq K3 (FtY::ctx) b &&
      Apq K3 (LSI::ctx) c &&
      Apq K3 (AaZ [LKd,LKe] ctx) d &&
      Apq K3 (LSJ::ctx) e &&
      Apq K3 (LSK::ctx) f &&
      Apq K3 (LSL::ctx) g
    else if op==2 && K3== .main then
      Apq K3 (AaZ [CPM,DP5] ctx) a &&
      Apq K3 (H9F::ctx) b &&
      Apq K3 (LR9::ctx) c &&
      Apq K3 (LSB::ctx) d &&
      Apq K3 (Fna::ctx) e &&
      Apq K3 (LSD::ctx) f &&
      Apq K3 (AaZ [Bby,LSA,MpD,FnZ,LSC,LKc] ctx) g
    else false
  | .B8 op a b c d e f g h=>
    if op==0 && K3== .zero then
      Apq K3 (CPM::ctx) a &&
      Apq K3 (FtY::ctx) b &&
      Apq K3 (Fna::ctx) c &&
      Apq K3 (LYD::ctx) d &&
      Apq K3 (AaZ [LSG,LSH] ctx) e &&
      Apq K3 (LYE::ctx) f &&
      Apq K3 (LYF::ctx) g &&
      Apq K3 (LYG::ctx) h
    else false
def EVx (d:Ka) (O2:Bool):AAK:=
  let de:=if O2 then d.e+d.j else d.e
  AID [(0,1),(1,d.k),(2,d.r),(3,de),(4,d.w),(6,d.a),(8,d.g),
         (9,d.c),(10,d.b -d.n),(11,d.v),(12,d.n),(13,d.p),
         (14,2*d.a+d.t),(15, -d.r -d.w -2*d.a)]
def Fj7 (P:Int) (d:Ka) (tz ts tm:ALj):Bool:=
  let base:=GSl P
  Apq .zero  (EVx d false::AaZ DZC base) tz &&
  Apq .small (EVx d true::AaZ IaK base) ts &&
  Apq .main  (EVx d true::AaZ DY9 base) tm
private theorem QL {k r e w a H G c b v i p T u:Int}
    (hr:0<=r) (he:0<=e) (ha:0<=a) (hae:0<=a -a % 2)
    (hH:0<=H) (hG:0<=G) (hc:0<=c) (hb:0<=b)
    (hv:0<=v) (hi:0<=i) (hp:0<=p) (hT:0<=T) (hu:0<=u):
    DoP [k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u] (Nat.shiftRight GVq 1):=by
  refine ⟨fun h=>absurd h (by decide),fun _=>hr,fun _=>he,
          fun h=>absurd h (by decide),fun _=>ha,fun _=>hae,
          fun _=>hH,fun _=>hG,fun _=>hc,fun _=>hb,fun _=>hv,fun _=>hi,
          fun _=>hp,fun _=>hT,fun _=>hu,trivial⟩
private theorem MN {k r e w a H G c b v i p T u z L xT P:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (OA:ubJ P H):
    Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u] (GSl P):=by
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.CC0
  have hH:=h.q.hH
  have he2:=h.q.he.2
  have hv2:=h.q.hv.2
  have hK:=h.q.hK
  have hs:=h.q.hs
  have bi:=h.bi
  have so:=h.so
  have lim:=h.limit
  have S5:=h.oddLimit
  have SS:=h.KX.floor
  have CMk:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u]
      [Jf9,IyY,IyZ,JgA,JgB,Jf7,JgE,Iya,Imd,IyX,
       JgD,JgH,JgJ,JgK,Jf5,JgG,JgI,JgF,JgL,Jf6,Jf8,JgC]:=by
    refine ⟨K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),trivial⟩
  unfold GSl
  unfold ubJ at OA
  by_cases hP:P=2048
  . subst hP
    simp only [↓reduceIte] at OA
    simp only [beq_self_eq_true,↓reduceIte,List.cons_append,List.nil_append]
    exact ⟨K2 (by simp [NY,NX];omega),CMk⟩
  . have P6:(P==2048)=false:=beq_false_of_ne hP
    simp only [P6,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
    simp only [hP,↓reduceIte] at OA
    exact ⟨K2 (by simp [NY,NX];omega),
           K2 (by simp [NY,NX];omega),CMk⟩
private theorem Mr {k r e w a H G c b v i p T u:Int} {K3:LH7}
    (h:uba k r e w a H G c b v i p T u 0 0 0)
    (hb0:H∣2*(k -r+w))
    (hG0:0<=G)
    (L7:match K3 with
      | .zero=>G=0/\ Ccs k r e w v i/\ ALz.even.zero H (k -r+w) 0 0 0 0
      | .small=>H<=G
      | .main=>HSs k r e w a H G b v i T)
    (tree:ALj):
    ∀ (ctx:List AAK),
      Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u] ctx ->
      Apq K3 ctx tree=true ->False:=by
  have hnn:DoP [k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u] (Nat.shiftRight GVq 1):=by
    obtain ⟨_,un,_,_,_,_,_,_,_,yn,_,_,_,_⟩:=h.CC0
    exact QL h.q.hr h.q.he.1 h.q.ha yn (by have:=h.q.hH;omega) hG0
      h.q.hc h.b0 h.q.hv.1 h.q.hi h.KX.pos h.KX.Qw.1 un
  induction tree with
  | L A5j=>
    intro ctx AF6 RI
    exact HSB AF6 hnn RI
  | P code=>
    intro ctx AF6 RI
    exact LEu AF6 hnn RI
  | Q sp pp=>
    intro ctx AF6 RI
    exact LEv AF6 hnn RI
  | B2 op t ta tb iha ihb=>
    intro ctx AF6 RI
    unfold Apq at RI
    by_cases h0:op<15
    . simp only [h0,↓reduceIte,Bool.and_eq_true] at RI
      set idx:=Nat.add op 1
      rcases le_or_gt (NX [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u] idx) t with hle | hgt
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h0,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h30:(op==30)=true
    . simp only [h30,↓reduceIte,Bool.and_eq_true] at RI
      rcases ubS h.q.hp (by decide) t with h1 | h2
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h30,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h31:(op==31)=true
    . simp only [h31,↓reduceIte,Bool.and_eq_true] at RI
      rcases CyU a t with h1 | h2
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h31,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h32:(op==32)=true
    . simp only [h32,↓reduceIte,Bool.and_eq_true] at RI
      rcases ubS h.Jff (by decide) t with h1 | h2
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h32,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h33:(op==33)=true
    . simp only [h33,↓reduceIte,Bool.and_eq_true] at RI
      rcases h.A8P with h1 | ⟨h1,h2,h3,h4,h5,h6⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h33,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h34:(op==34)=true
    . simp only [h34,↓reduceIte,Bool.and_eq_true] at RI
      rcases h.EsS with h1 | ⟨h1,h2,h3,h4,h5⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h34,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h35:(op==35)=true
    . simp only [h35,↓reduceIte,Bool.and_eq_true] at RI
      rcases h.fix with h1 | ⟨h1,h2,h3⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h35,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h36:(op==36)=true
    . simp only [h36,↓reduceIte,Bool.and_eq_true] at RI
      rcases h.Dnp with h1 | ⟨h1,h2⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h36,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h40:(op==40)=true
    . simp only [h40,↓reduceIte,Bool.and_eq_true] at RI
      rcases ubV hb0 (by have:=h.q.hH;omega) t with h1 | h2
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];linarith),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];linarith),AF6⟩
    simp only [h40,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h41:((op==41) && (K3== .zero))=true
    . simp only [h41,↓reduceIte,Bool.and_eq_true] at RI
      have L6:K3= .zero:=by simp at h41;exact h41.2
      subst L6
      rcases L7 with ⟨hGe,hz,_⟩
      subst hGe
      rcases h.neg hz with h1 | ⟨h1,h2⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h41,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h42:((op==42) && (K3== .zero))=true
    . simp only [h42,↓reduceIte,Bool.and_eq_true] at RI
      have L6:K3= .zero:=by simp at h42;exact h42.2
      subst L6
      rcases L7 with ⟨hGe,hz,_⟩
      subst hGe
      rcases h.A8P with h1 | ⟨h1,h2,h3,h4,h5,h6⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . obtain ⟨he0,hr2,hw0,_⟩:=hz.hv h1
        apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h42,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h48:((op==48) && (K3 != .zero))=true
    . simp only [h48,↓reduceIte,Bool.and_eq_true] at RI
      rcases ubV h.hg (by have:=h.q.hH;omega) t with h1 | h2
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];linarith),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];linarith),AF6⟩
    simp only [h48,Bool.false_eq_true,↓reduceIte] at RI
  | B3 op t ta tb tc iha ihb ihc=>
    intro ctx AF6 RI
    unfold Apq at RI
    by_cases h0:((op==0) && (K3== .zero))=true
    . simp only [h0,↓reduceIte,Bool.and_eq_true] at RI
      have L6:K3= .zero:=by simp at h0;exact h0.2
      subst L6
      rcases L7 with ⟨hGe,_,Bmh⟩
      change k -r+w=0 \/H<=2*(k -r+w) \/2*(k -r+w)<= -H at Bmh
      rcases Bmh with hc | hc | hc
      . apply iha _ _ RI.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihc _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h0,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h1:((op==1) && (K3== .main))=true
    . simp only [h1,↓reduceIte,Bool.and_eq_true] at RI
      have LR:K3= .main:=by simp at h1;exact h1.2
      subst LR
      rcases L7.step66 t h.q.hi h.q.he.1 h.KX.Qw.1 with hs | hs | hs
      . apply iha _ _ RI.1.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihc _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h1,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h2:((op==2) && (K3== .zero))=true
    . simp only [h2,↓reduceIte,Bool.and_eq_true] at RI
      have L6:K3= .zero:=by simp at h2;exact h2.2
      subst L6
      rcases L7 with ⟨hGe,_,_⟩
      subst hGe
      rcases h.FH7 with h0 | ⟨h1,h2⟩ | h3
      . apply iha _ _ RI.1.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihc _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h2,Bool.false_eq_true,↓reduceIte] at RI
  | B4 op ta tb tc td iha ihb ihc ihd=>
    intro ctx AF6 RI
    unfold Apq at RI
    by_cases h0:((op==0) && (K3 != .zero))=true
    . simp only [h0,↓reduceIte,Bool.and_eq_true] at RI
      have hhg:H<=G:=by
        cases K3 with
        | zero=>simp at h0
        | small=>exact L7
        | main=>exact L7.hi
      rcases h.bucket hhg with hb | ⟨hb,hc⟩ | ⟨hb,hc⟩ | ⟨hb,hc⟩
      . apply iha _ _ RI.1.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihc _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihd _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h0,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h1:((op==1) && (K3== .main))=true
    . simp only [h1,↓reduceIte,Bool.and_eq_true] at RI
      have LR:K3= .main:=by simp at h1;exact h1.2
      subst LR
      rcases h.ueM L7.toB1H with ⟨h1,h2⟩ | h1 | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
      . apply iha _ _ RI.1.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihc _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihd _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h1,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h2:((op==2) && (K3== .main))=true
    . simp only [h2,↓reduceIte,Bool.and_eq_true] at RI
      have LR:K3= .main:=by simp at h2;exact h2.2
      subst LR
      rcases Pq h L7.toB1H with ⟨h1,h2⟩ | h1 | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
      . apply iha _ _ RI.1.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihc _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihd _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h2,Bool.false_eq_true,↓reduceIte] at RI
  | B5 op ta tb tc td te iha ihb ihc ihd ihe=>
    intro ctx AF6 RI
    unfold Apq at RI
    by_cases h0:((op==0) && (K3== .main))=true
    . simp only [h0,↓reduceIte,Bool.and_eq_true] at RI
      have LR:K3= .main:=by simp at h0;exact h0.2
      subst LR
      rcases h.ubv L7.toB1H with ⟨h1,h2⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩
      . apply iha _ _ RI.1.1.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihc _ _ RI.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihd _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihe _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h0,Bool.false_eq_true,↓reduceIte] at RI
  | B7 op ta tb tc td te tf tg iha ihb ihc ihd ihe ihf ihg=>
    intro ctx AF6 RI
    unfold Apq at RI
    by_cases h0:((op==0) && (K3== .zero))=true
    . simp only [h0,↓reduceIte,Bool.and_eq_true] at RI
      have L6:K3= .zero:=by simp at h0;exact h0.2
      subst L6
      rcases L7 with ⟨hGe,_,_⟩
      subst hGe
      rcases h.ucJ with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
      . apply iha _ _ RI.1.1.1.1.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.1.1.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihc _ _ RI.1.1.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihd _ _ RI.1.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihe _ _ RI.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihf _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihg _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h0,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h1:((op==1) && (K3== .zero))=true
    . simp only [h1,↓reduceIte,Bool.and_eq_true] at RI
      have L6:K3= .zero:=by simp at h1;exact h1.2
      subst L6
      rcases L7 with ⟨hGe,_,_⟩
      subst hGe
      rcases h.FIl with h1 | h1 | h1 | ⟨h1,h2⟩ | h1 | h1 | h1
      . apply iha _ _ RI.1.1.1.1.1.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.1.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihc _ _ RI.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihd _ _ RI.1.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihe _ _ RI.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihf _ _ RI.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihg _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h1,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h2:((op==2) && (K3== .main))=true
    . simp only [h2,↓reduceIte,Bool.and_eq_true] at RI
      have LR:K3= .main:=by simp at h2;exact h2.2
      subst LR
      rcases Py h L7.toB1H with ⟨h1,h2⟩ | h1 | h1 | h1 | h1 | h1 | ⟨h1,h2,h3,h4,h5,h6⟩
      . apply iha _ _ RI.1.1.1.1.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihc _ _ RI.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihd _ _ RI.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihe _ _ RI.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihf _ _ RI.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihg _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h2,Bool.false_eq_true,↓reduceIte] at RI
  | B8 op ta tb tc td te tf tg th iha ihb ihc ihd ihe ihf ihg ihh=>
    intro ctx AF6 RI
    unfold Apq at RI
    by_cases h0:((op==0) && (K3== .zero))=true
    . simp only [h0,↓reduceIte,Bool.and_eq_true] at RI
      have L6:K3= .zero:=by simp at h0;exact h0.2
      subst L6
      rcases L7 with ⟨hGe,_,_⟩
      subst hGe
      rcases h.ucM with h1 | h1 | h1 | h1 | ⟨h1,h2⟩ | h1 | h1 | h1
      . apply iha _ _ RI.1.1.1.1.1.1.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.1.1.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihc _ _ RI.1.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihd _ _ RI.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihe _ _ RI.1.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihf _ _ RI.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihg _ _ RI.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihh _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h0,Bool.false_eq_true,↓reduceIte] at RI
theorem OKR (P:Int) (d:Ka) (tz ts tm:ALj)
    (RI:Fj7 P d tz ts tm=true):ALa P d:=by
  unfold Fj7 at RI
  simp only [Bool.and_eq_true] at RI
  constructor
  . intro k r e w a H c b v i p T u h OA hb0 hz cost
    by_contra Aum
    have BDu:Bc4 [1,k,r,e,w,a,a -a % 2,H,0,c,b,v,i,p,T,u] (EVx d false):=by
      refine Atu ?_
      simp only [Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add] at Aum
      simp only [EVx,NY,NX,Bool.false_eq_true,↓reduceIte]
      linarith
    obtain ⟨n1,n2,n3,n4,n5,n6,_⟩:=h.noG hz
    have hhw:=hz.hw
    have hex:Auf [1,k,r,e,w,a,a -a % 2,H,0,c,b,v,i,p,T,u] DZC:=by
      unfold DZC
      exact ⟨K2 (by simp [NY,NX]),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),trivial⟩
    apply Mr (K3:= .zero) h hb0 le_rfl ⟨rfl,hz,cost⟩ tz _ _ RI.1.1
    exact ⟨BDu,AOh hex (MN h OA)⟩
  . intro k r e w a H G c b v i p T u h OA hb0 hg ie hw
    by_contra Aum
    have BDu:Bc4 [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u] (EVx d true):=by
      refine Atu ?_
      simp only [Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add] at Aum
      simp only [EVx,NY,NX,↓reduceIte]
      linarith
    have hex:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u] IaK:=by
      unfold IaK
      exact ⟨K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),trivial⟩
    apply Mr (K3:= .small) h hb0 (by have:=h.q.hH;omega) hg ts _ _ RI.1.2
    exact ⟨BDu,AOh hex (MN h OA)⟩
  . intro k r e w a H G c b v i p T u h OA hb0 high
    by_contra Aum
    have BDu:Bc4 [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u] (EVx d true):=by
      refine Atu ?_
      simp only [Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add] at Aum
      simp only [EVx,NY,NX,↓reduceIte]
      linarith
    have hg:=high.hi
    have ie:=high.src
    have hw:=high.hw
    have heq:=high.eq
    have hw2:=high.w2
    have hw5:=high.w5
    obtain ⟨lm,la,lb⟩:=h.AY9 high.toB1H
    have hex:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u] DY9:=by
      unfold DY9
      exact ⟨K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),
       K2 (by simp [NY,NX];omega),trivial⟩
    apply Mr (K3:= .main) h hb0 (by have:=h.q.hH;omega) high tm _ _ RI.2
    exact ⟨BDu,AOh hex (MN h OA)⟩
end TreeAndEven53
end ProximityPrize.SubmissionBinaryLower.ZCert76
namespace ProximityPrize.SubmissionBinaryLower.ZCert76
open ProximityPrize.SubmissionBinaryLower.ube.MY
section Full24AndRules53
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
def GVr:Nat:=0x00C1FFEC
def RTN:AAK:=AID [(7, -1),(17, -1)]
def RTO:AAK:=AID [(7, -2),(18, -1)]
def RTQ:AAK:=AID [(2,2),(4, -1),(12,2),(11, -4),(15, -1),(23, -1)]
def O3b:AAK:=AID [(4,1),(2, -1)]
def O3Y:AAK:=AID [(3,1),(1, -2),(4,2),(12, -4),(11,4),(10,1),(2, -1)]
def O3Z:AAK:=AID [(8,1),(2, -1)]
def O3a:AAK:=AID [(7,1),(3,1),(2, -1)]
def Pdu:AAK:=AID [(8,2),(12, -1),(2, -1)]
def Pdv:AAK:=AID [(8,2),(5,1),(4, -1),(2, -1)]
def Pdw:AAK:=AID [(1,4),(2, -4),(4,4),(7, -1)]
def O3f:AAK:=AID [(1,4),(2, -4),(4,4),(7, -2)]
def O3e:AAK:=AID [(1, -4),(2,4),(4, -4),(7,2)]
def Cmj:AAK:=AID [(17, -1)]
def Pdx:AAK:=AID [(7,3),(1, -4),(2,4),(4, -4)]
def O3j:AAK:=AID [(1,1),(2, -1),(4,1)]
def O3i:AAK:=AID [(1, -1),(2,1),(4, -1)]
def O3h:AAK:=AID [(4,3),(2, -2),(12, -3),(11,4)]
def O3g:AAK:=AID [(11,2),(2, -1)]
def Eaa:AAK:=AID [(7, -1),(18, -1)]
def O3k:AAK:=AID [(24,1),(7, -1),(17, -1)]
def O3l:AAK:=AID [(24,1),(7, -2),(18, -1)]
def Pd7:AAK:=AID [(5,4),(8,8),(4, -4),(2, -4),(24, -1)]
def Pd8:AAK:=AID [(8,4),(2, -2),(12, -2),(24, -1)]
def PeC:AAK:=AID [(24,1),(8, -4),(7,1)]
def O3m:AAK:=AID [(8,4),(17, -1)]
def O3n:AAK:=AID [(8,4),(24, -1)]
def Otr:AAK:=AID [(1,4),(2, -4),(4,4),(7, -9)]
def Ood:AAK:=AID [(1,4),(2, -4),(4,4),(7, -10)]
def Ooc:AAK:=AID [(1, -4),(2,4),(4, -4),(7,10)]
def Ots:AAK:=AID [(7,11),(1, -4),(2,4),(4, -4)]
def Ott:AAK:=AID [(1,4),(2, -4),(4,4),(7, -15)]
def Oof:AAK:=AID [(1,4),(2, -4),(4,4),(7, -16)]
def Ooe:AAK:=AID [(1, -4),(2,4),(4, -4),(7,16)]
def Otu:AAK:=AID [(7,17),(1, -4),(2,4),(4, -4)]
def BEr (m:Int):AAK:=AID [(1,4),(2, -4),(4,4),(7, -m)]
def BF3 (m:Int):AAK:=AID [(7,m),(1, -4),(2,4),(4, -4)]
def AXH  (AsB:Nat) (c:Int):AAK:=AID [(7,c),(AsB, -1)]
def Buk (AsB:Nat) (lo pen:Int):AAK:=
  AID [(7,lo),(1,4*pen),(2, -4*pen),(4,4*pen),(AsB, -1)]
def HXY (AsB:Nat) (rst mul:Int):AAK:=
  AID [(7,rst),(24,mul),(AsB, -1)]
def DUM:AAK:=AID [(18, -1)]
def MpB:AAK:=AID [(7,1),(18, -1)]
def LqG:AAK:=AID [(7,3),(18, -1)]
def D3S:AAK:=AID [(7,2),(17, -1)]
def LqF:AAK:=AID [(7,4),(17, -1)]
def FtX  (m:Int):AAK:=AID [(24,1),(7, -m)]
def E1n:AAK:=AID [(7,1),(16, -1)]
def Hgo:AAK:=AID [(7,2),(8, -1)]
def Iiz:AAK:=AID [(5,1),(8,2),(1, -1),(4, -2)]
def Ii0:AAK:=AID [(8,2),(2,1),(12, -1),(1, -2),(4, -2)]
def Oog:AAK:=AID [(0, -2),(14,1)]
def Otv:AAK:=AID [(22,1)]
def Otw:AAK:=AID [(22,1),(14, -1),(0,2)]
def Ii1:AAK:=AID [(22, -1),(14,1),(0, -2)]
def IyW:AAK:=AID [(7,6),(17, -1)]
def DZB (P:Int):List AAK:=
  RTN::RTO::GSl P
def EGR:List AAK:=[H9G,H9H,O3b,O3Y,O3Z,O3a,LqJ]
def EGN:List AAK:=[H9G,H9H,O3j,O3i,O3h,O3g,Cmj,Eaa,O3k,O3l]
def BXB (d:Ka) (O2:Bool) (Pmt C E S:Int):AAK:=
  let de:=if O2 then d.e+d.j else d.e
  AID [(0,1),(1,d.k),(2,d.r),(3,de),(4,d.w),(6,d.a),(8,d.g),
         (9,d.c),(10,d.b -d.n),(11,d.v),(12,d.n),(13,d.p),
         (14,2*d.a+d.t),(15, -d.r -d.w -2*d.a),
         (16,d.z),(17,d.l),(18,d.x),(19,d.s),
         (20,C),(21,E),(22,Pmt*d.p),(23,S)]
inductive BNV where
  | zero | X4 | Wu | main | main2H | main3H | zeroMt | farMt | nearMt | mainMt | main2HMt | main3HMt
  deriving DecidableEq
def B4y (f:BNV):Bool:=f== .zero || f== .zeroMt
def EHO  (f:BNV):Bool:=f== .X4 || f== .farMt
def Dm1 (f:BNV):Bool:=f== .Wu || f== .nearMt
def Dm0 (f:BNV):Bool:=f== .main || f== .main2H || f== .main3H || f== .mainMt || f== .main2HMt || f== .main3HMt
def Eri   (f:BNV):Bool:=f== .main2H || f== .main2HMt
def Erj   (f:BNV):Bool:=f== .main3H || f== .main3HMt
def IiB  (f:BNV):Bool:=f== .zeroMt || f== .farMt || f== .nearMt || f== .mainMt || f== .main2HMt || f== .main3HMt
def HUa (f:BNV):Bool:=!Dm1 f
def AhN (K3:BNV) (ctx:List AAK):ALj ->Bool
  | .L w=>DPi 24 GVr ctx w
  | .P c=>IfY 24 GVr ctx c
  | .Q s p=>IfZ 24 GVr ctx s p
  | .B2 op t a b=>
    if op<24 then
      let idx:=Nat.add op 1
      AhN K3 (AID [(0, -t),(idx,1)]::ctx) a &&
      AhN K3 (AID [(0,t+1),(idx, -1)]::ctx) b
    else if op==30 then
      AhN K3 (AID [(0, -(2*t)),(2,1),(3, -1)]::ctx) a &&
      AhN K3 (AID [(0,2*t+2),(2, -1),(3,1)]::ctx) b
    else if op==31 then
      AhN K3 (AID [(0, -(2*t)),(6,1)]::ctx) a &&
      AhN K3 (AID [(0,2*t+2),(6, -1)]::ctx) b
    else if op==32 then
      AhN K3 (AID [(0, -(4*t)),(14,1),(15, -2)]::ctx) a &&
      AhN K3 (AID [(0,4*t+4),(14, -1),(15,2)]::ctx) b
    else if op==33 then
      AhN K3 (F8q::ctx) a &&
      AhN K3 (AaZ [Hgw,Hgv,Hgs,Hgr,H9I,Hak,Bby,F8p] ctx) b
    else if op==34 then
      AhN K3 (F8p::ctx) a &&
      AhN K3 (AaZ [MpF,CPM,MpC,LqK,LqI] ctx) b
    else if op==35 then
      AhN K3 (Bby::ctx) a &&
      AhN K3 (AaZ [CPM,F8q,DP5] ctx) b
    else if op==36 then
      AhN K3 (Bby::ctx) a &&
      AhN K3 (AaZ [CPM,LqH] ctx) b
    else if op==41 && B4y K3 then
      AhN K3 (LYH::ctx) a &&
      AhN K3 (AaZ [LqM,LqL] ctx) b
    else if op==42 && B4y K3 then
      AhN K3 (F8q::ctx) a &&
      AhN K3 (AaZ [Hgw,Hgv,Hgs,Hgr,H9I,Hak,Bby,F8p,H9F,MpE,MpG] ctx) b
    else if op==43 && HUa K3 then
      AhN K3 (AID [(1,4),(2, -4),(4,4),(7, -t)]::ctx) a &&
      AhN K3 (AID [(1, -4),(2,4),(4, -4),(7,t+1)]::ctx) b
    else if op==44 && EHO K3 then
      AhN K3 (Pdu::ctx) a &&
      AhN K3 (Pdv::ctx) b
    else if op==45 && Dm1 K3 then
      AhN K3 (Pd7::ctx) a &&
      AhN K3 (Pd8::ctx) b
    else if op==46 && Dm1 K3 then
      AhN K3 (PeC::ctx) a &&
      AhN K3 (AaZ [O3m,O3n] ctx) b
    else if op==47 && IiB K3 then
      AhN K3 (AaZ [Oog,Otv] ctx) a &&
      AhN K3 (AaZ [CPM,Otw,Ii1] ctx) b
    else if op==48 && !B4y K3 then
      AhN K3 (AID [(7, -t),(8,1)]::ctx) a &&
      AhN K3 (AID [(7,t+1),(8, -1)]::ctx) b
    else false
  | .B3 op _ a b c=>
    if op==2 && B4y K3 then
      AhN K3 (LX6::ctx) a &&
      AhN K3 (AaZ [CPM,DP5] ctx) b &&
      AhN K3 (LX7::ctx) c
    else if op==3 && EHO K3 then
      AhN K3 (Pdw::ctx) a &&
      AhN K3 (AaZ [O3f,O3e,Cmj] ctx) b &&
      AhN K3 (Pdx::ctx) c
    else if op==4 && Eri K3 then
      AhN K3 (Otr::ctx) a &&
      AhN K3 (AaZ [Ood,Ooc,Cmj] ctx) b &&
      AhN K3 (Ots::ctx) c
    else if op==5 && Erj K3 then
      AhN K3 (Ott::ctx) a &&
      AhN K3 (AaZ [Oof,Ooe,Cmj,Eaa] ctx) b &&
      AhN K3 (Otu::ctx) c
    else false
  | .B4 op a b c d=>
    if op==0 && !B4y K3 then
      AhN K3 (AaZ [B1e,B1d] ctx) a &&
      AhN K3 (AaZ [Ham,Hal,Hgu,Hgt] ctx) b &&
      AhN K3 (AaZ [Hao,Han,Haj] ctx) c &&
      AhN K3 (AaZ [Hgp,Hgq] ctx) d
    else if op==1 && Dm0 K3 then
      AhN K3 (AaZ [CPM,DP5] ctx) a &&
      AhN K3 (Fna::ctx) b &&
      AhN K3 (AaZ [Bby,FnZ,Fnb,HXW] ctx) c &&
      AhN K3 (AaZ [Bby,FnZ,Fnc,HXX] ctx) d
    else if op==2 && Dm0 K3 then
      AhN K3 (AaZ [CPM,DP5] ctx) a &&
      AhN K3 (LR8::ctx) b &&
      AhN K3 (AaZ [Bby,HXQ,Fnb,HXW] ctx) c &&
      AhN K3 (AaZ [Bby,HXQ,Fnc,HXX] ctx) d
    else false
  | .B5 op a b c d e=>
    if op==0 && Dm0 K3 then
      AhN K3 (AaZ [CPM,DP5] ctx) a &&
      AhN K3 (AaZ [Bby,LSE,Fnb,HXR] ctx) b &&
      AhN K3 (AaZ [Bby,LSF,Fnc,HXS] ctx) c &&
      AhN K3 (AaZ [Bby,HXT,HXU,HXV,HXR] ctx) d &&
      AhN K3 (AaZ [Bby,HXT,HXU,HXV,HXS] ctx) e
    else false
  | .B7 op a b c d e f g=>
    if op==0 && B4y K3 then
      AhN K3 (AaZ [CPM,DP5] ctx) a &&
      AhN K3 (AaZ [Bby,FtY] ctx) b &&
      AhN K3 (AaZ [Bby,EJc,EJd,LX8] ctx) c &&
      AhN K3 (AaZ [Bby,EJc,EJd,LX9] ctx) d &&
      AhN K3 (AaZ [Bby,EJc,EJd,LYA] ctx) e &&
      AhN K3 (AaZ [Bby,EJc,EJd,LYB] ctx) f &&
      AhN K3 (AaZ [Bby,EJc,EJd,LYC] ctx) g
    else if op==1 && B4y K3 then
      AhN K3 (CPM::ctx) a &&
      AhN K3 (FtY::ctx) b &&
      AhN K3 (LSI::ctx) c &&
      AhN K3 (AaZ [LKd,LKe] ctx) d &&
      AhN K3 (LSJ::ctx) e &&
      AhN K3 (LSK::ctx) f &&
      AhN K3 (LSL::ctx) g
    else if op==2 && Dm0 K3 then
      AhN K3 (AaZ [CPM,DP5] ctx) a &&
      AhN K3 (H9F::ctx) b &&
      AhN K3 (LR9::ctx) c &&
      AhN K3 (LSB::ctx) d &&
      AhN K3 (Fna::ctx) e &&
      AhN K3 (LSD::ctx) f &&
      AhN K3 (AaZ [Bby,LSA,MpD,FnZ,LSC,LKc] ctx) g
    else false
  | .B8 op a b c d e f g h=>
    if op==0 && B4y K3 then
      AhN K3 (CPM::ctx) a &&
      AhN K3 (FtY::ctx) b &&
      AhN K3 (Fna::ctx) c &&
      AhN K3 (LYD::ctx) d &&
      AhN K3 (AaZ [LSG,LSH] ctx) e &&
      AhN K3 (LYE::ctx) f &&
      AhN K3 (LYF::ctx) g &&
      AhN K3 (LYG::ctx) h
    else false
private theorem Qn {k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M:Int}
    (hr:0<=r) (he:0<=e) (ha:0<=a) (hae:0<=a -a % 2)
    (hH:0<=H) (hG:0<=G) (hc:0<=c) (hb:0<=b)
    (hv:0<=v) (hi:0<=i) (hp:0<=p) (hT:0<=T) (hu:0<=u)
    (hz:0<=z) (hmt:0<=mt) (hsp:0<=sp):
    DoP [k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,sp,M]
      (Nat.shiftRight GVr 1):=by
  refine ⟨fun h=>absurd h (by decide),fun _=>hr,fun _=>he,
          fun h=>absurd h (by decide),fun _=>ha,fun _=>hae,
          fun _=>hH,fun _=>hG,fun _=>hc,fun _=>hb,fun _=>hv,fun _=>hi,
          fun _=>hp,fun _=>hT,fun _=>hu,
          fun _=>hz,fun h=>absurd h (by decide),fun h=>absurd h (by decide),
          fun h=>absurd h (by decide),fun h=>absurd h (by decide),fun h=>absurd h (by decide),
          fun _=>hmt,fun _=>hsp,fun h=>absurd h (by decide),trivial⟩
private theorem M8 {k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M P:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (OA:ubJ P H):
    Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,sp,M]
      (DZB P):=by
  have h1:=MN h OA
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.CC0
  have hH:=h.q.hH;have hL:=h.q.hL;have hX:=h.q.hX
  have he2:=h.q.he.2;have hv2:=h.q.hv.2;have hK:=h.q.hK;have hs:=h.q.hs
  have bi:=h.bi;have so:=h.so;have lim:=h.limit;have S5:=h.oddLimit;have SS:=h.KX.floor
  have CMk:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,sp,M]
      [Jf9,IyY,IyZ,JgA,JgB,Jf7,JgE,Iya,Imd,IyX,
       JgD,JgH,JgJ,JgK,Jf5,JgG,JgI,JgF,JgL,Jf6,Jf8,JgC]:=by
    refine ⟨K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),trivial⟩
  unfold DZB GSl
  unfold ubJ at OA
  refine ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),?_⟩
  by_cases hP:P=2048
  . subst hP
    simp only [↓reduceIte] at OA
    simp only [beq_self_eq_true,↓reduceIte,List.cons_append,List.nil_append]
    exact ⟨K2 (by simp [NY,NX];omega),CMk⟩
  . have P6:(P==2048)=false:=beq_false_of_ne hP
    simp only [P6,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
    simp only [hP,↓reduceIte] at OA
    exact ⟨K2 (by simp [NY,NX];omega),
           K2 (by simp [NY,NX];omega),CMk⟩
structure DZl (k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M:Int) (K3:BNV):Prop where
  hG0:0<=G
  D7K:0<=mt
  DIh:0<=sp
  O9W:IiB K3=true ->mt=max (T -2) 0
  I8L:HUa K3=true ->H∣4*(k -r+w)
  Fr2:B4y K3=true ->G=0/\ Ccs k r e w v i
  hHG:B4y K3=false ->H<=G
  MDs:EHO K3=true ->(2*G -i<=r \/2*G+a<=w+r)/\
            (4*(k -r+w)<=H \/(4*(k -r+w)=2*H/\ 0<=L) \/3*H<=4*(k -r+w))
  Ldb:Dm1 K3=true ->(4*(a+2*G -w -r)<=M \/4*G -2*(r+i)<=M)/\
            (4*G -H<M ->4*G<=L/\ 4*G<=M)
  Hed:Dm0 K3=true ->B1H k r e w a H G b v i
  h2H:Eri K3=true ->4*(k -r+w)<=9*H \/(4*(k -r+w)=10*H/\ 0<=L) \/11*H<=4*(k -r+w)
  h3H:Erj K3=true ->4*(k -r+w)<=15*H \/(4*(k -r+w)=16*H/\ 0<=L/\ -H<=xT) \/17*H<=4*(k -r+w)
private theorem K5 {k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M:Int} {K3:BNV}
    (h:uba k r e w a H G c b v i p T u z L xT)
    (fw:DZl k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M K3)
    (tree:ALj):
    ∀ (ctx:List AAK),
      Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,sp,M] ctx ->
      AhN K3 ctx tree=true ->False:=by
  have hnn:DoP [k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,sp,M]
      (Nat.shiftRight GVr 1):=by
    obtain ⟨_,un,_,_,_,_,_,_,_,yn,_,_,_,_⟩:=h.CC0
    exact Qn h.q.hr h.q.he.1 h.q.ha yn (by have:=h.q.hH;omega) fw.hG0
      h.q.hc h.b0 h.q.hv.1 h.q.hi h.KX.pos h.KX.Qw.1 un h.cz fw.D7K fw.DIh
  induction tree with
  | L A5j=>
    intro ctx AF6 RI
    exact HSB AF6 hnn RI
  | P code=>
    intro ctx AF6 RI
    exact LEu AF6 hnn RI
  | Q sp pp=>
    intro ctx AF6 RI
    exact LEv AF6 hnn RI
  | B2 op t ta tb iha ihb=>
    intro ctx AF6 RI
    unfold AhN at RI
    by_cases h0:op<24
    . simp only [h0,↓reduceIte,Bool.and_eq_true] at RI
      set idx:=Nat.add op 1
      rcases le_or_gt (NX [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,sp,M] idx) t with hle | hgt
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h0,↓reduceIte] at RI
    by_cases h30:(op==30)=true
    . simp only [h30,↓reduceIte,Bool.and_eq_true] at RI
      rcases ubS h.q.hp (by decide) t with h1 | h2
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h30,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h31:(op==31)=true
    . simp only [h31,↓reduceIte,Bool.and_eq_true] at RI
      rcases CyU a t with h1 | h2
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h31,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h32:(op==32)=true
    . simp only [h32,↓reduceIte,Bool.and_eq_true] at RI
      rcases ubS h.Jff (by decide) t with h1 | h2
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h32,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h33:(op==33)=true
    . simp only [h33,↓reduceIte,Bool.and_eq_true] at RI
      rcases h.A8P with h1 | ⟨h1,h2,h3,h4,h5,h6⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h33,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h34:(op==34)=true
    . simp only [h34,↓reduceIte,Bool.and_eq_true] at RI
      rcases h.EsS with h1 | ⟨h1,h2,h3,h4,h5⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h34,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h35:(op==35)=true
    . simp only [h35,↓reduceIte,Bool.and_eq_true] at RI
      rcases h.fix with h1 | ⟨h1,h2,h3⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h35,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h36:(op==36)=true
    . simp only [h36,↓reduceIte,Bool.and_eq_true] at RI
      rcases h.Dnp with h1 | ⟨h1,h2⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h36,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h41:((op==41) && B4y K3)=true
    . simp only [h41,↓reduceIte,Bool.and_eq_true] at RI
      have L6:B4y K3=true:=(Bool.and_eq_true _ _).mp h41 |>.2
      obtain ⟨hGe,hz⟩:=fw.Fr2 L6
      subst hGe
      rcases h.neg hz with h1 | ⟨h1,h2⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h41,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h42:((op==42) && B4y K3)=true
    . simp only [h42,↓reduceIte,Bool.and_eq_true] at RI
      have L6:B4y K3=true:=(Bool.and_eq_true _ _).mp h42 |>.2
      obtain ⟨hGe,hz⟩:=fw.Fr2 L6
      subst hGe
      rcases h.A8P with h1 | ⟨h1,h2,h3,h4,h5,h6⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . obtain ⟨he0,hr2,hw0,_⟩:=hz.hv h1
        apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h42,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h43:((op==43) && HUa K3)=true
    . simp only [h43,↓reduceIte,Bool.and_eq_true] at RI
      have hhb:=fw.I8L ((Bool.and_eq_true _ _).mp h43 |>.2)
      rcases ubV hhb (by have:=h.q.hH;omega) t with h1 | h2
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];linarith),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];linarith),AF6⟩
    simp only [h43,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h44:((op==44) && EHO K3)=true
    . simp only [h44,↓reduceIte,Bool.and_eq_true] at RI
      rcases (fw.MDs ((Bool.and_eq_true _ _).mp h44 |>.2)).1 with h1 | h2
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h44,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h45:((op==45) && Dm1 K3)=true
    . simp only [h45,↓reduceIte,Bool.and_eq_true] at RI
      rcases (fw.Ldb ((Bool.and_eq_true _ _).mp h45 |>.2)).1 with h1 | h2
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h45,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h46:((op==46) && Dm1 K3)=true
    . simp only [h46,↓reduceIte,Bool.and_eq_true] at RI
      rcases uca (fw.Ldb ((Bool.and_eq_true _ _).mp h46 |>.2)).2 with h1 | ⟨h1,h2⟩
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h46,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h47:((op==47) && IiB K3)=true
    . simp only [h47,↓reduceIte,Bool.and_eq_true] at RI
      have hmt:=fw.O9W ((Bool.and_eq_true _ _).mp h47 |>.2)
      rcases le_or_gt T 2 with hT | hT
      . apply iha _ _ RI.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h47,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h48:((op==48) && !B4y K3)=true
    . simp only [h48,↓reduceIte,Bool.and_eq_true] at RI
      rcases ubV h.hg (by have:=h.q.hH;omega) t with h1 | h2
      . apply iha _ _ RI.1;exact ⟨K2 (by simp [NY,NX];linarith),AF6⟩
      . apply ihb _ _ RI.2;exact ⟨K2 (by simp [NY,NX];linarith),AF6⟩
    simp only [h48,Bool.false_eq_true,↓reduceIte] at RI
  | B3 op _ ta tb tc iha ihb ihc=>
    intro ctx AF6 RI
    unfold AhN at RI
    by_cases h2:((op==2) && B4y K3)=true
    . simp only [h2,↓reduceIte,Bool.and_eq_true] at RI
      obtain ⟨hGe,_⟩:=fw.Fr2 ((Bool.and_eq_true _ _).mp h2 |>.2)
      subst hGe
      rcases h.FH7 with h0 | ⟨h1,h2⟩ | h3
      . apply iha _ _ RI.1.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihc _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h2,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h3:((op==3) && EHO K3)=true
    . simp only [h3,↓reduceIte,Bool.and_eq_true] at RI
      rcases (fw.MDs ((Bool.and_eq_true _ _).mp h3 |>.2)).2 with h0 | ⟨h1,h2⟩ | h3
      . apply iha _ _ RI.1.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihc _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h3,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h4:((op==4) && Eri K3)=true
    . simp only [h4,↓reduceIte,Bool.and_eq_true] at RI
      rcases fw.h2H ((Bool.and_eq_true _ _).mp h4 |>.2) with h0 | ⟨h1,h2⟩ | h3
      . apply iha _ _ RI.1.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihc _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h4,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h5:((op==5) && Erj K3)=true
    . simp only [h5,↓reduceIte,Bool.and_eq_true] at RI
      rcases fw.h3H ((Bool.and_eq_true _ _).mp h5 |>.2) with h0 | ⟨h1,h2,h3⟩ | h4
      . apply iha _ _ RI.1.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihc _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h5,Bool.false_eq_true,↓reduceIte] at RI
  | B4 op ta tb tc td iha ihb ihc ihd=>
    intro ctx AF6 RI
    unfold AhN at RI
    by_cases h0:((op==0) && !B4y K3)=true
    . simp only [h0,↓reduceIte,Bool.and_eq_true] at RI
      have hnz:B4y K3=false:=by
        have:=(Bool.and_eq_true _ _).mp h0 |>.2;simpa using this
      rcases h.bucket (fw.hHG hnz) with hb | ⟨hb,hc⟩ | ⟨hb,hc⟩ | ⟨hb,hc⟩
      . apply iha _ _ RI.1.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihc _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihd _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h0,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h1:((op==1) && Dm0 K3)=true
    . simp only [h1,↓reduceIte,Bool.and_eq_true] at RI
      have BY0:=fw.Hed ((Bool.and_eq_true _ _).mp h1 |>.2)
      rcases h.ueM BY0 with ⟨h1,h2⟩ | h1 | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
      . apply iha _ _ RI.1.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihc _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihd _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h1,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h2:((op==2) && Dm0 K3)=true
    . simp only [h2,↓reduceIte,Bool.and_eq_true] at RI
      have BY0:=fw.Hed ((Bool.and_eq_true _ _).mp h2 |>.2)
      rcases Pq h BY0 with ⟨h1,h2⟩ | h1 | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
      . apply iha _ _ RI.1.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihc _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihd _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h2,Bool.false_eq_true,↓reduceIte] at RI
  | B5 op ta tb tc td te iha ihb ihc ihd ihe=>
    intro ctx AF6 RI
    unfold AhN at RI
    by_cases h0:((op==0) && Dm0 K3)=true
    . simp only [h0,↓reduceIte,Bool.and_eq_true] at RI
      have BY0:=fw.Hed ((Bool.and_eq_true _ _).mp h0 |>.2)
      rcases h.ubv BY0 with ⟨h1,h2⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩
      . apply iha _ _ RI.1.1.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihc _ _ RI.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihd _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihe _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h0,Bool.false_eq_true,↓reduceIte] at RI
  | B7 op ta tb tc td te tf tg iha ihb ihc ihd ihe ihf ihg=>
    intro ctx AF6 RI
    unfold AhN at RI
    by_cases h0:((op==0) && B4y K3)=true
    . simp only [h0,↓reduceIte,Bool.and_eq_true] at RI
      obtain ⟨hGe,_⟩:=fw.Fr2 ((Bool.and_eq_true _ _).mp h0 |>.2)
      subst hGe
      rcases h.ucJ with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
      . apply iha _ _ RI.1.1.1.1.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.1.1.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihc _ _ RI.1.1.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihd _ _ RI.1.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihe _ _ RI.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihf _ _ RI.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihg _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h0,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h1:((op==1) && B4y K3)=true
    . simp only [h1,↓reduceIte,Bool.and_eq_true] at RI
      obtain ⟨hGe,_⟩:=fw.Fr2 ((Bool.and_eq_true _ _).mp h1 |>.2)
      subst hGe
      rcases h.FIl with h1 | h1 | h1 | ⟨h1,h2⟩ | h1 | h1 | h1
      . apply iha _ _ RI.1.1.1.1.1.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.1.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihc _ _ RI.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihd _ _ RI.1.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihe _ _ RI.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihf _ _ RI.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihg _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h1,Bool.false_eq_true,↓reduceIte] at RI
    by_cases h2:((op==2) && Dm0 K3)=true
    . simp only [h2,↓reduceIte,Bool.and_eq_true] at RI
      have BY0:=fw.Hed ((Bool.and_eq_true _ _).mp h2 |>.2)
      rcases Py h BY0 with ⟨h1,h2⟩ | h1 | h1 | h1 | h1 | h1 | ⟨h1,h2,h3,h4,h5,h6⟩
      . apply iha _ _ RI.1.1.1.1.1.1
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihb _ _ RI.1.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihc _ _ RI.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihd _ _ RI.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihe _ _ RI.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihf _ _ RI.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihg _ _ RI.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
    simp only [h2,Bool.false_eq_true,↓reduceIte] at RI
  | B8 op ta tb tc td te tf tg th iha ihb ihc ihd ihe ihf ihg ihh=>
    intro ctx AF6 RI
    unfold AhN at RI
    by_cases h0:((op==0) && B4y K3)=true
    . simp only [h0,↓reduceIte,Bool.and_eq_true] at RI
      obtain ⟨hGe,_⟩:=fw.Fr2 ((Bool.and_eq_true _ _).mp h0 |>.2)
      subst hGe
      rcases h.ucM with h1 | h1 | h1 | h1 | ⟨h1,h2⟩ | h1 | h1 | h1
      . apply iha _ _ RI.1.1.1.1.1.1.1;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihb _ _ RI.1.1.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihc _ _ RI.1.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihd _ _ RI.1.1.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihe _ _ RI.1.1.1.2
        exact AOh ⟨K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ AF6
      . apply ihf _ _ RI.1.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihg _ _ RI.1.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
      . apply ihh _ _ RI.2;exact ⟨K2 (by simp [NY,NX];omega),AF6⟩
    simp only [h0,Bool.false_eq_true,↓reduceIte] at RI
def CCf (K3:BNV) (Ln:List AAK):List (List AAK) ->List ALj ->Bool
  | [],[]=>true
  | r::rs,t::ts=>AhN K3 (AaZ r Ln) t && CCf K3 Ln rs ts
  | _,_=>false
def Dzc:AAK:=AID [(7,1),(2, -4),(3,4),(12, -8)]
def EsH (K7:Bool):List AAK:=match K7 with | true=>[RTQ] | false=>[]
def ImC (m:ALz):Int:=match m with | .g=> -8 | .f=> -9 | _=> -6
private theorem Kj {xs:List Int} {rs1 rs2:List AAK}
    (h1:Auf xs rs1) (h2:Auf xs rs2):Auf xs (rs1++rs2):=by
  induction rs1 with
  | nil=>exact h2
  | cons r rs ih=>exact ⟨h1.1,ih h1.2⟩
private theorem NL {k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M:Int} {K7:Bool}
    (L8:K7=true ->2*r -w+2*i -4*v -u<=sp):
    Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,sp,M] (EsH K7):=by
  cases K7
  . trivial
  . exact ⟨Atu (by have:=L8 rfl;simp [NY,NX];omega),trivial⟩
def FkY (m:ALz):List (List AAK):=
  match m with
  | .g=>[
      [FLd,FLc,Cmj,DUM,AXH 19 0],
      [BEr 1,BF3 1,AXH 19 (-4)],
      [BEr 2,BF3 2,AXH 19 (-8)],
      [BF3 3,AXH 19 (-12)],
      [BEr (-1),Buk 19 0 3,Dzc]
    ]
  | .f=>[
      [FLd,FLc,Cmj,DUM,AXH 19 0],
      [BF3 1,Buk 19 0 (-9)],
      [BEr (-1),Buk 19 0 11,Dzc]
    ]
  | _=>
    let s:=m.spec
    [
      [FLd,FLc,Cmj,DUM,AXH 19 0],
      [FLd,FLc,Cmj,DUM,E1n,AXH 19 s.zero],
      [BEr 1,BF3 1,AXH 19 s.one],
      [BEr 1,BF3 1,E1n,AXH 19 s.zero],
      [BF3 2,AXH 19 s.low],
      [BEr (-1),BF3 (-1),Eaa,AXH 19 s.minus,Dzc],
      [BEr (-1),BF3 (-1),E1n,AXH 19 s.zero,Dzc],
      [BEr (-2),Buk 19 s.low s.penalty,Dzc]
    ]
def Fkq (m:ALz):List (List AAK):=
  match m with
  | .g=>[
      [BEr 0,BF3 0,Buk 19 (-12) 3],
      [BEr (-1),Buk 19 (-12) 3,Iiz],
      [BEr (-1),Buk 19 (-12) 3,Ii0],
      [BEr 1,BF3 1,AXH 19 (-12),DUM],
      [BEr 1,BF3 1,AXH 19 (-12),Hgo],
      [BF3 2,BEr 4,Buk 19 (-15) 3],
      [BF3 5,BEr 6,AXH 19 (-4)],
      [BF3 7,AXH 19 (-12)]
    ]
  | .f=>[
      [BEr (-1),Buk 19 (-15) 11,Iiz],
      [BEr (-1),Buk 19 (-15) 11,Ii0],
      [BF3 0,AXH 19 (-15)]
    ]
  | _=>
    let s:=m.spec
    [
      [BEr 0,Buk 19 s.low s.penalty],
      [BF3 0,BEr 1,AXH 19 s.low],
      [BEr 2,BF3 2,Cmj,AXH 19 s.low],
      [BF3 3,AXH 19 s.low]
    ]
def Iav (m:ALz):List (List AAK):=
  let s:=m.spec
  [
    [B1e,B1d,FtX 1,AXH 19 s.BdK],
    [B1e,B1d,FtX 2,D3S,DUM,AXH 19 s.CDK],
    [B1e,B1d,FtX 3,D3S,MpB,AXH 19 s.Dbw],
    [B1e,B1d,LqF,LqG,AXH 19 s.Doh],
    [Hgo,HXY 19 s.ADd s.DQa]
  ]
def Iag (m:ALz):List (BNV × List AAK):=
  let s:=m.spec
  let k7:Int:=ImC m
  [
    (.main,[B1e,B1d,BEr 0,BF3 0,Cmj,Eaa,AXH 19 s.FKb]),
    (.main,[B1e,B1d,BEr 1,BF3 1,DUM,AXH 19 s.FKc]),
    (.main,[B1e,B1d,BEr 2,BF3 2,Cmj,AXH 19 s.FKd]),
    (.main,[B1e,B1d,BEr 3,BF3 3,AXH 19 s.FKe]),
    (.main,[B1e,B1d,BEr 4,BF3 4,Cmj,Eaa,AXH 19 s.FKf]),
    (.main,[B1e,B1d,BEr 5,BF3 5,DUM,AXH 19 s.FKg]),
    (.main,[B1e,B1d,BEr 6,BF3 6,Cmj,AXH 19 s.FKh]),
    (.main,[B1e,B1d,BEr 7,BF3 7,AXH 19 s.D29,AXH 19 k7]),
    (.main,[B1e,B1d,BF3 8,AXH 19 s.D29]),
    (.main2H,[Ham,Hal,Hgu,Hgt,AXH 19 s.ADd]),
    (.main3H,[Hao,Han,Haj,AXH 19 s.ADd]),
    (.main,[Hgp,Hgq,AXH 19 s.ADd])
  ]
def HR2 (Ln:List AAK):List (BNV × List AAK) ->List ALj ->Bool
  | [],[]=>true
  | (K3,r)::rs,t::ts=>AhN K3 (AaZ r Ln) t && HR2 Ln rs ts
  | _,_=>false
private def BNa (K6:Bool) (p T:Int):=if K6 then p+25*max (T-2) 0 else p
def Cca (K6:Bool):Int:=if K6 then 25 else 0
def EGe (K6:Bool) (P:Int):List AAK:=
  if K6 then Ii1::DZB P else DZB P
private theorem MM {k r e w a H G c b v i p T u z L xT yT yW yJ sp M P:Int} {K6:Bool}
    (h:uba k r e w a H G c b v i p T u z L xT) (OA:ubJ P H):
    Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,max (T-2) 0,sp,M]
      (EGe K6 P):=by
  cases K6
  ·exact M8 h OA
  ·exact ⟨K2 (by simp [NY,NX];omega),M8 h OA⟩
def EpX (m:ALz) (P:Int) (d:Ka) (S:Int) (K7:Bool)
    (tz tf tn tm:List ALj) (K6:Bool:=false):Bool:=
  let base:=EGe K6 P
  let P9:=EsH K7
  CCf .zero (BXB d false (Cca K6) 0 0 0::AaZ DZC base) (FkY m) tz &&
  CCf .X4  (BXB d true (Cca K6) 0 0 S::AaZ (P9++EGR) base) (Fkq m) tf &&
  CCf .Wu (BXB d true (Cca K6) 0 0 S::AaZ (P9++EGN) base) (Iav m) tn &&
  HR2 (BXB d true (Cca K6) 0 0 S::AaZ (P9++DY9) base) (Iag m) tm
private theorem N1 {K6:Bool} {k r e w a H c b v i p T u z L xT yT P:Int} {m:ALz} {d:Ka} {tz:List ALj}
    (BZW:m ≠ .even) (h:uba k r e w a H 0 c b v i p T u z L xT) (OA:ubJ P H) (hb0:H∣4*(k -r+w))
    (hz:Ccs k r e w v i) (cost:m.zero H (k -r+w) z L xT yT)
    (RI:CCf .zero (BXB d false (Cca K6) 0 0 0::AaZ DZC (EGe K6 P)) (FkY m) tz=true):
    0<=d.X7 k r e w a 0 c b v i (BNa K6 p T) T u z L xT yT 0:=by
  by_contra Aum
  have BDu:Bc4 [1,k,r,e,w,a,a -a % 2,H,0,c,b,v,i,p,T,u,z,L,xT,yT,0,0,max (T-2) 0,0,0]
      (BXB d false (Cca K6) 0 0 0):=by
    refine Atu ?_
    simp only [Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add] at Aum
    simp only [BXB,NY,NX,Bool.false_eq_true,↓reduceIte]
    cases K6<;>simp only [BNa,Cca,Bool.false_eq_true,↓reduceIte,zero_mul,mul_zero,add_zero] at Aum ⊢<;>linarith
  obtain ⟨n1,n2,n3,n4,n5,n6,_⟩:=h.noG hz
  have hhw:=hz.hw
  have hex:Auf [1,k,r,e,w,a,a -a % 2,H,0,c,b,v,i,p,T,u,z,L,xT,yT,0,0,max (T-2) 0,0,0] DZC:=by
    unfold DZC
    exact ⟨K2 (by simp [NY,NX]),
     K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
     K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
     K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
     K2 (by simp [NY,NX];omega),trivial⟩
  have ATm:Auf [1,k,r,e,w,a,a -a % 2,H,0,c,b,v,i,p,T,u,z,L,xT,yT,0,0,max (T-2) 0,0,0]
      (BXB d false (Cca K6) 0 0 0::AaZ DZC (EGe K6 P)):=
    ⟨BDu,AOh hex (MM h OA)⟩
  have fw:DZl k r e w a H 0 c b v i p T u z L xT yT 0 0 (max (T-2) 0) 0 0 .zero:=
    ⟨le_rfl,le_max_right _ _,le_rfl,(by intro h;cases h),fun _=>hb0,fun _=>⟨rfl,hz⟩,
     (by intro h;cases h),(by intro h;cases h),(by intro h;cases h),(by intro h;cases h),
     (by intro h;cases h),(by intro h;cases h)⟩
  have hzn:4*(k -r+w)<= -H ->H<=4*r -4*e+8*i:=by
    intro h4
    obtain ⟨qH,hqH⟩:=h.hd
    have hhp:=h.q.hp;have he0:=h.q.he.1;have hi0:=h.q.hi;have hv0:=h.q.hv.1
    omega
  cases m with
  | g=>
    rcases tz with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | _⟩⟩⟩⟩⟩<;>
      simp only [FkY,CCf,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
    obtain ⟨h0,h1,h2,h3,h4⟩:=RI
    change CRY H (k -r+w) L xT yT at cost
    rcases cost with ⟨c1,c2,c3,c4⟩ | ⟨c1,c2⟩ | ⟨c1,c2⟩ | ⟨c1,c2⟩ | ⟨c1,c2⟩
    . apply K5 h fw t0 _ _ h0
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . apply K5 h fw t1 _ _ h1
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . apply K5 h fw t2 _ _ h2
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . apply K5 h fw t3 _ _ h3
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . have:=hzn c1
      apply K5 h fw t4 _ _ h4
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
  | f=>
    rcases tz with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | _⟩⟩⟩<;>
      simp only [FkY,CCf,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
    obtain ⟨h0,h1,h2⟩:=RI
    change udL H (k -r+w) L xT yT at cost
    rcases cost with ⟨c1,c2,c3,c4⟩ | ⟨c1,c2⟩ | ⟨c1,c2⟩
    . apply K5 h fw t0 _ _ h0
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . apply K5 h fw t1 _ _ h1
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . have hH:=h.q.hH
      have hc1:4*(k -r+w)<= -H:=by rcases c1 with c1 | c1<;>omega
      have:=hzn hc1
      apply K5 h fw t2 _ _ h2
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
  | p=>
    rcases tz with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | _⟩⟩⟩⟩⟩⟩⟩⟩<;>
      simp only [FkY,CCf,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩:=RI
    change ube.MY.Zero ALz.p.spec H (k -r+w) z L xT yT at cost
    simp [ube.MY.Zero,ALz.spec] at cost
    rcases cost with ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3,c4,c5⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩
    . apply K5 h fw t0 _ _ h0
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . apply K5 h fw t1 _ _ h1
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . apply K5 h fw t2 _ _ h2
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . apply K5 h fw t3 _ _ h3
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . apply K5 h fw t4 _ _ h4
      exact AOh ⟨K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . have:=hzn (by omega)
      apply K5 h fw t5 _ _ h5
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . have:=hzn (by omega)
      apply K5 h fw t6 _ _ h6
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . have hH:=h.q.hH;have:=hzn (by omega)
      apply K5 h fw t7 _ _ h7
      exact AOh ⟨K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
  | a=>
    rcases tz with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | _⟩⟩⟩⟩⟩⟩⟩⟩<;>
      simp only [FkY,CCf,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩:=RI
    change ube.MY.Zero ALz.a.spec H (k -r+w) z L xT yT at cost
    simp [ube.MY.Zero,ALz.spec] at cost
    rcases cost with ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3,c4,c5⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩
    . apply K5 h fw t0 _ _ h0
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . apply K5 h fw t1 _ _ h1
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . apply K5 h fw t2 _ _ h2
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . apply K5 h fw t3 _ _ h3
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . apply K5 h fw t4 _ _ h4
      exact AOh ⟨K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . have:=hzn (by omega)
      apply K5 h fw t5 _ _ h5
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . have:=hzn (by omega)
      apply K5 h fw t6 _ _ h6
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . have hH:=h.q.hH;have:=hzn (by omega)
      apply K5 h fw t7 _ _ h7
      exact AOh ⟨K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
  | even=>exact (BZW rfl).elim
private theorem N7 {K6:Bool} {k r e w a H G c b v i p T u z L xT yT sp P S:Int}
    {m:ALz} {d:Ka} {K7:Bool} {tf:List ALj}
    (BZW:m ≠ .even)
    (DIh:0<=sp) (L8:K7=true ->2*r -w+2*i -4*v -u<=sp)
    (h:uba k r e w a H G c b v i p T u z L xT) (OA:ubJ P H) (hb0:H∣4*(k -r+w))
    (hg:H<=G) (ie:i+v<=e) (hw:w<=r)
    (hf:2*G -i<=r \/2*G+a<=w+r)
    (hp:4*(k -r+w)<=H \/(4*(k -r+w)=2*H/\ 0<=L) \/3*H<=4*(k -r+w))
    (cost:m.X4 H (k -r+w) G a k r w i xT yT)
    (RI:CCf .X4 (BXB d true (Cca K6) 0 0 S::AaZ (EsH K7++EGR) (EGe K6 P)) (Fkq m) tf=true):
    0<=d.X7 k r e w a G c b v i (BNa K6 p T) T u z L xT yT e+S*sp:=by
  by_contra Aum
  have BDu:Bc4 [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,0,0,max (T-2) 0,sp,0]
      (BXB d true (Cca K6) 0 0 S):=by
    refine Atu ?_
    simp only [Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add] at Aum
    simp only [BXB,NY,NX,↓reduceIte]
    cases K6<;>simp only [BNa,Cca,Bool.false_eq_true,↓reduceIte,zero_mul,mul_zero,add_zero] at Aum ⊢<;>linarith
  obtain ⟨ef,gr,her,lf⟩:=h.AOM hg hw hf
  have Nt:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,0,0,max (T-2) 0,sp,0] EGR:=by
    unfold EGR
    exact ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),trivial⟩
  have ATm:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,0,0,max (T-2) 0,sp,0]
      (BXB d true (Cca K6) 0 0 S::AaZ (EsH K7++EGR) (EGe K6 P)):=
    ⟨BDu,AOh (Kj (NL L8) Nt) (MM h OA)⟩
  have hH:=h.q.hH
  have fw:DZl k r e w a H G c b v i p T u z L xT yT 0 0 (max (T-2) 0) sp 0 .X4:=
    ⟨by omega,le_max_right _ _,DIh,(by intro h;cases h),fun _=>hb0,(by intro h;cases h),
     fun _=>hg,fun _=>⟨hf,hp⟩,(by intro h;cases h),(by intro h;cases h),
     (by intro h;cases h),(by intro h;cases h)⟩
  cases m with
  | g=>
    rcases tf with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | _⟩⟩⟩⟩⟩⟩⟩⟩<;>
      simp only [Fkq,CCf,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩:=RI
    obtain ⟨qf,ABc⟩:=cost
    change DoO H (k -r+w) yT at qf
    rcases qf with ⟨c1,c2⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩
    . rcases ubV hb0 (by omega) (-1) with hneg4 | hge0
      . rcases ABc.2 (by omega) with Sf | TI
        . apply K5 h fw t1 _ _ h1
          exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),trivial⟩ ATm
        . apply K5 h fw t2 _ _ h2
          exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),trivial⟩ ATm
      . apply K5 h fw t0 _ _ h0
        exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . rcases h.EMp hg ABc c1 with hx0 | h2hg
      . apply K5 h fw t3 _ _ h3
        exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ ATm
      . apply K5 h fw t4 _ _ h4
        exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . apply K5 h fw t5 _ _ h5
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . apply K5 h fw t6 _ _ h6
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . apply K5 h fw t7 _ _ h7
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ ATm
  | f=>
    rcases tf with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | _⟩⟩⟩<;>
      simp only [Fkq,CCf,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
    obtain ⟨h0,h1,h2⟩:=RI
    obtain ⟨qf,fx⟩:=cost
    change FHH H (k -r+w) yT at qf
    rcases qf with ⟨c1,c2⟩ | ⟨c1,c2⟩
    . rcases fx (by omega) with Sf | TI
      . apply K5 h fw t0 _ _ h0
        exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ ATm
      . apply K5 h fw t1 _ _ h1
        exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . apply K5 h fw t2 _ _ h2
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ ATm
  | p=>
    rcases tf with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | _⟩⟩⟩⟩<;>
      simp only [Fkq,CCf,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
    obtain ⟨h0,h1,h2,h3⟩:=RI
    change ALz.p.spec.low*H+ALz.p.spec.penalty*min 0 (4*(k -r+w))<=yT at cost
    have Bmh:=ucN cost hp
    simp [ALz.spec] at Bmh
    rcases Bmh with ⟨c1,c2⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩
    . apply K5 h fw t0 _ _ h0
      exact AOh ⟨K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . apply K5 h fw t1 _ _ h1
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . apply K5 h fw t2 _ _ h2
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . apply K5 h fw t3 _ _ h3
      exact AOh ⟨K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
  | a=>
    rcases tf with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | _⟩⟩⟩⟩<;>
      simp only [Fkq,CCf,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
    obtain ⟨h0,h1,h2,h3⟩:=RI
    change ALz.a.spec.low*H+ALz.a.spec.penalty*min 0 (4*(k -r+w))<=yT at cost
    have Bmh:=ucN cost hp
    simp [ALz.spec] at Bmh
    rcases Bmh with ⟨c1,c2⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩
    . apply K5 h fw t0 _ _ h0
      exact AOh ⟨K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . apply K5 h fw t1 _ _ h1
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . apply K5 h fw t2 _ _ h2
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
    . apply K5 h fw t3 _ _ h3
      exact AOh ⟨K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec];omega),trivial⟩ ATm
  | even=>exact (BZW rfl).elim
private theorem N0 {K6:Bool} {k r e w a H G c b v i p T u z L xT yT sp P S:Int}
    {m:ALz} {d:Ka} {K7:Bool} {tn:List ALj}
    (DIh:0<=sp) (L8:K7=true ->2*r -w+2*i -4*v -u<=sp)
    (h:uba k r e w a H G c b v i p T u z L xT) (OA:ubJ P H)
    (hg:H<=G) (ie:i+v<=e) (hk:k=r -w) (hs:3*w<=2*r+3*i -4*v)
    (hv:v=1 ->2<=r) (hL:0<=L) (hX: -H<=xT)
    (cost:BHH m.spec G H a r w i L xT yT)
    (RI:CCf .Wu (BXB d true (Cca K6) 0 0 S::AaZ (EsH K7++EGN) (EGe K6 P)) (Iav m) tn=true):
    0<=d.X7 k r e w a G c b v i (BNa K6 p T) T u z L xT yT e+S*sp:=by
  by_contra Aum
  rcases tn with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | _⟩⟩⟩⟩⟩<;>
    simp only [Iav,CCf,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
  obtain ⟨h0,h1,h2,h3,h4⟩:=RI
  obtain ⟨M,nu,lmu,xmu,nuq,ADd,eqn⟩:=cost
  have rv:2*v<=r:=h.GZS hv
  have hH:=h.q.hH
  have BDu:Bc4 [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,0,0,max (T-2) 0,sp,M]
      (BXB d true (Cca K6) 0 0 S):=by
    refine Atu ?_
    simp only [Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add] at Aum
    simp only [BXB,NY,NX,↓reduceIte]
    cases K6<;>simp only [BNa,Cca,Bool.false_eq_true,↓reduceIte,zero_mul,mul_zero,add_zero] at Aum ⊢<;>linarith
  have Nr:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,0,0,max (T-2) 0,sp,M] EGN:=by
    unfold EGN
    exact ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩
  have ATm:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,0,0,max (T-2) 0,sp,M]
      (BXB d true (Cca K6) 0 0 S::AaZ (EsH K7++EGN) (EGe K6 P)):=
    ⟨BDu,AOh (Kj (NL L8) Nr) (MM h OA)⟩
  have fw:DZl k r e w a H G c b v i p T u z L xT yT 0 0 (max (T-2) 0) sp M .Wu:=
    ⟨by omega,le_max_right _ _,DIh,(by intro h;cases h),(by intro h;cases h),(by intro h;cases h),
     fun _=>hg,(by intro h;cases h),fun _=>⟨nu,nuq⟩,(by intro h;cases h),
     (by intro h;cases h),(by intro h;cases h)⟩
  rcases h.step hg with hGH | h2HG
  . rcases eqn hGH with ⟨c1,c2⟩ | ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3⟩
    . apply K5 h fw t0 _ _ h0
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . apply K5 h fw t1 _ _ h1
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . apply K5 h fw t2 _ _ h2
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . apply K5 h fw t3 _ _ h3
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have hy:=ADd (by omega)
    apply K5 h fw t4 _ _ h4
    exact AOh ⟨K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];linarith),trivial⟩ ATm
private theorem Mx {K6:Bool} {k r e w a H G c b v i p T u z L xT yT sp P S:Int}
    {m:ALz} {d:Ka} {K7:Bool} {tm:List ALj}
    (DIh:0<=sp) (L8:K7=true ->2*r -w+2*i -4*v -u<=sp)
    (h:uba k r e w a H G c b v i p T u z L xT) (OA:ubJ P H) (hb0:H∣4*(k -r+w))
    (high:B1H k r e w a H G b v i) (cost:m.main H (k -r+w) G L xT yT)
    (RI:HR2 (BXB d true (Cca K6) 0 0 S::AaZ (EsH K7++DY9) (EGe K6 P)) (Iag m) tm=true):
    0<=d.X7 k r e w a G c b v i (BNa K6 p T) T u z L xT yT e+S*sp:=by
  by_contra Aum
  rcases tm with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | ⟨t8,_ | ⟨t9,_ | ⟨Sr,_ | ⟨Yk,_ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩<;>
    simp only [Iag,HR2,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,TD,Qr⟩:=RI
  have BDu:Bc4 [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,0,0,max (T-2) 0,sp,0]
      (BXB d true (Cca K6) 0 0 S):=by
    refine Atu ?_
    simp only [Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add] at Aum
    simp only [BXB,NY,NX,↓reduceIte]
    cases K6<;>simp only [BNa,Cca,Bool.false_eq_true,↓reduceIte,zero_mul,mul_zero,add_zero] at Aum ⊢<;>linarith
  have hg:=high.hi;have ie:=high.src;have hw:=high.hw
  have heq:=high.eq;have hw2:=high.w2;have hw5:=high.w5
  obtain ⟨lm,la,lb⟩:=h.AY9 high
  have Nn:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,0,0,max (T-2) 0,sp,0] DY9:=by
    unfold DY9
    exact ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩
  have ATm:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,0,0,max (T-2) 0,sp,0]
      (BXB d true (Cca K6) 0 0 S::AaZ (EsH K7++DY9) (EGe K6 P)):=
    ⟨BDu,AOh (Kj (NL L8) Nn) (MM h OA)⟩
  have hH:=h.q.hH
  obtain ⟨ADd,hb2,hb3,one,se⟩:=cost
  have K9:DZl k r e w a H G c b v i p T u z L xT yT 0 0 (max (T-2) 0) sp 0 .main:=
    ⟨by omega,le_max_right _ _,DIh,(by intro h;cases h),fun _=>hb0,(by intro h;cases h),
     fun _=>hg,(by intro h;cases h),(by intro h;cases h),fun _=>high,
     (by intro h;cases h),(by intro h;cases h)⟩
  rcases h.bucket hg with hGH | ⟨hG2,hcG⟩ | ⟨hG3,hc3⟩ | ⟨hG4,hc4⟩
  . rcases one hGH with ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3,_⟩ | ⟨c1,c2⟩
    . apply K5 h K9 t0 _ _ h0
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . apply K5 h K9 t1 _ _ h1
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . apply K5 h K9 t2 _ _ h2
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . apply K5 h K9 t3 _ _ h3
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . apply K5 h K9 t4 _ _ h4
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . apply K5 h K9 t5 _ _ h5
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . apply K5 h K9 t6 _ _ h6
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . rcases se hGH c1 with ⟨e7,y7⟩ | ge8
      . have hy7:ImC m*H<=yT:=by
          cases m<;>simpa [ImC] using y7
        apply K5 h K9 t7 _ _ h7
        exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
      . apply K5 h K9 t8 _ _ h8
        exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have hy:=ADd (by omega)
    have On:DZl k r e w a H G c b v i p T u z L xT yT 0 0 (max (T-2) 0) sp 0 .main2H:=
      ⟨by omega,le_max_right _ _,DIh,(by intro h;cases h),fun _=>hb0,(by intro h;cases h),
       fun _=>hg,(by intro h;cases h),(by intro h;cases h),fun _=>high,
       fun _=>hb2 hG2,(by intro h;cases h)⟩
    apply K5 h On t9 _ _ h9
    exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have hy:=ADd (by omega)
    have P5:DZl k r e w a H G c b v i p T u z L xT yT 0 0 (max (T-2) 0) sp 0 .main3H:=
      ⟨by omega,le_max_right _ _,DIh,(by intro h;cases h),fun _=>hb0,(by intro h;cases h),
       fun _=>hg,(by intro h;cases h),(by intro h;cases h),fun _=>high,
       (by intro h;cases h),fun _=>hb3 hG3⟩
    apply K5 h P5 Sr _ _ TD
    exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have hy:=ADd (by omega)
    apply K5 h K9 Yk _ _ Qr
    exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];linarith),trivial⟩ ATm
theorem OUQ (m:ALz) (P:Int) (d:Ka) (tz tf tn tm:List ALj)
    (BZW:m ≠ .even)
    (RI:EpX m P d 0 false tz tf tn tm=true):vG m P d:=by
  unfold EpX at RI
  simp only [Bool.and_eq_true] at RI
  refine ⟨?_,?_,?_,?_⟩
  . intro k r e w a H c b v i p T u z L xT yT h OA hb0 hz cost
    exact N1 (K6:=false) BZW h OA hb0 hz cost RI.1.1.1
  . intro k r e w a H G c b v i p T u z L xT yT h OA hb0 hg ie hw hf hp cost
    have res:=N7 (K6:=false) (K7:=false) BZW le_rfl (fun h=>by cases h) h OA hb0 hg ie hw hf hp cost RI.1.1.2
    simpa [BNa] using res
  . intro k r e w a H G c b v i p T u z L xT yT h OA hg ie hk hs hv hL hX cost
    have res:=N0 (K6:=false) (K7:=false) le_rfl (fun h=>by cases h) h OA hg ie hk hs hv hL hX cost RI.1.2
    simpa [BNa] using res
  . intro k r e w a H G c b v i p T u z L xT yT h OA hb0 high cost
    have res:=Mx (K6:=false) (K7:=false) le_rfl (fun h=>by cases h) h OA hb0 high cost RI.2
    simpa [BNa] using res
theorem ONk (m:ALz) (P:Int) (d:Ka) (u73:Int) (tz tf tn tm:List ALj)
    (BZW:m ≠ .even)
    (RI:EpX m P d u73 true tz tf tn tm=true):Aub m P d u73:=by
  unfold EpX at RI
  simp only [Bool.and_eq_true] at RI
  refine ⟨?_,?_,?_,?_⟩
  . intro k r e w a H c b v i p T u z L xT yT h OA hb0 hz cost
    exact N1 (K6:=false) BZW h OA hb0 hz cost RI.1.1.1
  . intro k r e w a H G c b v i p T u z L xT yT sp DIh L8 h OA hb0 hg ie hw hf hp cost
    exact N7 (K6:=false) (K7:=true) BZW DIh (fun _=>L8) h OA hb0 hg ie hw hf hp cost RI.1.1.2
  . intro k r e w a H G c b v i p T u z L xT yT sp DIh L8 h OA hg ie hk hs hv hL hX cost
    exact N0 (K6:=false) (K7:=true) DIh (fun _=>L8) h OA hg ie hk hs hv hL hX cost RI.1.2
  . intro k r e w a H G c b v i p T u z L xT yT sp DIh L8 h OA hb0 high cost
    exact Mx (K6:=false) (K7:=true) DIh (fun _=>L8) h OA hb0 high cost RI.2
theorem Cra (m:ALz) (P:Int) (d:Ka) (tz tf tn tm:List ALj)
    (BZW:m ≠ .even)
    (RI:EpX m P d 0 false tz tf tn tm true=true):CWY m P d:=by
  unfold EpX at RI
  simp only [Bool.and_eq_true] at RI
  refine ⟨?_,?_,?_,?_⟩
  . intro k r e w a H c b v i p T u z L xT yT h OA hb0 hz cost
    exact N1 (K6:=true) BZW h OA hb0 hz cost RI.1.1.1
  . intro k r e w a H G c b v i p T u z L xT yT h OA hb0 hg ie hw hf hp cost
    have res:=N7 (K6:=true) (K7:=false) BZW le_rfl (fun h=>by cases h) h OA hb0 hg ie hw hf hp cost RI.1.1.2
    simpa [BNa] using res
  . intro k r e w a H G c b v i p T u z L xT yT h OA hg ie hk hs hv hL hX cost
    have res:=N0 (K6:=true) (K7:=false) le_rfl (fun h=>by cases h) h OA hg ie hk hs hv hL hX cost RI.1.2
    simpa [BNa] using res
  . intro k r e w a H G c b v i p T u z L xT yT h OA hb0 high cost
    have res:=Mx (K6:=true) (K7:=false) le_rfl (fun h=>by cases h) h OA hb0 high cost RI.2
    simpa [BNa] using res
end Full24AndRules53
section MixJetAndUAos
open ProximityPrize.SubmissionBinaryLower.ube ProximityPrize.SubmissionBinaryLower.ube.MY
def JgM:AAK:=AID [(16,1)]
def Ime:AAK:=AID [(0,1),(16,1),(7, -1)]
def LYI:AAK:=AID [(0,1),(18,1),(7,1)]
def EH6 (K4:Bool):List AAK:=match K4 with | true=>[Ii1] | false=>[]
def Bx7 (K4:Bool):Int:=match K4 with | true=>25 | false=>0
def EH7 (b:Bool) (r:AAK):List AAK:=match b with | true=>[r] | false=>[]
private theorem MP {k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M:Int} {K4:Bool}
    (hmt:K4=true ->T -2<=mt):
    Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,sp,M] (EH6 K4):=by
  cases K4
  . trivial
  . exact ⟨Atu (by have:=hmt rfl;simp [NY,NX];omega),trivial⟩
private theorem LL {env:List Int} {b:Bool} {r:AAK} (h:b=true ->Bc4 env r):
    Auf env (EH7 b r):=by
  cases b
  . trivial
  . exact ⟨h rfl,trivial⟩
def FEl:FifthJet.Branch ->Bool | .d=>true | _=>false
def FlT:FifthJet.Branch ->Bool | .z=>true | _=>false
def FlC:FifthJet.ABt ->Bool | .WV=>true | _=>false
def Cw8 (s:Spec):Prop:=
  s.BdK<=s.CDK/\ s.CDK<=s.Dbw/\ s.Dbw<=s.Doh/\ 0<=s.DQa
private theorem Pn {s:Spec} {H t z L xT y:Int}
    (hH:16<=H) (hz:ube.MY.Zero s H t z L xT y):
    (t=0 ->z<H ->0<=y)/\
    (t=0 ->H<=z ->min 0 s.zero*H<=y)/\
    (4*t=H ->z<H ->s.one*H<=y)/\
    (4*t=H ->H<=z ->min s.one s.zero*H<=y)/\
    (2*H<=4*t ->s.low*H<=y)/\
    (4*t= -H ->z<H -> -H<=xT/\ s.minus*H<=y)/\
    (4*t= -H ->H<=z ->min s.minus s.zero*H<=y)/\
    (4*t= -H ->H<=z ->xT< -H ->s.zero*H<=y)/\
    (4*t<= -2*H ->s.low*H+s.penalty*(4*t)<=y):=by
  rcases hz with ⟨a,_,_,b⟩ | ⟨a,_,_,c,b⟩ | ⟨a,b⟩ | ⟨a,c,b⟩ | ⟨a,b⟩ | ⟨a,c,b⟩ | ⟨a,c,b⟩ | ⟨a,b⟩
  . refine ⟨fun _ _=>b,fun _ _=>by have:=min_le_left 0 s.zero;nlinarith,
      fun h _=>by omega,fun h _=>by omega,fun h=>by omega,
      fun h _=>by omega,fun h _=>by omega,fun h _ _=>by omega,fun h=>by omega⟩
  . refine ⟨fun _ h=>by omega,fun _ _=>by have:=min_le_right 0 s.zero;nlinarith,
      fun h _=>by omega,fun h _=>by omega,fun h=>by omega,
      fun h _=>by omega,fun h _=>by omega,fun h _ _=>by omega,fun h=>by omega⟩
  . refine ⟨fun h _=>by omega,fun h _=>by omega,
      fun _ _=>b,fun _ _=>by have:=min_le_left s.one s.zero;nlinarith,
      fun h=>by omega,fun h _=>by omega,fun h _=>by omega,fun h _ _=>by omega,fun h=>by omega⟩
  . refine ⟨fun h _=>by omega,fun h _=>by omega,
      fun _ h=>by omega,fun _ _=>by have:=min_le_right s.one s.zero;nlinarith,
      fun h=>by omega,fun h _=>by omega,fun h _=>by omega,fun h _ _=>by omega,fun h=>by omega⟩
  . refine ⟨fun h _=>by omega,fun h _=>by omega,
      fun h _=>by omega,fun h _=>by omega,
      fun _=>b,fun h _=>by omega,fun h _=>by omega,fun h _ _=>by omega,fun h=>by omega⟩
  . refine ⟨fun h _=>by omega,fun h _=>by omega,
      fun h _=>by omega,fun h _=>by omega,fun h=>by omega,
      fun _ _=>⟨c,b⟩,fun _ _=>by have:=min_le_left s.minus s.zero;nlinarith,
      fun _ _ h=>by omega,fun h=>by omega⟩
  . refine ⟨fun h _=>by omega,fun h _=>by omega,
      fun h _=>by omega,fun h _=>by omega,fun h=>by omega,
      fun _ h=>by omega,fun _ _=>by have:=min_le_right s.minus s.zero;nlinarith,
      fun _ _ _=>b,fun h=>by omega⟩
  . refine ⟨fun h _=>by omega,fun h _=>by omega,
      fun h _=>by omega,fun h _=>by omega,fun h=>by omega,
      fun h _=>by omega,fun h _=>by omega,fun h _ _=>by omega,fun _=>b⟩
private theorem N9 {s:Spec} {H L xT y M U:Int}
    (hH:0<H) (hm:Cw8 s) (hU:U<=M)
    (eqn:(M<=H/\ s.BdK*H<=y) \/
           (M<=2*H/\ 2*H<=L/\ 0<=xT/\ s.CDK*H<=y) \/
           (M<=3*H/\ 2*H<=L/\ H<=xT/\ s.Dbw*H<=y) \/
           (4*H<=L/\ 3*H<=xT/\ s.Doh*H<=y)):
    (U<=H ->s.BdK*H<=y)/\
    (H<U ->U<=2*H ->2*H<=L/\ 0<=xT/\ s.CDK*H<=y)/\
    (2*H<U ->U<=3*H ->2*H<=L/\ H<=xT/\ s.Dbw*H<=y)/\
    (3*H<U ->4*H<=L/\ 3*H<=xT/\ s.Doh*H<=y):=by
  obtain ⟨UJ,h23,h34,_⟩:=hm
  rcases eqn with ⟨c1,c2⟩ | ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3⟩
  . exact ⟨fun _=>c2,fun h _=>by omega,fun h _=>by omega,fun h=>by omega⟩
  . exact ⟨fun _=>by nlinarith,fun _ _=>⟨c2,c3,c4⟩,fun h _=>by omega,fun h=>by omega⟩
  . exact ⟨fun _=>by nlinarith,fun _ _=>⟨c2,by omega,by nlinarith⟩,
           fun _ _=>⟨c2,c3,c4⟩,fun h=>by omega⟩
  . exact ⟨fun _=>by nlinarith,fun _ _=>⟨by omega,by omega,by nlinarith⟩,
           fun _ _=>⟨by omega,by omega,by nlinarith⟩,fun _=>⟨c1,c2,c3⟩⟩
private theorem Pe {s:Spec} {H t L xT y:Int}
    (hH:16<=H) (hm:Main s H t L xT y):
    (4*t=0 ->s.FKb*H<=y)/\
    (4*t=H ->s.FKc*H<=y)/\
    (4*t=2*H ->s.FKd*H<=y)/\
    (4*t=3*H ->s.FKe*H<=y)/\
    (4*t=4*H ->s.FKf*H<=y)/\
    (4*t=5*H ->s.FKg*H<=y)/\
    (4*t=6*H ->s.FKh*H<=y/\ s.skip=false)/\
    (7*H<=4*t ->s.D29*H<=y):=by
  rcases hm with ⟨a,_,_,b⟩ | ⟨a,_,b⟩ | ⟨a,_,b⟩ | ⟨a,b⟩ | ⟨a,_,_,b⟩ | ⟨a,_,b⟩ | ⟨a,_,b,sk⟩ | ⟨a,b⟩
  . exact ⟨fun _=>b,fun h=>by omega,fun h=>by omega,fun h=>by omega,
           fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega⟩
  . exact ⟨fun h=>by omega,fun _=>b,fun h=>by omega,fun h=>by omega,
           fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega⟩
  . exact ⟨fun h=>by omega,fun h=>by omega,fun _=>b,fun h=>by omega,
           fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega⟩
  . exact ⟨fun h=>by omega,fun h=>by omega,fun h=>by omega,fun _=>b,
           fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega⟩
  . exact ⟨fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega,
           fun _=>b,fun h=>by omega,fun h=>by omega,fun h=>by omega⟩
  . exact ⟨fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega,
           fun h=>by omega,fun _=>b,fun h=>by omega,fun h=>by omega⟩
  . exact ⟨fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega,
           fun h=>by omega,fun h=>by omega,fun _=>⟨b,sk⟩,fun h=>by omega⟩
  . exact ⟨fun h=>by omega,fun h=>by omega,fun h=>by omega,fun h=>by omega,
           fun h=>by omega,fun h=>by omega,fun h=>by omega,fun _=>b⟩
def IaC (sW sJ:Spec) (L5 LC LP:Bool):List (List AAK):=
  let zlt:AAK:=if L5 then JgM else Ime
  let d1:=EH7 (L5 && LC) (AXH 21 2)
  let d2:=EH7 (L5 && LC) (AXH 21 4)
  let p2:=EH7 (L5 && LP) (AXH 20 (-4))
  [
    [FLd,FLc,Cmj,DUM,AXH 19 0,zlt,AXH 20 0,AXH 21 0],
    [FLd,FLc,Cmj,DUM,AXH 19 0,E1n,AXH 20 (min 0 sW.zero),AXH 21 (min 0 sJ.zero)],
    [BEr 1,BF3 1,AXH 19 (-4),zlt,AXH 20 sW.one,AXH 21 sJ.one],
    [BEr 1,BF3 1,AXH 19 (-4),E1n,AXH 20 (min sW.one sW.zero),AXH 21 (min sJ.one sJ.zero)],
    [BEr 2,BF3 2,AXH 19 (-8),AXH 20 sW.low,AXH 21 sJ.low],
    [BF3 3,AXH 19 (-12),AXH 20 sW.low,AXH 21 sJ.low],
    [BEr (-1),BF3 (-1),Buk 19 0 3,Dzc,zlt,Eaa,AXH 20 sW.minus,AXH 21 sJ.minus]++d1,
    [BEr (-1),BF3 (-1),Buk 19 0 3,Dzc,E1n,Eaa,AXH 20 (min sW.minus sW.zero),AXH 21 (min sJ.minus sJ.zero)],
    [BEr (-1),BF3 (-1),Buk 19 0 3,Dzc,E1n,LYI,AXH 20 sW.zero,AXH 21 sJ.zero],
    [BEr (-2),BF3 (-2),Buk 19 0 3,Dzc,zlt,Buk 20 sW.low sW.penalty,Buk 21 sJ.low sJ.penalty]++p2++d2,
    [BEr (-2),BF3 (-2),Buk 19 0 3,Dzc,E1n,Buk 20 sW.low sW.penalty,Buk 21 sJ.low sJ.penalty],
    [BEr (-3),Buk 19 0 3,Dzc,Buk 20 sW.low sW.penalty,Buk 21 sJ.low sJ.penalty]
  ]
def Iaf (sW sJ:Spec):List (List AAK):=[
  [BEr 0,BF3 0,Buk 19 (-12) 3,Buk 20 sW.low sW.penalty,AXH 21 sJ.low],
  [BEr (-1),Buk 19 (-12) 3,Iiz,Buk 20 sW.low sW.penalty,AXH 21 sJ.low],
  [BEr (-1),Buk 19 (-12) 3,Ii0,Buk 20 sW.low sW.penalty,AXH 21 sJ.low],
  [BEr 1,BF3 1,AXH 19 (-12),DUM,AXH 20 sW.low,AXH 21 sJ.low],
  [BEr 1,BF3 1,AXH 19 (-12),Hgo,AXH 20 sW.low,AXH 21 sJ.low],
  [BF3 2,BEr 4,Buk 19 (-15) 3,AXH 20 sW.low,AXH 21 sJ.low],
  [BF3 5,BEr 6,AXH 19 (-4),AXH 20 sW.low,AXH 21 sJ.low],
  [BF3 7,AXH 19 (-12),AXH 20 sW.low,AXH 21 sJ.low]
]
def IaB (sW sJ:Spec) (K8:Bool):List (List AAK):=
  let jl:=EH7 K8 D3S
  let T2:=EH7 K8 IyW
  [
    [B1e,B1d,FtX 1,AXH 19 (-5),AXH 20 sW.BdK,AXH 21 sJ.BdK]++jl,
    [B1e,B1d,FtX 2,D3S,DUM,AXH 19 2,AXH 20 sW.CDK,AXH 21 sJ.CDK]++jl,
    [B1e,B1d,FtX 3,D3S,MpB,AXH 19 9,AXH 20 sW.Dbw,AXH 21 sJ.Dbw]++jl,
    [B1e,B1d,LqF,LqG,AXH 19 9,AXH 20 sW.Doh,AXH 21 sJ.Doh]++jl++T2,
    [Hgo,HXY 19 (-3) 3,HXY 20 sW.ADd sW.DQa,HXY 21 sJ.ADd sJ.DQa]
  ]
def HRj (Ln:List AAK):List (BNV × List AAK × Bool) ->List ALj ->Bool
  | [],[]=>true
  | (K3,r,sk)::rs,t::ts=>
    (if sk then true else AhN K3 (AaZ r Ln) t) && HRj Ln rs ts
  | _,_=>false
def IZw (sW sJ:Spec) (K8 Lg K4:Bool):List (BNV × List AAK × Bool):=
  let fM:=if K4 then BNV.mainMt else BNV.main
  let f2:=if K4 then BNV.main2HMt else BNV.main2H
  let f3:=if K4 then BNV.main3HMt else BNV.main3H
  let jl:=EH7 K8 D3S
  let p3:=EH7 Lg (AXH 20 (-3))
  let T7:=sW.skip || sJ.skip
  [
    (fM,[B1e,B1d,BEr 0,BF3 0,Cmj,Eaa,AXH 19 (-12),AXH 20 sW.FKb,AXH 21 sJ.FKb]++jl,false),
    (fM,[B1e,B1d,BEr 1,BF3 1,DUM,AXH 19 (-12),AXH 20 sW.FKc,AXH 21 sJ.FKc],false),
    (fM,[B1e,B1d,BEr 2,BF3 2,Cmj,AXH 19 (-9),AXH 20 sW.FKd,AXH 21 sJ.FKd]++jl,false),
    (fM,[B1e,B1d,BEr 3,BF3 3,AXH 19 (-6),AXH 20 sW.FKe,AXH 21 sJ.FKe]++p3,false),
    (fM,[B1e,B1d,BEr 4,BF3 4,Cmj,Eaa,AXH 19 (-3),AXH 20 sW.FKf,AXH 21 sJ.FKf]++jl,false),
    (fM,[B1e,B1d,BEr 5,BF3 5,DUM,AXH 19 0,AXH 20 sW.FKg,AXH 21 sJ.FKg],false),
    (fM,[B1e,B1d,BEr 6,BF3 6,Cmj,AXH 19 (-4),AXH 20 sW.FKh,AXH 21 sJ.FKh]++jl,T7),
    (fM,[B1e,B1d,BEr 7,BF3 7,AXH 19 (-12),AXH 19 (-8),AXH 20 sW.D29,AXH 21 sJ.D29],false),
    (fM,[B1e,B1d,BF3 8,AXH 19 (-12),AXH 20 sW.D29,AXH 21 sJ.D29],false),
    (f2,[Ham,Hal,Hgu,Hgt,AXH 19 (-3),AXH 20 sW.ADd,AXH 21 sJ.ADd],false),
    (f3,[Hao,Han,Haj,AXH 19 (-3),AXH 20 sW.ADd,AXH 21 sJ.ADd],false),
    (fM,[Hgp,Hgq,AXH 19 (-3),AXH 20 sW.ADd,AXH 21 sJ.ADd],false)
  ]
def EVm (sW sJ:Spec) (L5 LC LP K8 K4:Bool)
    (P:Int) (d:Ka) (C E:Int) (tz tf tn tm:List ALj):Bool:=
  let base:=DZB P
  let Mp:=EH6 K4
  let pm:=Bx7 K4
  let fZ:=if K4 then BNV.zeroMt else BNV.zero
  let fF:=if K4 then BNV.farMt else BNV.X4
  let fN:=if K4 then BNV.nearMt else BNV.Wu
  CCf fZ (BXB d false pm C E 0::AaZ (Mp++DZC) base) (IaC sW sJ L5 LC LP) tz &&
  CCf fF (BXB d true  pm C E 0::AaZ (Mp++EGR) base)  (Iaf sW sJ) tf &&
  CCf fN (BXB d true  pm C E 0::AaZ (Mp++EGN) base) (IaB sW sJ K8) tn &&
  HRj (BXB d true  pm C E 0::AaZ (Mp++DY9) base) (IZw sW sJ K8 (L5 && LP && LC) K4) tm
private theorem N6 {k r e w a H c b v i p T u z L xT yT yW yJ P C E:Int} {d:Ka}
    {sW sJ:Spec} {L5 LC LP K4:Bool} {tz:List ALj}
    (h:uba k r e w a H 0 c b v i p T u z L xT) (OA:ubJ P H) (hb0:H∣4*(k -r+w))
    (hz:Ccs k r e w v i) (cost:ALz.g.zero H (k -r+w) z L xT yT)
    (mix:ube.MY.Zero sW H (k -r+w) z L xT yW) (oI:ube.MY.Zero sJ H (k -r+w) z L xT yJ)
    (Rd:L5=true ->H∣z)
    (hd1:(L5 && LC)=true ->z=0 ->4*(k -r+w)= -H ->2*H<=yJ)
    (hd2:(L5 && LC)=true ->z=0 ->4*(k -r+w)= -2*H ->4*H<=yJ)
    (hp2:(L5 && LP)=true ->z=0 ->4*(k -r+w)= -2*H -> -4*H<=yW)
    (RI:CCf (if K4 then BNV.zeroMt else BNV.zero)
      (BXB d false (Bx7 K4) C E 0::AaZ (EH6 K4++DZC) (DZB P))
      (IaC sW sJ L5 LC LP) tz=true):
    0<=d.X7 k r e w a 0 c b v i (p+Bx7 K4*max (T -2) 0) T u z L xT yT 0+C*yW+E*yJ:=by
  by_contra Aum
  rcases tz with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | ⟨t8,_ | ⟨t9,_ | ⟨Sr,_ | ⟨Yk,_ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩<;>
    simp only [IaC,CCf,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,TD,Qr⟩:=RI
  set mt:Int:=max (T -2) 0
  have D7K:0<=mt:=le_max_right _ _
  have M5:T -2<=mt:=le_max_left _ _
  have BDu:Bc4 [1,k,r,e,w,a,a -a % 2,H,0,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0]
      (BXB d false (Bx7 K4) C E 0):=by
    refine Atu ?_
    simp only [Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add] at Aum
    simp only [BXB,NY,NX,Bool.false_eq_true,↓reduceIte]
    linarith
  obtain ⟨n1,n2,n3,n4,n5,n6,_⟩:=h.noG hz
  have hhw:=hz.hw
  have hex:Auf [1,k,r,e,w,a,a -a % 2,H,0,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0] DZC:=by
    unfold DZC
    exact ⟨K2 (by simp [NY,NX]),
     K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
     K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
     K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
     K2 (by simp [NY,NX];omega),trivial⟩
  have ATm:Auf [1,k,r,e,w,a,a -a % 2,H,0,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0]
      (BXB d false (Bx7 K4) C E 0::AaZ (EH6 K4++DZC) (DZB P)):=
    ⟨BDu,AOh (Kj (MP (fun _=>M5)) hex) (M8 h OA)⟩
  have fw:DZl k r e w a H 0 c b v i p T u z L xT yT yW yJ mt 0 0 (if K4 then BNV.zeroMt else BNV.zero):=
    ⟨le_rfl,D7K,le_rfl,(fun _=>rfl),(fun _=>hb0),(fun _=>⟨rfl,hz⟩),
     (by cases K4<;>simp [B4y]),(by cases K4<;>simp [EHO]),
     (by cases K4<;>simp [Dm1]),(by cases K4<;>simp [Dm0]),
     (by cases K4<;>simp [Eri]),(by cases K4<;>simp [Erj])⟩
  have hH:=h.q.hH;have hz0:=h.cz
  have hzn:4*(k -r+w)<= -H ->H<=4*r -4*e+8*i:=by
    intro h4;obtain ⟨qH,hqH⟩:=h.hd
    have hhp:=h.q.hp;have he0:=h.q.he.1;have hi0:=h.q.hi;have hv0:=h.q.hv.1;omega
  have Mc:z<H ->L5=true ->z=0:=by
    intro hlt hu;obtain ⟨qz,hqz⟩:=Rd hu;have:qz=0:=by nlinarith
    rw [hqz,this,mul_zero]
  have MT:z<H ->
      Bc4 [1,k,r,e,w,a,a -a % 2,H,0,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0]
        (if L5 then JgM else Ime):=by
    intro hlt
    by_cases hu:L5=true
    . rw [if_pos hu];have:=Mc hlt hu;exact Atu (by simp [JgM,NY,NX];omega)
    . rw [if_neg hu];exact Atu (by simp [Ime,NY,NX];omega)
  obtain ⟨w0,w0z,w1,w1z,w2p,wm1,wm1z,wm1x,wm2⟩:=Pn hH mix
  obtain ⟨j0,j0z,j1,j1z,j2p,jm1,jm1z,jm1x,jm2⟩:=Pn hH oI
  change CRY H (k -r+w) L xT yT at cost
  rcases cost with ⟨c1,c2,c3,c4⟩ | ⟨c1,c2⟩ | ⟨c1,c2⟩ | ⟨c1,c2⟩ | ⟨c1,c2⟩
  . by_cases hzh:z<H
    . have:=w0 c1 hzh;have:=j0 c1 hzh
      apply K5 h fw t0 _ _ h0
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),MT hzh,
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩ ATm
    . have LI:H<=z:=by omega
      have:=w0z c1 LI;have:=j0z c1 LI
      apply K5 h fw t1 _ _ h1
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . by_cases hzh:z<H
    . have:=w1 c1 hzh;have:=j1 c1 hzh
      apply K5 h fw t2 _ _ h2
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),MT hzh,
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . have LI:H<=z:=by omega
      have:=w1z c1 LI;have:=j1z c1 LI
      apply K5 h fw t3 _ _ h3
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have:=w2p (by omega);have:=j2p (by omega)
    apply K5 h fw t4 _ _ h4
    exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have:=w2p (by omega);have:=j2p (by omega)
    apply K5 h fw t5 _ _ h5
    exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have T9:=hzn c1
    obtain ⟨qt,hqt⟩:=hb0
    have Qv:qt= -1 \/qt= -2 \/qt<= -3:=by
      have:qt<= -1:=by nlinarith
      omega
    rcases Qv with rfl | rfl | hq3
    . have Lw:4*(k -r+w)= -H:=by linarith
      by_cases hzh:z<H
      . obtain ⟨hx,P8⟩:=wm1 Lw hzh
        obtain ⟨_,P7⟩:=jm1 Lw hzh
        apply K5 h fw t6 _ _ h6
        refine AOh (Kj ?_ (LL fun hu=>?_)) ATm
        . exact ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            MT hzh,K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩
        . have hzE:z=0:=Mc hzh (Bool.and_eq_true_iff.mp hu).1
          have:=hd1 hu hzE Lw
          exact K2 (by simp [NY,NX];omega)
      . have LI:H<=z:=by omega
        by_cases hx: -H<=xT
        . have:=wm1z Lw LI;have:=jm1z Lw LI
          apply K5 h fw t7 _ _ h7
          exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
        . have Q6:xT< -H:=by omega
          have:=wm1x Lw LI Q6;have:=jm1x Lw LI Q6
          apply K5 h fw t8 _ _ h8
          exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),Atu (by simp [LYI,NY,NX];omega),
            K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . have Q1:4*(k -r+w)= -2*H:=by linarith
      have:=wm2 (by omega);have:=jm2 (by omega)
      by_cases hzh:z<H
      . apply K5 h fw t9 _ _ h9
        refine AOh (Kj (Kj ?_ (LL fun hu=>?_)) (LL fun hu=>?_)) ATm
        . exact ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            MT hzh,
            K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩
        . have hzE:z=0:=Mc hzh (Bool.and_eq_true_iff.mp hu).1
          have:=hp2 hu hzE Q1
          exact K2 (by simp [NY,NX];omega)
        . have hzE:z=0:=Mc hzh (Bool.and_eq_true_iff.mp hu).1
          have:=hd2 hu hzE Q1
          exact K2 (by simp [NY,NX];omega)
      . have LI:H<=z:=by omega
        apply K5 h fw Sr _ _ TD
        exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . have TH:4*(k -r+w)<= -3*H:=by nlinarith
      have:=wm2 (by omega);have:=jm2 (by omega)
      apply K5 h fw Yk _ _ Qr
      exact AOh ⟨K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
private theorem N8 {k r e w a H G c b v i p T u z L xT yT yW yJ P C E:Int} {d:Ka}
    {sW sJ:Spec} {K4:Bool} {tf:List ALj}
    (h:uba k r e w a H G c b v i p T u z L xT) (OA:ubJ P H) (hb0:H∣4*(k -r+w))
    (hg:H<=G) (ie:i+v<=e) (hw:w<=r)
    (hf:2*G -i<=r \/2*G+a<=w+r)
    (hp:4*(k -r+w)<=H \/(4*(k -r+w)=2*H/\ 0<=L) \/3*H<=4*(k -r+w))
    (cost:ALz.g.X4 H (k -r+w) G a k r w i xT yT)
    (mix:sW.low*H+sW.penalty*min 0 (4*(k -r+w))<=yW)
    (oI:sJ.low*H<=yJ)
    (RI:CCf (if K4 then BNV.farMt else BNV.X4)
      (BXB d true (Bx7 K4) C E 0::AaZ (EH6 K4++EGR) (DZB P))
      (Iaf sW sJ) tf=true):
    0<=d.X7 k r e w a G c b v i (p+Bx7 K4*max (T -2) 0) T u z L xT yT e+C*yW+E*yJ:=by
  by_contra Aum
  rcases tf with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | _⟩⟩⟩⟩⟩⟩⟩⟩<;>
    simp only [Iaf,CCf,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩:=RI
  set mt:Int:=max (T -2) 0
  have D7K:0<=mt:=le_max_right _ _
  have M5:T -2<=mt:=le_max_left _ _
  have BDu:Bc4 [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0]
      (BXB d true (Bx7 K4) C E 0):=by
    refine Atu ?_
    simp only [Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add] at Aum
    simp only [BXB,NY,NX,↓reduceIte]
    linarith
  obtain ⟨ef,gr,her,lf⟩:=h.AOM hg hw hf
  have Nt:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0] EGR:=by
    unfold EGR
    exact ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),trivial⟩
  have ATm:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0]
      (BXB d true (Bx7 K4) C E 0::AaZ (EH6 K4++EGR) (DZB P)):=
    ⟨BDu,AOh (Kj (MP (fun _=>M5)) Nt) (M8 h OA)⟩
  have hH:=h.q.hH
  have fw:DZl k r e w a H G c b v i p T u z L xT yT yW yJ mt 0 0 (if K4 then BNV.farMt else BNV.X4):=
    ⟨by omega,D7K,le_rfl,(fun _=>rfl),(fun _=>hb0),(by cases K4<;>simp [B4y]),
     (fun _=>hg),(fun _=>⟨hf,hp⟩),(by cases K4<;>simp [Dm1]),
     (by cases K4<;>simp [Dm0]),(by cases K4<;>simp [Eri]),(by cases K4<;>simp [Erj])⟩
  have RK:4*(k -r+w)<=0 ->sW.low*H+sW.penalty*(4*(k -r+w))<=yW:=by
    intro hle;rw [min_eq_right hle] at mix;exact mix
  have Md:0<=4*(k -r+w) ->sW.low*H<=yW:=by
    intro hge;rw [min_eq_left hge,mul_zero,add_zero] at mix;exact mix
  obtain ⟨qf,ABc⟩:=cost
  change DoO H (k -r+w) yT at qf
  rcases qf with ⟨c1,c2⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩
  . have hmw:=RK c1
    rcases ubV hb0 (by omega) (-1) with hneg4 | hge0
    . rcases ABc.2 (by omega) with Sf | TI
      . apply K5 h fw t1 _ _ h1
        exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
      . apply K5 h fw t2 _ _ h2
        exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . apply K5 h fw t0 _ _ h0
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have hmw:=Md (by omega)
    rcases h.EMp hg ABc c1 with hx0 | h2hg
    . apply K5 h fw t3 _ _ h3
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . apply K5 h fw t4 _ _ h4
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have hmw:=Md (by omega)
    apply K5 h fw t5 _ _ h5
    exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have hmw:=Md (by omega)
    apply K5 h fw t6 _ _ h6
    exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have hmw:=Md (by omega)
    apply K5 h fw t7 _ _ h7
    exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
private theorem N5 {k r e w a H G c b v i p T u z L xT yT yW yJ P C E:Int} {d:Ka}
    {sW sJ:Spec} {K8 K4:Bool} {tn:List ALj}
    (Ls:Cw8 sW) (Lq:Cw8 sJ)
    (h:uba k r e w a H G c b v i p T u z L xT) (OA:ubJ P H)
    (hg:H<=G) (ie:i+v<=e) (hk:k=r -w) (hs:3*w<=2*r+3*i -4*v)
    (hv:v=1 ->2<=r) (hL:0<=L) (hX: -H<=xT)
    (cost:BHH ALz.g.spec G H a r w i L xT yT)
    (mix:BHH sW G H a r w i L xT yW)
    (oI:BHH sJ G H a r w i L xT yJ)
    (hjl:K8=true ->G=H ->(0<=L ->2*H<=L)/\ (4*H<=L ->6*H<=L))
    (RI:CCf (if K4 then BNV.nearMt else BNV.Wu)
      (BXB d true (Bx7 K4) C E 0::AaZ (EH6 K4++EGN) (DZB P))
      (IaB sW sJ K8) tn=true):
    0<=d.X7 k r e w a G c b v i (p+Bx7 K4*max (T -2) 0) T u z L xT yT e+C*yW+E*yJ:=by
  by_contra Aum
  rcases tn with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | _⟩⟩⟩⟩⟩<;>
    simp only [IaB,CCf,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
  obtain ⟨h0,h1,h2,h3,h4⟩:=RI
  set mt:Int:=max (T -2) 0
  have D7K:0<=mt:=le_max_right _ _
  have M5:T -2<=mt:=le_max_left _ _
  obtain ⟨M1,nu1,lmu1,xmu1,nuq1,rest1,eqn1⟩:=cost
  obtain ⟨M2,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M3,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=oI
  set U:Int:=min M1 (min M2 M3)
  have Sm:U<=M1:=min_le_left _ _
  have Sn:U<=M2:=le_trans (min_le_right _ _) (min_le_left _ _)
  have Sq:U<=M3:=le_trans (min_le_right _ _) (min_le_right _ _)
  have T4:4*(a+2*G -w -r)<=U \/4*G -2*(r+i)<=U:=by
    by_cases hle:4*(a+2*G -w -r)<=4*G -2*(r+i)
    . left;have:4*(a+2*G -w -r)<=M1:=by rcases nu1 with h | h<;>omega
      have:4*(a+2*G -w -r)<=M2:=by rcases nu2 with h | h<;>omega
      have:4*(a+2*G -w -r)<=M3:=by rcases nu3 with h | h<;>omega
      exact le_min ‹_› (le_min ‹_› ‹_›)
    . right;have:4*G -2*(r+i)<=M1:=by rcases nu1 with h | h<;>omega
      have:4*G -2*(r+i)<=M2:=by rcases nu2 with h | h<;>omega
      have:4*G -2*(r+i)<=M3:=by rcases nu3 with h | h<;>omega
      exact le_min ‹_› (le_min ‹_› ‹_›)
  have S3:4*G -H<U ->4*G<=L/\ 4*G<=U:=by
    intro hlt
    have ⟨qL,q1⟩:=nuq1 (by omega)
    have ⟨_,q2⟩:=nuq2 (by omega)
    have ⟨_,q3⟩:=nuq3 (by omega)
    exact ⟨qL,le_min q1 (le_min q2 q3)⟩
  have rv:2*v<=r:=h.GZS hv
  have hH:=h.q.hH
  have BDu:Bc4 [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,U]
      (BXB d true (Bx7 K4) C E 0):=by
    refine Atu ?_
    simp only [Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add] at Aum
    simp only [BXB,NY,NX,↓reduceIte]
    linarith
  have Nr:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,U] EGN:=by
    unfold EGN
    exact ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩
  have ATm:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,U]
      (BXB d true (Bx7 K4) C E 0::AaZ (EH6 K4++EGN) (DZB P)):=
    ⟨BDu,AOh (Kj (MP (fun _=>M5)) Nr) (M8 h OA)⟩
  have fw:DZl k r e w a H G c b v i p T u z L xT yT yW yJ mt 0 U (if K4 then BNV.nearMt else BNV.Wu):=
    ⟨by omega,D7K,le_rfl,(fun _=>rfl),(by cases K4<;>simp [HUa,Dm1]),
     (by cases K4<;>simp [B4y]),(fun _=>hg),(by cases K4<;>simp [EHO]),
     (fun _=>⟨T4,S3⟩),(by cases K4<;>simp [Dm0]),
     (by cases K4<;>simp [Eri]),(by cases K4<;>simp [Erj])⟩
  rcases h.step hg with hGH | h2HG
  . have SW:Cw8 ALz.g.spec:=by simp [Cw8,ALz.spec,ubL]
    obtain ⟨g1,g2,g3,g4⟩:=N9 (by omega) SW Sm (eqn1 hGH)
    obtain ⟨w1,w2,w3,w4⟩:=N9 (by omega) Ls Sn (eqn2 hGH)
    obtain ⟨j1,j2,j3,j4⟩:=N9 (by omega) Lq Sq (eqn3 hGH)
    have L9:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,U] (EH7 K8 D3S):=
      LL fun hu=>Atu (by have:=(hjl hu hGH).1 hL;simp [NY,NX];omega)
    by_cases q1:U<=H
    . have:=g1 q1;have:=w1 q1;have:=j1 q1
      apply K5 h fw t0 _ _ h0
      exact AOh (Kj ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ L9) ATm
    . by_cases q2:U<=2*H
      . obtain ⟨l2,x2,y2⟩:=g2 (by omega) q2
        have ⟨_,_,wy2⟩:=w2 (by omega) q2
        have ⟨_,_,jy2⟩:=j2 (by omega) q2
        apply K5 h fw t1 _ _ h1
        exact AOh (Kj ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
          K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ L9) ATm
      . by_cases q3:U<=3*H
        . obtain ⟨l3,x3,y3⟩:=g3 (by omega) q3
          have ⟨_,_,wy3⟩:=w3 (by omega) q3
          have ⟨_,_,jy3⟩:=j3 (by omega) q3
          apply K5 h fw t2 _ _ h2
          exact AOh (Kj ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
            K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ L9) ATm
        . obtain ⟨l4,x4,y4⟩:=g4 (by omega)
          have ⟨_,_,wy4⟩:=w4 (by omega)
          have ⟨_,_,jy4⟩:=j4 (by omega)
          have Rt:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,U] (EH7 K8 IyW):=
            LL fun hu=>Atu (by have:=(hjl hu hGH).2 l4;simp [IyW,NY,NX];omega)
          apply K5 h fw t3 _ _ h3
          exact AOh (Kj (Kj ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
            Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
            K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ L9) Rt) ATm
  . have UA:G ≠ H:=by omega
    have yr1:=rest1 UA;have Te:=rest2 UA;have Tf:=rest3 UA
    have TT:=Ls.2.2.2;have TR:=Lq.2.2.2
    have hy1: -3*H+3*U<=yT:=by simp [ALz.spec,ubL] at yr1;nlinarith
    have hy2:sW.ADd*H+sW.DQa*U<=yW:=by nlinarith
    have hy3:sJ.ADd*H+sJ.DQa*U<=yJ:=by nlinarith
    apply K5 h fw t4 _ _ h4
    exact AOh ⟨K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];linarith),
      K2 (by simp [NY,NX];linarith),
      K2 (by simp [NY,NX];linarith),trivial⟩ ATm
private theorem N4 {k r e w a H G c b v i p T u z L xT yT yW yJ P C E:Int} {d:Ka}
    {sW sJ:Spec} {K8 Lg K4:Bool} {tm:List ALj}
    (h:uba k r e w a H G c b v i p T u z L xT) (OA:ubJ P H) (hb0:H∣4*(k -r+w))
    (high:B1H k r e w a H G b v i) (cost:ALz.g.main H (k -r+w) G L xT yT)
    (O0:2*H<=G ->sW.ADd*H<=yW) (Rf:G=H ->Main sW H (k -r+w) L xT yW)
    (Nz:2*H<=G ->sJ.ADd*H<=yJ) (Re:G=H ->Main sJ H (k -r+w) L xT yJ)
    (hjl:K8=true ->G=H ->0<=L ->2*H<=L)
    (hp3:Lg=true ->G=H ->4*(k -r+w)=3*H -> -3*H<=yW)
    (RI:HRj
      (BXB d true (Bx7 K4) C E 0::AaZ (EH6 K4++DY9) (DZB P))
      (IZw sW sJ K8 Lg K4) tm=true):
    0<=d.X7 k r e w a G c b v i (p+Bx7 K4*max (T -2) 0) T u z L xT yT e+C*yW+E*yJ:=by
  by_contra Aum
  rcases tm with _ | ⟨t0,_ | ⟨t1,_ | ⟨t2,_ | ⟨t3,_ | ⟨t4,_ | ⟨t5,_ | ⟨t6,_ | ⟨t7,_ | ⟨t8,_ | ⟨t9,_ | ⟨Sr,_ | ⟨Yk,_ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩<;>
    simp only [IZw,HRj,Bool.and_true,Bool.and_false,Bool.and_eq_true,Bool.false_eq_true] at RI<;>try contradiction
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,TD,Qr⟩:=RI
  set mt:Int:=max (T -2) 0
  have D7K:0<=mt:=le_max_right _ _
  have M5:T -2<=mt:=le_max_left _ _
  have BDu:Bc4 [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0]
      (BXB d true (Bx7 K4) C E 0):=by
    refine Atu ?_
    simp only [Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add] at Aum
    simp only [BXB,NY,NX,↓reduceIte]
    linarith
  have hg:=high.hi;have ie:=high.src;have hw:=high.hw
  have heq:=high.eq;have hw2:=high.w2;have hw5:=high.w5
  obtain ⟨lm,la,lb⟩:=h.AY9 high
  have Nn:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0] DY9:=by
    unfold DY9
    exact ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),trivial⟩
  have ATm:Auf [1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0]
      (BXB d true (Bx7 K4) C E 0::AaZ (EH6 K4++DY9) (DZB P)):=
    ⟨BDu,AOh (Kj (MP (fun _=>M5)) Nn) (M8 h OA)⟩
  have hH:=h.q.hH
  obtain ⟨ADd,hb2,hb3,one,se⟩:=cost
  have K9:DZl k r e w a H G c b v i p T u z L xT yT yW yJ mt 0 0 (if K4 then BNV.mainMt else BNV.main):=
    ⟨by omega,D7K,le_rfl,(fun _=>rfl),(fun _=>hb0),(by cases K4<;>simp [B4y]),
     (fun _=>hg),(by cases K4<;>simp [EHO]),(by cases K4<;>simp [Dm1]),
     (fun _=>high),(by cases K4<;>simp [Eri]),(by cases K4<;>simp [Erj])⟩
  rcases h.bucket hg with hGH | ⟨hG2,hcG⟩ | ⟨hG3,hc3⟩ | ⟨hG4,hc4⟩
  . obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩:=Pe hH (Rf hGH)
    obtain ⟨j0,j1,j2,j3,j4,j5,j6,j7⟩:=Pe hH (Re hGH)
    rcases one hGH with ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3,_⟩ | ⟨c1,c2⟩
    . have:=w0 (by omega);have:=j0 (by omega)
      have L9:=LL (b:=K8) (r:=D3S) (env:=[1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0])
        (fun hu=>Atu (by have:=hjl hu hGH c2;simp [NY,NX];omega))
      apply K5 h K9 t0 _ _ h0
      exact AOh (Kj ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ L9) ATm
    . have:=w1 (by omega);have:=j1 (by omega)
      apply K5 h K9 t1 _ _ h1
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),
        Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . have:=w2 (by omega);have:=j2 (by omega)
      have L9:=LL (b:=K8) (r:=D3S) (env:=[1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0])
        (fun hu=>Atu (by have:=hjl hu hGH c2;simp [NY,NX];omega))
      apply K5 h K9 t2 _ _ h2
      exact AOh (Kj ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),
        Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ L9) ATm
    . have:=w3 (by omega);have:=j3 (by omega)
      have Rv:=LL (b:=Lg) (r:=AXH 20 (-3)) (env:=[1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0])
        (fun hu=>Atu (by have:=hp3 hu hGH (by omega);simp [NY,NX];omega))
      apply K5 h K9 t3 _ _ h3
      exact AOh (Kj ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ Rv) ATm
    . have:=w4 (by omega);have:=j4 (by omega)
      have L9:=LL (b:=K8) (r:=D3S) (env:=[1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0])
        (fun hu=>Atu (by have:=hjl hu hGH c2;simp [NY,NX];omega))
      apply K5 h K9 t4 _ _ h4
      exact AOh (Kj ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ L9) ATm
    . have:=w5 (by omega);have:=j5 (by omega)
      apply K5 h K9 t5 _ _ h5
      exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),
        Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
    . obtain ⟨wy6,skW⟩:=w6 (by omega)
      obtain ⟨jy6,skJ⟩:=j6 (by omega)
      have S0:(sW.skip || sJ.skip)=false:=by rw [skW,skJ];rfl
      rw [if_neg (by rw [S0];decide)] at h6
      have L9:=LL (b:=K8) (r:=D3S) (env:=[1,k,r,e,w,a,a -a % 2,H,G,c,b,v,i,p,T,u,z,L,xT,yT,yW,yJ,mt,0,0])
        (fun hu=>Atu (by have:=hjl hu hGH c2;simp [NY,NX];omega))
      apply K5 h K9 t6 _ _ h6
      exact AOh (Kj ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
        K2 (by simp [NY,NX];omega),
        Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
        K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ L9) ATm
    . have:=w7 c1;have:=j7 c1
      rcases se hGH c1 with ⟨e7,y7⟩ | ge8
      . apply K5 h K9 t7 _ _ h7
        exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
          Atu (by simp [NY,NX] at*;linarith),
          K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
      . apply K5 h K9 t8 _ _ h8
        exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
          K2 (by simp [NY,NX];omega),
          Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
          K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have hy:=ADd (by omega);have P8:=O0 (by omega);have P7:=Nz (by omega)
    have On:DZl k r e w a H G c b v i p T u z L xT yT yW yJ mt 0 0 (if K4 then BNV.main2HMt else BNV.main2H):=
      ⟨by omega,D7K,le_rfl,(fun _=>rfl),(fun _=>hb0),(by cases K4<;>simp [B4y]),
       (fun _=>hg),(by cases K4<;>simp [EHO]),(by cases K4<;>simp [Dm1]),
       (fun _=>high),(fun _=>hb2 hG2),(by cases K4<;>simp [Erj])⟩
    apply K5 h On t9 _ _ h9
    exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
      K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have hy:=ADd (by omega);have P8:=O0 (by omega);have P7:=Nz (by omega)
    have P5:DZl k r e w a H G c b v i p T u z L xT yT yW yJ mt 0 0 (if K4 then BNV.main3HMt else BNV.main3H):=
      ⟨by omega,D7K,le_rfl,(fun _=>rfl),(fun _=>hb0),(by cases K4<;>simp [B4y]),
       (fun _=>hg),(by cases K4<;>simp [EHO]),(by cases K4<;>simp [Dm1]),
       (fun _=>high),(by cases K4<;>simp [Eri]),(fun _=>hb3 hG3)⟩
    apply K5 h P5 Sr _ _ TD
    exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      K2 (by simp [NY,NX];omega),
      Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
      K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
  . have hy:=ADd (by omega);have P8:=O0 (by omega);have P7:=Nz (by omega)
    apply K5 h K9 Yk _ _ Qr
    exact AOh ⟨K2 (by simp [NY,NX];omega),K2 (by simp [NY,NX];omega),
      Atu (by simp [NY,NX,ALz.spec,ubL] at*;omega),
      K2 (by simp [NY,NX];linarith),K2 (by simp [NY,NX];linarith),trivial⟩ ATm
theorem OKu (sel:FifthJet.ABt) (P:Int) (d:Ka) (C:Int)
    (tz tf tn tm:List ALj)
    (RI:EVm (ubq sel) ujE false false false false false P d C 0 tz tf tn tm=true):
    ANP sel P d C:=by
  unfold EVm at RI
  simp only [Bool.and_eq_true] at RI
  have Ls:Cw8 (ubq sel):=by cases sel<;>simp [Cw8,ubq,Cxp,DPf,C6M]
  have Lq:Cw8 ujE:=by simp [Cw8,ujE]
  refine ⟨?_,?_,?_,?_⟩
  . intro k r e w a H c b v i p T u z L xT yT yW h OA hb0 hz cost mix
    have Sz:ube.MY.Zero ujE H (k -r+w) z L xT 0:=by
      rcases mix with ⟨a,b,c,_⟩|⟨a,b,c,d,_⟩|⟨a,_⟩|⟨a,d,_⟩|⟨a,_⟩|⟨a,c,_⟩|⟨a,d,_⟩|⟨a,_⟩
      . exact .inl ⟨a,b,c,le_rfl⟩
      . exact .inr (.inl ⟨a,b,c,d,by simp [ujE]⟩)
      . exact .inr (.inr (.inl ⟨a,by simp [ujE]⟩))
      . exact .inr (.inr (.inr (.inl ⟨a,d,by simp [ujE]⟩)))
      . exact .inr (.inr (.inr (.inr (.inl ⟨a,by simp [ujE]⟩))))
      . exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,c,by simp [ujE]⟩)))))
      . exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,d,by simp [ujE]⟩))))))
      . exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a,by simp [ujE]⟩))))))
    have res:=N6 (L5:=false) (LC:=false) (LP:=false) (K4:=false)
      h OA hb0 hz cost mix Sz (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h) RI.1.1.1
    simpa [Bx7] using res
  . intro k r e w a H G c b v i p T u z L xT yT yW h OA hb0 hg ie hw hf hp cost mix
    have res:=N8 (K4:=false) (sJ:=ujE) (yJ:=0)
      h OA hb0 hg ie hw hf hp cost mix (by simp [ujE]) RI.1.1.2
    simpa [Bx7] using res
  . intro k r e w a H G c b v i p T u z L xT yT yW h OA hg ie hk hs hv hL hX cost mix
    have Su:BHH ujE G H a r w i L xT 0:=by
      obtain ⟨M,nu,lmu,xmu,nuq,_,eqn⟩:=cost
      refine ⟨M,nu,lmu,xmu,nuq,fun _=>by simp [ujE],fun hGH=>?_⟩
      rcases eqn hGH with ⟨a,_⟩|⟨a,b,c,_⟩|⟨a,b,c,_⟩|⟨a,b,_⟩
      . exact .inl ⟨a,by simp [ujE]⟩
      . exact .inr (.inl ⟨a,b,c,by simp [ujE]⟩)
      . exact .inr (.inr (.inl ⟨a,b,c,by simp [ujE]⟩))
      . exact .inr (.inr (.inr ⟨a,b,by simp [ujE]⟩))
    have res:=N5 (K8:=false) (K4:=false) Ls Lq
      h OA hg ie hk hs hv hL hX cost mix Su (fun h=>by cases h) RI.1.2
    simpa [Bx7] using res
  . intro k r e w a H G c b v i p T u z L xT yT yW h OA hb0 high cost Bmp Dbt _
    have hmj:G=H ->Main ujE H (k -r+w) L xT 0:=fun hGH=>by
      rcases cost.2.2.2.1 hGH with ⟨a,b,c,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,_⟩|⟨a,b,c,_⟩|⟨a,b,_⟩|⟨a,b,_,_⟩|⟨a,_⟩
      . exact .inl ⟨a,b,c,by simp [ujE]⟩
      . exact .inr (.inl ⟨a,b,by simp [ujE]⟩)
      . exact .inr (.inr (.inl ⟨a,b,by simp [ujE]⟩))
      . exact .inr (.inr (.inr (.inl ⟨a,by simp [ujE]⟩)))
      . exact .inr (.inr (.inr (.inr (.inl ⟨a,b,c,by simp [ujE]⟩))))
      . exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,by simp [ujE]⟩)))))
      . exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,by simp [ujE],rfl⟩))))))
      . exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a,by simp [ujE]⟩))))))
    have res:=N4 (K8:=false) (Lg:=false) (K4:=false)
      h OA hb0 high cost Bmp Dbt (fun _=>by simp [ujE]) hmj (fun h=>by cases h) (fun h=>by cases h) RI.2
    simpa [Bx7] using res
theorem ONP (mode:FifthJet.Branch) (sel:FifthJet.ABt) (P:Int) (d:Ka) (C E:Int)
    (tz tf tn tm:List ALj)
    (RI:EVm (ubq sel) (urn mode) true (FEl mode) (FlC sel) (FlT mode) true P d C E tz tf tn tm=true):
    ARb mode sel P d C E:=by
  unfold EVm at RI
  simp only [Bool.and_eq_true] at RI
  have Ls:Cw8 (ubq sel):=by cases sel<;>simp [Cw8,ubq,Cxp,DPf,C6M]
  have Lq:Cw8 (urn mode):=by cases mode<;>simp [Cw8,urn,FJz,Etj,ujE]
  refine ⟨?_,?_,?_,?_⟩
  . intro k r e w a H c b v i p T u z L xT yT yW yJ h OA hb0 hz cost mix oI hay hdiv hpsi2
    have res:=N6 (L5:=true) (LC:=FEl mode) (LP:=FlC sel) (K4:=true)
      h OA hb0 hz cost mix oI (fun _=>hdiv)
      (fun hu hz0 h4=>by cases mode<;>simp [FEl] at hu;exact (hay rfl hz0).1 h4)
      (fun hu hz0 h4=>by cases mode<;>simp [FEl] at hu;exact (hay rfl hz0).2 h4)
      (fun hu hz0 h4=>by cases sel<;>simp [FlC] at hu;exact hpsi2 rfl hz0 h4)
      RI.1.1.1
    simpa [Bx7] using res
  . intro k r e w a H G c b v i p T u z L xT yT yW yJ h OA hb0 hg ie hw hf hp cost mix oI
    have res:=N8 (K4:=true) h OA hb0 hg ie hw hf hp cost mix oI RI.1.1.2
    simpa [Bx7] using res
  . intro k r e w a H G c b v i p T u z L xT yT yW yJ h OA hg ie hk hs hv hL hX cost mix oI FV0
    have res:=N5 (K8:=FlT mode) (K4:=true) Ls Lq
      h OA hg ie hk hs hv hL hX cost mix oI
      (fun hu hGH=>by cases mode<;>simp [FlT] at hu;exact FV0 rfl hGH)
      RI.1.2
    simpa [Bx7] using res
  . intro k r e w a H G c b v i p T u z L xT yT yW yJ h OA hb0 high cost Bmp Dbt jr jm FV0 ex3
    have res:=N4 (K8:=FlT mode) (Lg:=true && FlC sel && FEl mode) (K4:=true)
      h OA hb0 high cost Bmp Dbt jr jm
      (fun hu hGH hL=>by cases mode<;>simp [FlT] at hu;exact (FV0 rfl hGH).1 hL)
      (fun hu hGH h4=>by cases sel<;>cases mode<;>simp [FlC,FEl] at hu;exact ex3 rfl rfl hGH h4)
      RI.2
    simpa [Bx7] using res
theorem Okb (sel:FifthJet.ABt) (P:Int) (d:Ka) (C E:Int)
    (tz tf tn tm:List ALj)
    (RI:EVm (ubq sel) urj false false false false false P d C E tz tf tn tm=true):
    Ctv sel P d C E:=by
  unfold EVm at RI
  simp only [Bool.and_eq_true] at RI
  have Ls:Cw8 (ubq sel):=by cases sel<;>simp [Cw8,ubq,Cxp,DPf,C6M]
  have Lq:Cw8 urj:=by simp [Cw8,urj]
  refine ⟨?_,?_,?_,?_⟩
  . intro k r e w a H c b v i p T u z L xT yT yW yJ h OA hb0 hz cost mix oI _
    have res:=N6 (L5:=false) (LC:=false) (LP:=false) (K4:=false)
      h OA hb0 hz cost mix oI (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h) RI.1.1.1
    simpa [Bx7] using res
  . intro k r e w a H G c b v i p T u z L xT yT yW yJ h OA hb0 hg ie hw hf hp cost mix oI
    have res:=N8 (K4:=false) h OA hb0 hg ie hw hf hp cost mix oI RI.1.1.2
    simpa [Bx7] using res
  . intro k r e w a H G c b v i p T u z L xT yT yW yJ h OA hg ie hk hs hv hL hX cost mix oI _
    have res:=N5 (K8:=false) (K4:=false) Ls Lq
      h OA hg ie hk hs hv hL hX cost mix oI (fun h=>by cases h) RI.1.2
    simpa [Bx7] using res
  . intro k r e w a H G c b v i p T u z L xT yT yW yJ h OA hb0 high cost Bmp Dbt jr jm _
    have res:=N4 (K8:=false) (Lg:=false) (K4:=false)
      h OA hb0 high cost Bmp Dbt jr jm (fun h=>by cases h) (fun h=>by cases h) RI.2
    simpa [Bx7] using res
theorem evC {P:Int} {d:Ka} (tz ts tm:ALj)
    (RI:Fj7 P d tz ts tm=true):ALa P d:=
  OKR P d tz ts tm RI
theorem rC {m:ALz} {P:Int} {d:Ka} (tz tf tn tm:List ALj)
    (RI:(m != .even) && EpX m P d 0 false tz tf tn tm=true):vG m P d:=by
  simp only [Bool.and_eq_true,bne_iff_ne] at RI
  exact OUQ m P d tz tf tn tm RI.1 RI.2
theorem spC {m:ALz} {P:Int} {d:Ka} {u73:Int} (tz tf tn tm:List ALj)
    (RI:(m != .even) && EpX m P d u73 true tz tf tn tm=true):Aub m P d u73:=by
  simp only [Bool.and_eq_true,bne_iff_ne] at RI
  exact ONk m P d u73 tz tf tn tm RI.1 RI.2
theorem mC {sel:FifthJet.ABt} {P:Int} {d:Ka} {C:Int} (tz tf tn tm:List ALj)
    (RI:EVm (ubq sel) ujE false false false false false P d C 0 tz tf tn tm=true):ANP sel P d C:=
  OKu sel P d C tz tf tn tm RI
theorem jC {mode:FifthJet.Branch} {sel:FifthJet.ABt} {P:Int} {d:Ka} {C E:Int} (tz tf tn tm:List ALj)
    (RI:EVm (ubq sel) (urn mode) true (FEl mode) (FlC sel) (FlT mode) true P d C E tz tf tn tm=true):ARb mode sel P d C E:=
  ONP mode sel P d C E tz tf tn tm RI
theorem aC {sel:FifthJet.ABt} {P:Int} {d:Ka} {C E:Int} (tz tf tn tm:List ALj)
    (RI:EVm (ubq sel) urj false false false false false P d C E tz tf tn tm=true):Ctv sel P d C E:=
  Okb sel P d C E tz tf tn tm RI
end MixJetAndUAos
end ProximityPrize.SubmissionBinaryLower.ZCert76
end ZCert76Sec
section ProofsUDBG
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
open ProximityPrize.SubmissionBinaryLower.ZCert76
open ProximityPrize.SubmissionBinaryLower.ZCert76.ALj
set_option maxHeartbeats 16000000
private def z0:=P 0x1631471aa2059
private def z1:=P 0x163a95210158e0cc28988103
private def z2:=L 0x803600880810054071000801
private def z3:=L 0x803600840810054061000801
private def z4:=Q 0x2d4d502eb81c40e 0x58cc404010242477266c4c7d2a893884b
private def z5:=P 0x1db99b131f4ac65448213888022a12ce
private def z6:=Q 0x2d4d502eb81c40e 0x58cc404010242477266c597d2a893884b
private def z7:=P 0x1db99b165f4ac65448213888022a12ce
private def z8:=P 0x1633243c2838a40e31004619
theorem SgI:vG .g 128 ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩:=
 rC [(P 0x4c4884b254ba062141605),z1,z1,(P 0x16329420e154e04c189680c2),(P 0x5baa54e784922c318414c18988103)] [(B2 44 0 (Q 0xae3e967b744404 0x2c652a73c45042987131eea00) (Q 0x4e6fa6b2e845404 0x58ca544004138b30e263de)),(Q 0x4e6fa6b2e845403 0x58aa50211c410130625bdd),(Q 0xae3e967b744403 0x2c55287384484098312dee202),(B2 44 0 (Q 0xae3e967b744405 0x2c752c74045841987135ef200) (B2 30 70 (Q 0x7c338e7f3845406 0x1d1989139f029740e20460042) (B4 0 (Q 0x400c62d2e81dc4 0x1652993a42082d4c68a0f8100268) (Q 0x4e6fa6b2e84540a 0x383322292cc7c8a6c42846) (Q 0x4e6fa6b2e845409 0x38331e28acb7c6a6842045) (Q 0x4e6fa6b2e845408 0x1c098d141653e253290441844)))),(Q 0xae3e967b744404 0x2c652a73d0188908130a263dd),(B3 3 0 (P 0x39e1001) (Q 0xae3e967b744406 0x2c852e7444604198b109efa0b) (Q 0xae3e967b744404 0x2c652a73c45040987131eea09)),(Q 0xae3e967b744403 0x2c55287384484198512dee208),(Q 0x8005f35489b5c0 0x1cd983129623db52622103846)] [(B2 45 0 (Q 0x70104988a0ed200 0x1639c340422c854c489cf894c85a) (P 0x1d3c07312272c77c2a65010802141685)),(B2 45 0 (Q 0x11f1f2a4720407 0xe1c4498cb25f229b11a4310005c) (P 0x1d5c0731a222c97c6a6d010802181707)),(B2 45 0 (P 0xc0731a282c97c8a6c4690c4001707) (P 0x1d5c0731a2822a100b35f1a9b2181707)),(Q 0x176c329405 0xe14c47c029165a994009a08505a),(B2 45 0 (P 0x58a2248460038330a253e052e1603) (P 0x2c53a280444e00985131efa972101603))] [z2,z3,(Q 0xd07728a3751006 0xea4c5888a690088929610967be2),(B2 30 57 (P 0x3a931628a9a4042008584359ef8c6) (B4 1 (Q 0x47f447055811408 0xb294e1d5408174a888598f14df2b80) (P 0xea4c68a4f8964a9b4049a8a00812161147) (B2 31 0 (P 0x30050ad) (B2 30 58 (P 0x1da99715df3aa041050c40111092b84c) (Q 0xc0084988991d609 0x1672a03b220030ccb8ae555f4a11))) (Q 0x1010802 0xc6cec08d0be818a78da))),(Q 0x47f447055811407 0x164a9b3aa8042e15010531a223e3),(B2 30 44 (P 0x98c7562929b404200860435a0f907) (B4 2 (Q 0x47f447055811409 0xb2d4e9d6408178a9085991151f3380) (B2 30 45 (B2 2 0 (P 0x6030c3b0814a108121e17c6) (Q 0x47f44705581140a 0x3016629e3ae8142f95310d3262abe7)) (Q 0xb0b722c1750409 0x1320eb454596a74400452a4f990726c)) (P 0x2651d88acb34a0be853e8153708421e120b) (P 0x3b05046d88420411d4))),(B4 2 (Q 0x13938df25819808 0xb28eaa0211d31e233807c6a7135845) (B2 33 0 (B5 0 (Q 0x13938df2581980a 0xb08eba04121326243807caa7936847) (Q 0x13938df2580cc0c 0x5887650314519c20665c4a7cea8137849) (Q 0x13938df2581980c 0xb10eca0618224a65c4a7cea8137849) (B2 30 43 z4 z5) (B2 30 43 z4 z5)) (Q 0x13938df2580cc0f 0x5827710494212b33a26bea5469c86884c)) (B2 30 42 (P 0x1d999512440213224b45f429f4dc120b) (P 0xec4ca892b34a13e853e8153708021e120b)) (Q 0x2711d1c613c2baa42 0x3ae810a088e5a034a64c487caa7936847)),(B4 2 (Q 0x13938df25819808 0xb28eaa0211d31e29b807c6a7135845) (B2 33 0 (B5 0 (Q 0x13938df2581980a 0xb08eba041213262ab807caa7936847) (Q 0x13938df2580cc0c 0x5887650314519c20665c577cea8137849) (Q 0x13938df2581980c 0xb10eca0618224a65c577cea8137849) (B2 30 43 z6 z7) (B2 30 43 z6 z7)) (Q 0x13938df2580cc0f 0x5827710494212b33a2d3ea5469c86884c)) (B2 30 42 (P 0x1d999515840213224b45f429f4dc120b) (P 0xec4ca8acb34a13e853e8153708021e120b)) (Q 0x2711d1c613c2baa42 0x3ae810a088e5a034a64c557caa7936847)),(Q 0x13938df25819804 0x1631d240022a61c4f7c0a6133842),(B3 4 0 (Q 0x47f447055811406 0xb214d1d440416ca788098b145f1244) (Q 0x47f447055811408 0xb294e1d6408174a888098f109f2246) (Q 0x13938df25819806 0x1641d440223262c517c4a6922040)),(B3 5 0 (Q 0x47f447055811405 0xb1d4c9d3404168a7080989141f0a43) (Q 0x801858f2b03dc1 0xb294e1d611c17663c422a2f9506a46) (Q 0x3460db411c44011626ae9edc0 0x14c9d3116169f0a012c531228243)),(Q 0xeeaf85588803 0x21964a973a29042c14c41130a273df)] (by decide+kernel)
theorem SgJ:vG .g 256 ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩:=
 rC [(Q 0x1f40348405 0x138b254b90a08331221206),(P 0x38563a95210158e0cc28988103),(Q 0x1f40348403 0xa158ea54e790808330a26204),(Q 0x1f40348402 0x9958ca50e710708130625a03),(Q 0x40f8df44e2521810091bab06f602 0x39e31843a9509530626204)] [(B2 44 0 (Q 0x207c6fa27844c04 0x2d252a108e7cc3898f75000ca) (Q 0x2743ff5be844c04 0x16929539e34445042987130af200)),(Q 0x2743ff5be844c03 0x168a9439c3404484098312caea02),(Q 0x207c6fa27844c03 0x2d1528738204c1896f71010c9),(B2 44 0 (Q 0xc00d35137aedc1 0x1d098713569bde52c80065857) (Q 0x5011214b80ba600 0x169a963a0818af85710330e268d2)),(Q 0xc00d35137aedc0 0x73e6144c5a4f754aa034c834444856),(B2 33 0 (Q 0x207c6fa27844c04 0xb014a9cf1a222820cc3898f7504a64) (B2 44 0 (Q 0x207c6fa27844c0c 0x2c153a75c24ccb8a8f95000d2) (B3 3 0 (P 0x3b0100a) (Q 0x2743ff5be844c0f 0x1622a03b43704a84199d108b4a03) (Q 0x2743ff5be844c0d 0x16129e3b036849840999154b3a01)))),(Q 0xc00535137aedc1 0x73a6144b5a2f714a0d011282131855),(Q 0xcba179e170c802 0xb41499cd0a8200644c1894f6d03a62)] [(B2 45 0 (Q 0x14111214b80ba600 0x74f01ae1404588454c489ca646a85a) (P 0x1d3c07312272e15328084010a1aa1685)),(B2 45 0 (P 0xeae0398d11171a9b2c8234862001ae1707) (P 0x1d5c0731a222e35368084010c1ae1707)),(B2 45 0 (P 0xeae0398d14171a9b2c8234862001ae1707) (P 0xeae0398d1411508059af8d4d90c1ae1707)),(B2 45 0 (P 0xb88ea2012c623085e0098b13d4d2691ac16c6) (B2 33 0 (P 0xeacc6888b00468e07cea6d0126a2181707) (B2 30 0 (P 0xdf100b095) (P 0xeecce898b05f5aa34149c84a914180190f)))),(B2 45 0 (P 0x16a1d140258044908c0130a252971a61603) (P 0x16a1d1402227004c2898f7d4b9081a61603))] [z2,z3,(Q 0x648998b5750806 0x2256629a3a810a62c447c4804a58cf),(B2 33 0 (Q 0x4852e02e9811406 0xb014d1d44043582d94f10731628be2) (B2 30 115 (P 0x1dc4145106f080226118b) (Q 0xc008498db57a60b 0xb05511db1a020031ccd8b2fa8aba13))),(Q 0x4852e02e9811407 0x171a9b3aa8046b85c2a020a63444),(B2 33 0 (B4 2 (Q 0x4852e02e9811409 0x584a74eba041b2178a9085991151f2b80) (B2 30 89 (P 0x18d1d74085046c88021c1785) (Q 0xcafdd266710409 0xb094e9d6408178428c02a53222a3e4)) (Q 0x7050945140b 0xb114f9d940c50448047995159f40d4) (Q 0x202c414 0x765031411b624181047)) (B2 30 89 (P 0x1dd4145106f880228118b) (P 0x1338ee45a582fad51a094e450c68880226130f))),(B2 33 0 (B4 2 (Q 0x1334f4c91819809 0x58475d018d911f32223be5700a7536046) (P 0x75a63c467c6b054e2024d65006c0902181148) (B2 30 85 (Q 0x1023abee67d5c3 0x3b48184031458a44265c4a7d2a8137849) (Q 0x22db56bf080cc0c 0x58a7650314212532e253e95409bc60049)) (B2 30 84 (P 0xc74ed2071b82014) (B2 0 213 (Q 0x807302100a 0x50c40a15222b10e3840) (Q 0x100c803163c5c9 0x58c7684984099912d038dd2aafa950a70)))) (B5 0 (P 0xe008) (B2 30 85 z8 (Q 0x22db56bf080cc13 0x7dcbbcf020d28e2666945154e9d860050)) (P 0x1629461c42602) z0 z0)),(B2 33 0 (B4 2 (Q 0x1334f4c91819809 0x58475d018d911f3222a3e5700a7536046) (P 0x75a63c537c6b054e2024d65006c0902181148) (B2 30 85 (Q 0x1023abee67d5c3 0x3b48184031458a44265c577d2a8137849) (Q 0x22db56bf080cc0c 0x58a7650314212532e2bbe95409bc60049)) (B2 30 84 (P 0xc74ed2071b82014) (B2 0 277 (Q 0x19133004 0x3b681ca18401143058aad3) (Q 0x100c803163c5c9 0x58c76849840999161038dd2aafa950a70)))) (B5 0 (P 0xe008) (B2 30 85 z8 (Q 0x22db56bf080cc13 0x7dcbbcf020d28e2666945e54e9d860050)) (P 0x1629461c42602) z0 z0)),(Q 0x1334f4c91819804 0xb54e92001a822a61c4f7c0a6133842),(B3 4 0 (Q 0x4852e02e9811406 0xb894d1d44043582d94f10131628a44) (Q 0x4852e02e9811408 0x5b2a70eb2041b0174a888098f109f2246) (B2 33 0 (Q 0x1334f4c9181cc07 0x5807550108d29635e634527c4a6d22841) (Q 0x1334f4c9180cc0e 0x582771049421293362cbe95449306f048))),(B3 5 0 (Q 0x4852e02e9811405 0x5aca64e9a021aa168a7080989141f0a43) (B2 33 0 (Q 0x80185a259aadc2 0x580a74eb88f0bd32221be41b254907247) (Q 0x1334f4c9180cc10 0x5827790614212d33e253eb54893870049)) (Q 0x351e0d939c84011c7f54d55c0 0xa64e988b0b5312283e140290c6a94d)),(Q 0x6e1cb73e720403 0x10cb254b9d140052069858985139efa41)] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.MY
end ProofsUDBG
