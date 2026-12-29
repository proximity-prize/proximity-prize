import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsSpRateF73
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure RulesSp73 (m:Mode53) (P:ℤ) (d:Line53) (u73:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT → ubJ P H → H∣4*(k-r+w) →
  Zero53 k r e w v i → m.zero H (k-r+w) z L xT yT →
  0≤d.price k r e w a 0 c b v i p T u z L xT yT 0
 far:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0≤sp → 2*r-w+2*i-4*v-u≤sp →
  uba k r e w a H G c b v i p T u z L xT → ubJ P H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  m.far H (k-r+w) G a k r w i xT yT →
  0≤d.price k r e w a G c b v i p T u z L xT yT e+u73*sp
 near:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0≤sp → 2*r-w+2*i-4*v-u≤sp →
  uba k r e w a H G c b v i p T u z L xT → ubJ P H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near m.spec G H a r w i L xT yT → 0≤d.price k r e w a G c b v i p T u z L xT yT e+u73*sp
 main:∀ {k r e w a H G c b v i p T u z L xT yT sp:ℤ},
  0≤sp → 2*r-w+2*i-4*v-u≤sp →
  uba k r e w a H G c b v i p T u z L xT → ubJ P H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → m.main H (k-r+w) G L xT yT →
  0≤d.price k r e w a G c b v i p T u z L xT yT e+u73*sp

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsSpRateF73

section ProofsScoreGUpper70
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem uAQu {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨m,W,um,I,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,C,D,j,F,J,s,S,_,_,_,N,Q,_,_,l,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,x,K⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·rcases h.ucJ with ⟨R,E⟩|⟨R,E⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩|⟨R,E,O,U⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,l,F,S,D,m,ezr,A,B,K,R]
   ·obtain d|d:=step53 k (-1)
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,l,S,D,Q,m,I,A,B,K,d]
    ·rcases h.vCases with V|⟨V,n,A0,B0,C0,o⟩
     ·obtain f|f:=step53 e 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,s,l,F,D,Q,I,A,B,K,d,V,f]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,F,D,Q,m,I,ez,erz,A,B,K,f]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,s,F,D,Q,A,B,K,E,V,n,o,ve,vr]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,J,N,F,S,D,Q,I,ez,A,B,K,E,O]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,j,J,N,l,F,D,W,I,hmin,erz,hz.hw,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,j,J,N,F,D,W,I,hmin,ez,ezr,hz.hw,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,j,J,N,F,D,W,I,hmin,ez,ezr,hz.hw,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,j,J,N,F,S,D,W,I,hmin,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,F,um,I,x,av,uk,ur,ue,yn,ya,ay,U,rb⟩,W,J,K,O,Q,C0,N,D,_,_,E,_,B0,_,_,_,S,_,_,E0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,d⟩|⟨A,B,d⟩|⟨A,B⟩
  ·rcases hf with C|C
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,D,E,E0,O,N,J,F,I,x,hmin,hg,B,C]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,D,Q,E,S,O,N,J,F,I,hmin,hg,A,B,C]
  ·rcases hf with C|C
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,D,Q,E,O,N,J,F,I,hmin,hg,A,B,C]
   ·rcases h.far1 hg more A with A0|A0
    ·obtain f|f:=ubV hwke (by decide) 85
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[D,Q,E,S,B0,N,hmin,hg,A,C,f]
     ·obtain j|j:=h.byH74 8
      ·rcases h.bucket hg with R|⟨R,V⟩|⟨R,V⟩|⟨R,V⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,Q,E,O,N,J,F,I,ie,A,B,f,j,R]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,hmin,A,B,C,R,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,hmin,A,B,C,R,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,hmin,A,B,C,R,V]
      ·obtain R|R:=ubV hwke (by decide) 96
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[D,Q,E,S,B0,N,hg,A,C,j,R]
       ·obtain l|l:=h.byH74 9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,U,A,B,C,R,l]
        ·obtain m|m:=ubV hwke (by decide) 107
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[D,Q,E,S,B0,N,hg,A,C,l,m]
         ·obtain n|n:=h.byH74 10
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,U,A,B,C,m,n]
          ·obtain o|o:=step53 k 78
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,D,Q,E,S,N,J,F,I,hg,A,B,C,n,o]
           ·obtain s|s:=h.byH74 11
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,E,O,N,J,F,I,av,U,hg,A,B,C,o,s]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,D,Q,E,S,O,N,J,F,I,hg,A,B,C,s]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,Q,E,S,O,N,J,F,I,U,hmin,A,B,C,A0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,E,O,J,F,I,U,hmin,ef,gr,her,hw,A,d]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,C0,O,J,F,I,x,U,hmin,gr,her,hw,A,d]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,C0,O,J,F,I,x,U,hmin,gr,her,hw,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨f,E,um,F,uv,av,n,ur,ue,yn,ya,ay,j,rb⟩,J,C,_,D,O,_,I,K,_,_,Q,B0,_,_,m,_,d,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=m;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,R⟩|⟨B,R,S,U⟩|⟨B,R,S,U⟩|⟨B,R,S⟩
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,d,D,I,C,E,F,hmin,hg,ie,hk,lmu,B,R,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,Q,D,I,C,E,F,hmin,hg,hk,lmu,B,R,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,Q,d,D,I,C,E,F,hmin,hg,hk,B,R,U,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,Q,D,I,C,E,F,hmin,hg,hk,B,R,U,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,Q,d,D,I,C,E,F,hmin,hg,hk,lmu,B,U,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,Q,D,I,C,E,F,hmin,hg,hk,lmu,B,U,A]
   ·obtain A|A:=step53 w 1
    ·rcases h.vCases with V|⟨V,o,s,x,A0,l⟩
     ·obtain W|W:=step53 e 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,m,D,C,E,F,n,hmin,ie,hs,N,B,S,V,W]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,D,I,C,f,E,F,hmin,hk,N,B,S,A,V,W]
     ·have vr:=hv V
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,Q,D,I,C,B0,hmin,hs,N,B,S,V,l,vr]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,K,O,Q,D,I,C,E,F,hmin,hk,N,B,S,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,O,Q,d,D,I,C,E,F,j,hmin,hk,hL,lmu,N,y,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,O,Q,D,I,C,f,E,F,j,hmin,hk,lmu,N,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,O,um,E,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,d,D,K,I,F,_,U,N,_,J0,C,j,E0,_,_,_,l,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,S⟩|⟨A,S⟩|⟨A,S⟩
  ·specialize one A
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,Q,V,C0⟩|⟨J,Q,V⟩|⟨J,Q,V⟩|⟨J,Q⟩|⟨J,Q,V,C0⟩|⟨J,Q,V⟩|⟨J,Q,V,_⟩|⟨J,Q⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[F,C,l,E0,U,hmin,hg,hw,high.eq,J]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[F,C,l,E0,U,hmin,hg,hw,high.eq,J]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,F,C,U,D,O,E,hmin,hg,ie,la,hw,high.eq,J,Q,V]
   ·obtain B|B:=ubV hgre (by decide) (-44)
    ·obtain R|R:=h.byH74 8
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,F,C,I,U,D,O,E,ie,high.eq,A,J,Q,B,R]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,N,F,C,I,U,D,O,E,hg,la,high.eq,J,Q,R]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,N,F,C,I,D,O,E,hmin,hg,la,high.eq,J,Q,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,N,F,C,I,U,D,O,E,hmin,hg,la,high.eq,J,Q,C0]
   ·obtain B|B:=ubV hrp (by decide) (-20)
    ·obtain R|R:=h.byH74 8
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,N,F,C,D,O,E,yn,ya,la,high.eq,A,J,V,B,R]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,N,F,C,I,U,D,O,E,hg,la,high.eq,J,V,R]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,F,C,I,U,D,O,E,hmin,hg,ie,J,V,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,N,F,C,I,D,O,E,hmin,lm,high.eq,high.w2,A,J,Q,V]
   ·rcases se A J with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,N,F,C,I,D,O,E,hmin,lm,high.eq,high.w2,A,J,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d,K,N,F,C,I,D,O,E,hmin,lm,high.eq,high.w2,A,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 A with B|⟨B,m⟩|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,F,C,I,U,D,O,E,hmin,la,high.eq,A,S,y,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,F,C,I,U,D,O,E,hmin,la,high.eq,A,S,y,B,m]
   ·rcases h.ubv high with ⟨R,W⟩|⟨R,W,f,n⟩|⟨R,W,f,n⟩|⟨R,W,f,n,D0⟩|⟨R,W,f,n,D0⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,F,C,I,D,av,hmin,lm,high.eq,high.w2,A,S,y,B,R]
    ·obtain o|o:=ubV hkpe (by decide) 45
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J0,l,hmin,high.eq,A,B,W,o]
     ·obtain s|s:=h.byH74 8
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,C,I,D,j,E,high.eq,high.w2,A,S,y,B,f,o,s]
      ·obtain x|x:=ubV hrp (by decide) (-49)
       ·obtain A0|A0:=h.byH74 9
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,F,C,l,lm,A,x,A0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,C,l,I,D,j,E,high.eq,high.w2,A,S,y,B,W,A0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,I,D,j,E,ie,high.eq,high.w2,A,S,y,B,W,f,s,x]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,C,I,D,j,E,hmin,lm,high.eq,high.w2,A,S,y,B,W]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,F,C,I,D,j,E,hmin,ie,lm,high.eq,A,S,y,B,W]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,F,C,I,D,j,E,hmin,ie,lm,high.eq,A,S,y,B,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 A with B|⟨B,m,I0⟩|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,F,C,I,U,D,O,E,cm,hmin,la,high.eq,A,y,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,F,C,I,U,D,O,E,cm,hmin,la,high.eq,A,y,B,m]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,F,C,I,D,O,E,cm,hmin,lm,high.eq,high.w2,A,y,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,N,F,C,I,D,O,E,hmin,lm,la,high.eq,high.w2,A,S,y]

theorem uAYx {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨V,C,W,D,d,f,j,l,m,n,o,s,x,rb⟩,E,F,K,I,R,J,S,_,_,N,_,_,_,_,U,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,Q,O⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,J,R,I,F,C,D,ezr,erz,kz,A,B,O]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,N,J,U,I,F,C,D,hmin,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,N,J,I,F,C,D,hmin,ezr,erz,hz.hw,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,N,J,I,F,C,D,hmin,ezr,erz,hz.hw,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,J,I,S,F,C,D,hmin,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨f,D,j,E,N,U,l,m,n,o,s,x,R,rb⟩,S,F,K,I,_,J,Q,_,_,W,_,_,_,_,_,_,_,_,_,d⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩
  ·rcases hf with A|A
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,K,J,d,I,Q,F,D,E,N,hmin,hg,ie,C,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,K,W,J,I,Q,F,D,E,U,hmin,hg,ie,B,C,A]
  ·rcases hf with A|A
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,K,J,I,Q,F,D,E,N,hmin,hg,ie,B,C,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,K,W,J,I,Q,F,D,E,U,hmin,hg,ie,B,C,A]
  ·rcases id hp with A|⟨A,V⟩|A
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hmin,B,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,I,Q,F,D,E,N,R,hmin,ie,gr,her,B,O,V]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,J,I,F,D,E,N,R,hmin,ie,gr,her,hw,O,A]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,J,I,F,D,E,N,R,hmin,ie,gr,her,hw,B,O]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,J,I,F,D,E,N,R,hmin,ie,gr,her,hw,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨j,C,l,D,R,S,m,n,o,s,x,ay,W,rb⟩,N,E,_,F,_,I,J,_,_,V,_,_,_,_,d,_,f,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=d;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,K⟩|⟨B,K,U,Q⟩|⟨B,K,U,Q⟩|⟨B,K,U⟩
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,V,I,F,J,E,C,D,S,hmin,hg,ie,hs,hL,B,K,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,F,J,E,C,D,R,hmin,hg,ie,hk,hL,B,K,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,V,I,F,J,E,C,D,S,hmin,hg,ie,hs,B,K,Q,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,F,J,E,C,D,R,hmin,hg,ie,hk,B,K,Q,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,V,I,F,J,E,C,D,S,hmin,hg,ie,hs,lmu,B,Q,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,F,J,E,C,D,R,hmin,hg,ie,hk,lmu,B,Q,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,V,I,d,F,J,E,C,D,hmin,hs,rv,O,B,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,f,F,J,E,C,D,S,W,hmin,ie,hs,hL,lmu,O,y,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,F,J,E,C,D,R,W,hmin,ie,hs,rv,lmu,O,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,U,um,J,uv,j,uk,ur,ue,yn,ya,ay,cm,rb⟩,O,E,R,F,F0,C,V,G0,_,f,H0,W,I0,_,_,_,C0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,l⟩|⟨A,l⟩|⟨A,l⟩
  ·specialize one A
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,N,S,E0⟩|⟨B,N,S⟩|⟨B,N,S⟩|⟨B,N⟩|⟨B,N,S,E0⟩|⟨B,N,S⟩|⟨B,N,S,_⟩|⟨B,N⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[F0,H0,C0,I0,V,hmin,hg,hw,high.eq,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[F0,H0,C0,I0,V,hmin,hg,hw,high.eq,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,F0,V,E,U,J,j,hmin,hg,ie,la,hw,high.eq,B,N,S]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,f,C,F,V,E,U,J,j,hmin,hg,ie,high.eq,B,N]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,f,C,F,V,E,U,J,j,hmin,hg,ie,high.eq,B,N,E0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,f,C,F,V,E,U,J,j,hmin,hg,ie,high.eq,B,S]
   ·rcases h.ubv high with ⟨D,I⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m,B0⟩|⟨D,I,Q,m,B0⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,C,F,E,uv,hmin,ie,lm,high.eq,high.w2,high.w5,A,B,N,S,D]
    ·rcases h.vCases with K|⟨K,d,o,s,x,n⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,f,C,F,E,W,J,hmin,high.eq,high.w2,A,B,N,S,I,K]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,C,F,E,W,hmin,ie,high.eq,high.w2,A,B,N,S,K,d,n]
    ·rcases h.vCases with K|⟨K,d,o,s,x,n⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,C,C0,F,E,W,J,hmin,lm,high.eq,A,B,N,S,I,K]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[G0,C,high.w2,Q,K,d]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,C,F,E,W,J,hmin,ie,lm,high.eq,A,B,N,S,I,Q]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,C,F,E,W,J,hmin,ie,lm,high.eq,A,B,N,S,I,Q]
   ·rcases se A B with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨D,I⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m⟩|⟨D,I,Q,m,B0⟩|⟨D,I,Q,m,B0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,C,F,E,uv,hmin,ie,lm,high.eq,high.w2,high.w5,A,B,y7,D]
     ·rcases h.vCases with K|⟨K,d,o,s,x,n⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,f,C,F,E,W,J,hmin,high.eq,high.w2,A,B,y7,I,K]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,C,F,E,W,hmin,ie,high.eq,high.w2,A,B,y7,K,d,n]
     ·rcases h.vCases with K|⟨K,d,o,s,x,n⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,C,C0,F,E,W,J,hmin,lm,high.eq,A,B,y7,I,K]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[G0,C,high.w2,Q,K,d]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,C,F,E,W,J,hmin,ie,lm,high.eq,A,B,y7,I,Q]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,C,F,E,W,J,hmin,ie,lm,high.eq,A,B,y7,I,Q]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,R,C,F,E,U,J,uv,hmin,ie,high.w2,high.w5,A,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 A with D|⟨D,I⟩|D
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,f,C,F,V,E,U,J,j,hmin,ie,high.eq,A,l,y,D]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[f,C,F,V,E,U,J,j,hmin,ie,high.eq,A,l,y,D,I]
   ·rcases h.vCases with K|⟨K,d,o,s,x,n⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,f,C,F,E,U,J,hmin,lm,high.eq,high.w2,A,l,y,D,K]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,C,F,E,W,hmin,ie,high.eq,high.w2,A,l,y,D,K,d,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 A with D|⟨D,I,Q⟩|D
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,f,C,F,V,E,U,J,j,cm,hmin,ie,high.eq,A,y,D]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,F,V,E,U,J,j,cm,hmin,ie,lm,high.w2,A,y,D,I]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,C,F,E,U,J,uv,cm,hmin,ie,high.w2,high.w5,A,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,f,C,F,V,E,U,J,j,hmin,ie,high.eq,high.w2,A,l,y]

theorem uDBG:Rules53 .g 128 ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,C,W,D,Q,d,f,j,l,m,n,o,s,x⟩,E,F,K,I,_,J,S,_,_,N,_,_,_,_,O,_,_,_,U,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,R,P⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,N,J,U,I,S,F,C,D,ezr,A,B,P]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,N,J,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,N,J,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,N,J,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,J,I,F,C,D,Q,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨n,D,o,E,U,s,x,ur,ue,yn,ya,ay,O,rb⟩,j,F,K,I,l,J,N,_,_,R,_,_,_,_,_,_,S,_,_,m⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,V⟩|⟨A,C,V⟩|⟨A,C⟩
  ·rcases hf with B|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,J,m,I,N,F,D,E,U,O,hg,ie,C,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,R,J,S,I,N,F,D,E,O,hg,ie,A,C,B]
  ·rcases hf with B|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,J,I,N,F,D,E,U,O,hg,ie,A,C,B]
   ·rcases h.far1 hg more A with d|d
    ·obtain W|W:=h.byR74 70
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,J,l,S,I,N,F,D,E,O,hg,A,C,B,W]
     ·rcases h.bucket hg with P|⟨P,Q⟩|⟨P,Q⟩|⟨P,Q⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j,K,R,J,I,N,F,D,E,ie,A,C,W,P]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,R,J,S,I,N,F,D,E,ie,A,C,B,P,Q]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,R,J,S,I,N,F,D,E,ie,A,C,B,P,Q]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,R,J,S,I,N,F,D,E,ie,A,C,B,P,Q]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,R,J,S,I,N,F,D,E,O,ie,A,C,B,d]
  ·rcases id hp with B|⟨B,f⟩|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[A,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,I,N,F,D,E,O,hg,ie,gr,her,A,V,f]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,J,I,F,D,E,U,O,ie,gr,her,hw,V,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,J,I,F,D,E,U,O,ie,gr,her,hw,A,V]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,J,I,F,D,E,U,O,ie,gr,her,hw,A,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,D,l,E,U,m,n,o,d,s,x,ay,V,rb⟩,N,F,_,I,_,J,K,_,_,Q,_,_,_,_,W,_,S,_,f,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=W;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,R,P⟩|⟨B,C,R,P⟩|⟨B,C,R⟩
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,Q,J,S,I,K,F,D,E,hg,ie,hk,hL,B,C,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,J,I,K,F,D,E,U,hg,ie,hk,hL,B,C,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,Q,J,S,I,K,F,D,E,hg,ie,hk,B,C,P,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,J,I,K,F,D,E,U,hg,ie,hk,B,C,P,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,Q,J,S,I,K,F,D,E,hg,ie,hk,B,C,P,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,J,I,K,F,D,E,U,hg,ie,hk,B,C,P,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,Q,J,W,I,K,F,D,E,hk,rv,O,B,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,J,S,I,K,F,D,E,V,ie,hk,hL,lmu,O,y,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,f,I,K,F,D,E,d,V,ie,hs,lmu,O,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,d,um,I,uv,l,uk,ur,ue,yn,ya,ay,cm,rb⟩,N,C,R,F,V,O,f,D0,_,j,L0,W,J0,_,_,_,C0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,n⟩|⟨E,n⟩|⟨E,n⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,P,S,K0⟩|⟨B,P,S⟩|⟨B,P,S⟩|⟨B,P⟩|⟨B,P,S,K0⟩|⟨B,P,S⟩|⟨B,P,S,_⟩|⟨B,P⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,L0,C0,J0,f,hg,hw,high.eq,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,L0,C0,J0,f,hg,hw,high.eq,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,V,f,C,d,I,l,hg,ie,la,hw,high.eq,B,P,S]
   ·obtain D|D:=h.byR74 57
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,V,f,C,d,I,l,hg,ie,la,high.eq,B,P,D]
    ·rcases h.ueM high with ⟨A,U⟩|A|⟨A,U,o,s⟩|⟨A,U,o,s⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,j,O,F,f,C,l,ie,high.eq,E,B,P,D,A]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,j,O,F,C,d,I,ie,high.eq,E,B,P,D,A]
     ·obtain J|J:=byA74 a 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,U,J]
      ·obtain Q|Q:=step53 r 116
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,J0,f,hg,ie,high.eq,B,D,U,Q]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,O,F,f,C,W,I,ie,high.eq,E,B,P,U,Q]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[D0,V,L0,J0,f,hg,hw,high.eq,B,o]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,j,O,F,f,C,d,I,l,hg,ie,high.eq,B,P,K0]
   ·obtain D|D:=step53 r 89
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,D0,V,f,C,d,I,l,hg,ie,high.eq,B,S,D]
    ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
     ·obtain J|J:=step53 a 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,j,O,F,C,d,I,high.eq,E,B,S,D,A,J]
      ·obtain Q|Q:=step53 k 83
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,V,F,f,C,d,I,ie,E,B,S,D,Q]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,j,O,F,C,d,I,high.eq,E,B,S,A,J,Q]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,O,F,f,C,W,hg,ie,high.eq,B,S,A,U,x]
   ·rcases h.ubv high with ⟨D,K⟩|⟨D,K,m,A0⟩|⟨D,K,m,A0⟩|⟨D,K,m,A0,G0⟩|⟨D,K,m,A0,G0⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,O,F,C,uv,l,ie,lm,high.eq,high.w2,E,B,P,S,D]
    ·obtain A|A:=h.byR74 42
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,D0,V,C0,F,C,W,I,hg,high.eq,high.w2,B,P,S,A]
     ·rcases h.vCases with J|⟨J,H0,N0,O0,P0,I0⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,j,O,F,C,W,I,high.eq,E,B,P,S,K,A,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,O,F,C,W,ie,high.eq,E,B,P,S,A,J,H0,I0]
    ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,O,C0,F,C,W,I,lm,high.eq,E,B,P,S,K,A]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[D0,O,high.w2,m,A,U]
    ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
     ·obtain J|J:=byA74 a 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,ay,ie,lm,high.eq,K,J]
      ·obtain Q|Q:=step53 k 106
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,V,F,C,W,I,ya,ie,lm,high.eq,E,B,P,S,J,Q]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,j,O,F,C,W,I,hg,high.eq,B,P,S,K,A,Q]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,K,A,U]
    ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
     ·obtain J|J:=byA74 a 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,ay,ie,lm,high.eq,K,J]
      ·obtain Q|Q:=step53 k 106
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,V,F,C,W,I,ya,ie,lm,high.eq,E,B,P,S,J,Q]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,j,O,F,C,W,I,hg,high.eq,B,P,S,K,A,Q]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,K,A,U]
   ·rcases se E B with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,K⟩|⟨D,K,m,A0⟩|⟨D,K,m,A0⟩|⟨D,K,m,A0,G0⟩|⟨D,K,m,A0,G0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,O,F,C,uv,l,ie,lm,high.eq,high.w2,E,B,y7,D]
     ·obtain A|A:=h.byR74 42
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,D0,V,C0,F,C,W,I,hg,high.eq,high.w2,B,y7,A]
      ·rcases h.vCases with J|⟨J,H0,N0,O0,P0,I0⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,j,O,F,C,W,I,high.eq,E,B,y7,K,A,J]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,O,F,C,W,ie,high.eq,E,B,y7,A,J,H0,I0]
     ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,O,C0,F,C,W,I,lm,high.eq,E,B,y7,K,A]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[D0,O,high.w2,m,A,U]
     ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
      ·obtain J|J:=byA74 a 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,ay,ie,lm,high.eq,K,J]
       ·obtain Q|Q:=step53 k 138
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,V,F,C,W,I,ya,ie,lm,high.eq,E,B,y7,J,Q]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,j,O,F,C,W,I,hg,high.eq,eq7,y7,K,A,Q]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,K,A,U]
     ·rcases h.vCases with A|⟨A,U,o,s,B0,x⟩
      ·obtain J|J:=byA74 a 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,ay,ie,lm,high.eq,K,J]
       ·obtain Q|Q:=step53 k 138
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,V,F,C,W,I,ya,ie,lm,high.eq,E,B,y7,J,Q]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,j,O,F,C,W,I,hg,high.eq,eq7,y7,K,A,Q]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,K,A,U]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,R,O,F,C,d,I,l,ie,lm,high.eq,high.w2,E,P,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 E with D|⟨D,K⟩|D
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,j,O,F,f,C,d,I,l,ie,high.eq,E,n,y,D]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j,O,F,f,C,d,I,l,ie,high.eq,E,n,y,D,K]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,O,F,C,d,I,l,ie,lm,high.eq,high.w2,E,n,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 E with D|⟨D,K,m⟩|D
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,j,O,F,f,C,d,I,l,ie,high.eq,E,n,y,D]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j,O,F,f,C,d,I,l,ie,lm,E,n,y,D,K]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,O,F,C,d,I,l,ie,lm,high.eq,high.w2,E,n,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,j,O,C0,F,C,d,I,ie,lm,la,high.w2,E,n,y]

theorem uDBH:Rules53 .g 256 ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨S,C,U,D,V,W,d,f,j,l,m,n,o,s⟩,E,F,K,I,N,J,Q,_,_,_,_,_,_,_,O,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,R,P⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,J,N,I,Q,F,C,D,ezr,erz,A,B,P]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,J,N,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,J,N,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,J,N,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,J,I,Q,F,C,D,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,D,d,E,F,S,f,j,l,m,n,o,I,s⟩,_,J,P,K,_,N,R,O,_,_,_,_,_,_,_,_,_,_,_,V⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,Q⟩|⟨B,C,Q⟩|⟨B,C⟩
  ·rcases hf with A|A
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,O,N,V,K,R,J,D,E,F,I,hg,C,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,O,N,K,R,J,D,E,F,S,I,hg,B,C,A]
  ·rcases hf with A|A
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,O,N,K,R,J,D,E,F,I,hg,B,C,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,O,N,K,R,J,D,E,F,S,I,hg,B,C,A]
  ·rcases id hp with A|⟨A,U⟩|A
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[B,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,N,K,R,J,D,E,F,I,gr,her,B,Q,U]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,O,N,K,J,D,E,F,I,gr,her,hw,Q,A]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,O,N,K,J,D,E,F,I,gr,her,hw,B,Q]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,O,N,K,J,D,E,F,I,gr,her,hw,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,I,um,J,O,U,uk,ur,j,yn,ya,ay,W,rb⟩,P,D,_,E,_,F,K,N,_,_,_,s,_,_,f,_,_,_,x,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=f;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,S,R⟩|⟨B,C,S,R⟩|⟨B,C,S⟩
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,N,F,E,K,D,I,J,O,U,hg,hk,hL,B,C,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,N,F,E,K,D,I,J,O,hg,hk,hL,B,C,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,N,F,E,K,D,I,J,O,U,hg,hk,B,C,R,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,N,F,E,K,D,I,J,O,hg,hk,B,C,R,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,N,F,E,K,D,I,J,O,U,hg,hk,B,C,R,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,N,F,E,K,D,I,J,O,hg,hk,B,C,R,A]
   ·rcases h.vCases with A|⟨A,l,m,n,o,d⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,F,f,x,E,D,I,J,j,hk,Q,B,S,A]
    ·have vr:=hv A
     obtain V|V:=h.byR74 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,vr,V]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,F,E,K,D,s,ie,hk,Q,B,S,A,d,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,F,E,K,D,I,J,O,U,W,hk,hL,lmu,Q,y,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,F,E,K,D,I,J,O,W,hs,rv,lmu,Q,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,l,um,O,n,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,R,E,Q,I,G0,K,s,N,_,D0,B0,V,J0,_,_,_,x,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,d⟩|⟨B,d⟩|⟨B,d⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,S,W,H0⟩|⟨F,S,W⟩|⟨F,S,W⟩|⟨F,S⟩|⟨F,S,W,H0⟩|⟨F,S,W⟩|⟨F,S,W,_⟩|⟨F,S⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[G0,B0,x,J0,s,hg,hw,high.eq,F]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[G0,B0,x,J0,s,hg,hw,high.eq,F]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,G0,B0,s,E,l,O,hg,ie,la,hw,high.eq,F,S,W]
   ·obtain C|C:=h.byR74 115
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,N,K,I,E,l,O,av,hg,la,high.eq,F,S,C]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,K,I,s,E,l,O,n,ie,B,F,S,C]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,N,K,I,s,E,l,O,n,av,hg,high.eq,F,S,H0]
   ·obtain C|C:=step53 r 180
    ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
     ·obtain D|D:=h.byR74 89
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,N,G0,x,J0,E,l,O,hg,la,high.eq,F,W,D]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,D0,K,I,s,E,l,O,B,F,W,A,D]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,F,C,J,f]
    ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,N,K,I,s,E,l,O,B,F,W,C,A]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,N,K,I,E,V,high.eq,B,F,W,C,A,J,j]
   ·rcases h.ubv high with ⟨C,P⟩|⟨C,P,o,A0⟩|⟨C,P,o,A0⟩|⟨C,P,o,A0,E0⟩|⟨C,P,o,A0,E0⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,N,K,B0,I,E,n,high.w2,high.w5,B,F,S,W,C]
    ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
     ·obtain D|D:=step53 k 213
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,x,I,E,V,O,lm,high.eq,high.w2,B,F,S,W,A,D]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,N,K,x,I,E,V,O,high.eq,B,F,S,W,A,D]
     ·obtain D|D:=h.byR74 85
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,B0,hg,high.eq,high.w2,A,J,D]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,K,I,E,V,ie,high.eq,B,F,S,W,A,J,j,D]
    ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
     ·obtain D|D:=step53 k 213
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,lm,high.eq,B,F,P,A,D]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,N,K,x,I,E,V,O,high.eq,B,F,S,W,A,D]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,K,high.w2,o,A,J]
    ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,D0,I,E,V,O,ie,lm,high.eq,B,F,S,W,P,A]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,P,A,J]
    ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,D0,I,E,V,O,ie,lm,high.eq,B,F,S,W,P,A]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,P,A,J]
   ·rcases se B F with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨C,P⟩|⟨C,P,o,A0⟩|⟨C,P,o,A0⟩|⟨C,P,o,A0,E0⟩|⟨C,P,o,A0,E0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,N,K,B0,I,E,n,high.w2,high.w5,B,F,y7,C]
     ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
      ·obtain D|D:=step53 k 277
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,x,I,E,V,O,lm,high.eq,high.w2,B,F,y7,A,D]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,N,K,x,I,E,V,O,high.eq,B,eq7,y7,A,D]
      ·obtain D|D:=h.byR74 85
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,B0,hg,high.eq,high.w2,A,J,D]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,K,I,E,V,ie,high.eq,B,F,y7,A,J,j,D]
     ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
      ·obtain D|D:=step53 k 277
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,lm,high.eq,B,F,P,A,D]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,N,K,x,I,E,V,O,high.eq,B,eq7,y7,A,D]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,K,high.w2,o,A,J]
     ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,D0,I,E,V,O,ie,lm,high.eq,B,F,y7,P,A]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,P,A,J]
     ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,D0,I,E,V,O,ie,lm,high.eq,B,F,y7,P,A]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,P,A,J]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[R,Q,N,K,I,E,l,O,n,high.w2,high.w5,B,S,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 B with C|⟨C,P⟩|C
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,N,K,I,s,E,l,O,n,av,high.eq,B,d,y,C]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,K,I,s,E,l,O,n,av,high.eq,B,d,y,C,P]
   ·rcases h.ubv high with ⟨A,J⟩|⟨A,J,U,f⟩|⟨A,J,U,f⟩|⟨A,J,U,f,m⟩|⟨A,J,U,f,m⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,N,K,B0,I,E,n,high.w2,high.w5,B,d,y,C,A]
    ·rcases h.vCases with D|⟨D,F0,K0,L0,M0,I0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,K,I,E,V,O,yn,ya,lm,high.eq,B,d,y,C,U,D]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,N,K,I,E,V,high.eq,high.w2,B,d,y,C,D,F0,I0]
    ·rcases h.vCases with D|⟨D,F0,K0,L0,M0,I0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,N,K,x,I,E,V,O,lm,high.eq,B,d,y,C,D]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,K,high.w2,U,D,F0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,K,I,E,V,O,ie,lm,high.eq,B,d,y,C,J,U]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,K,I,E,V,O,ie,lm,high.eq,B,d,y,C,J,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 B with C|⟨C,P,o⟩|C
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,N,K,I,s,E,l,O,n,av,high.eq,B,d,y,C]
   ·rcases h.vCases with A|⟨A,J,U,f,m,j⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,K,I,E,l,O,lm,la,high.eq,B,d,y,C,P,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,K,I,E,V,high.eq,high.w2,B,d,y,C,P,A,J,j]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,N,K,I,E,l,O,n,high.w2,high.w5,B,d,y,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,N,K,I,s,E,l,O,n,av,high.eq,high.w2,B,d,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsScoreGUpper70

section ZCert76Sec
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ZCert76
open ProximityPrize.SubmissionBinaryLower.ube.ubf
section Core
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
def SH : Nat := 80
def B80 : Nat := Nat.shiftLeft 1 SH
def M80 : Nat := Nat.sub B80 1
structure ZRow where
  p : Nat
  n : Nat
  r : Nat
/-- Base-`B` polynomial encoding of a coefficient function `f : Nat → Int`,
    recording its encoded integer value `v = ∑ f j * B^j` and coefficient bound `m`. -/
inductive Fits (B : Int) : (Nat → Int) → Int → Nat → Prop where
  | done {m : Nat} : Fits B (fun _ => 0) 0 m
  | step {f : Nat → Int} {v : Int} {m : Nat} (c : Int) :
      Fits B f v m → |c| ≤ (m : Int) →
      Fits B (fun j => match j with | 0 => c | j + 1 => f j) (c + B * v) m
theorem Fits.weaken {B : Int} {f : Nat → Int} {v : Int} {m₁ m₂ : Nat}
    (hf : Fits B f v m₁) (hle : m₁ ≤ m₂) : Fits B f v m₂ := by
  induction hf with
  | done => exact .done
  | step c _ hc ih => exact .step c (ih hle) (le_trans hc (Int.ofNat_le.mpr hle))
theorem Fits.add {B : Int} {f₁ f₂ : Nat → Int} {v₁ v₂ : Int} {m₁ m₂ : Nat}
    (h₁ : Fits B f₁ v₁ m₁) (h₂ : Fits B f₂ v₂ m₂) :
    Fits B (fun j => f₁ j + f₂ j) (v₁ + v₂) (m₁ + m₂) := by
  induction h₁ generalizing f₂ v₂ m₂ with
  | done =>
    simpa [zero_add] using h₂.weaken (Nat.le_add_left _ _)
  | @step f₁' v₁' m₁' c₁ hf₁ hc₁ ih =>
    cases h₂ with
    | done =>
      have h' := Fits.step c₁ hf₁ hc₁
      simpa [add_zero] using h'.weaken (Nat.le_add_right _ _)
    | @step f₂' v₂' m₂' c₂ hf₂ hc₂ =>
      have hfun : (fun j => (match j with | 0 => c₁ | j + 1 => f₁' j) +
          (match j with | 0 => c₂ | j + 1 => f₂' j)) =
          (fun j => match j with | 0 => c₁ + c₂ | j + 1 => f₁' j + f₂' j) := by
        funext j; cases j <;> rfl
      rw [hfun]
      have hval : (c₁ + B * v₁') + (c₂ + B * v₂') = (c₁ + c₂) + B * (v₁' + v₂') := by ring
      rw [hval]
      refine .step (c₁ + c₂) (ih hf₂) ?_
      calc |c₁ + c₂| ≤ |c₁| + |c₂| := abs_add_le c₁ c₂
        _ ≤ (m₁' : Int) + (m₂ : Int) := add_le_add hc₁ hc₂
        _ = ((m₁' + m₂ : Nat) : Int) := by push_cast; rfl
theorem Fits.scale {B : Int} {f : Nat → Int} {v : Int} {m : Nat} (k : Nat)
    (hf : Fits B f v m) : Fits B (fun j => (k : Int) * f j) ((k : Int) * v) (k * m) := by
  induction hf with
  | done =>
    have h0 : (fun _ : Nat => (k : Int) * (0 : Int)) = fun _ => 0 := by funext _; simp
    rw [h0, mul_zero]; exact .done
  | @step f' v' m' c hf hc ih =>
    have hfun : (fun j => (k : Int) * (match j with | 0 => c | j + 1 => f' j)) =
        (fun j => match j with | 0 => (k : Int) * c | j + 1 => (k : Int) * f' j) := by
      funext j; cases j <;> rfl
    rw [hfun]
    have hval : (k : Int) * (c + B * v') = (k : Int) * c + B * ((k : Int) * v') := by ring
    rw [hval]
    refine .step ((k : Int) * c) ih ?_
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg k)]
    have := mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg k)
    simpa [Nat.cast_mul] using this
def evalEnv : List Int → (Nat → Int) → Int
  | [], _ => 0
  | x :: xs, f => f 0 * x + evalEnv xs (fun j => f (j + 1))
theorem evalEnv_zero (env : List Int) : evalEnv env (fun _ => 0) = 0 := by
  induction env with
  | nil => rfl
  | cons x xs ih => simp [evalEnv, ih]
theorem evalEnv_add (env : List Int) (f₁ f₂ : Nat → Int) :
    evalEnv env (fun j => f₁ j + f₂ j) = evalEnv env f₁ + evalEnv env f₂ := by
  induction env generalizing f₁ f₂ with
  | nil => simp [evalEnv]
  | cons x xs ih =>
    simp only [evalEnv, ih]
    ring
theorem evalEnv_scale (env : List Int) (k : Int) (f : Nat → Int) :
    evalEnv env (fun j => k * f j) = k * evalEnv env f := by
  induction env generalizing f with
  | nil => simp [evalEnv]
  | cons x xs ih =>
    simp only [evalEnv, ih]
    ring
def ZValid (env : List Int) (row : ZRow) : Prop :=
  ∃ f : Nat → Int,
    Fits (B80 : Int) f ((row.p : Int) - (row.n : Int)) row.r ∧
    evalEnv env f ≤ 0
theorem ZValid_zero (env : List Int) : ZValid env ⟨0, 0, 0⟩ :=
  ⟨fun _ => 0, by simpa using (Fits.done (B := (B80 : Int)) (m := 0)), by simp [evalEnv_zero]⟩
theorem ZValid_addScale {env : List Int} {acc row : ZRow} {w : Nat}
    (ha : ZValid env acc) (hr : ZValid env row) :
    ZValid env ⟨Nat.add acc.p (Nat.mul w row.p), Nat.add acc.n (Nat.mul w row.n), Nat.add acc.r (Nat.mul w row.r)⟩ := by
  obtain ⟨fa, hfa, hea⟩ := ha
  obtain ⟨fr, hfr, her⟩ := hr
  refine ⟨fun j => fa j + (w : Int) * fr j, ?_, ?_⟩
  · have hcomb := hfa.add (hfr.scale w)
    have hv : ((acc.p : Int) - (acc.n : Int)) + (w : Int) * ((row.p : Int) - (row.n : Int)) =
        ((Nat.add acc.p (Nat.mul w row.p) : Nat) : Int) - ((Nat.add acc.n (Nat.mul w row.n) : Nat) : Int) := by
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]; ring
    rw [hv] at hcomb
    exact hcomb
  · rw [evalEnv_add, evalEnv_scale]
    exact add_nonpos hea (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg w) her)
def NNEnv : List Int → Nat → Prop
  | [], _ => True
  | x :: xs, mask => (Nat.land mask 1 = 1 → 0 ≤ x) ∧ NNEnv xs (Nat.shiftRight mask 1)
def checkTail (m : Nat) : Nat → Nat → Nat → Bool
  | 0, _, D => Nat.beq D 0
  | Nat.succ fuel, nnMask, D =>
    let d := Nat.land D M80
    let ok := @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land nnMask 1) 1)
      (Nat.beq d 0) (Nat.ble d m)
    @Bool.casesOn (fun _ => Bool) ok false
      (checkTail m fuel (Nat.shiftRight nnMask 1) (Nat.shiftRight D SH))
/-- Top-level nonneg-slack contradiction test on `(vp, vn, m)`:
    1) `2 * m < B80`
    2) `vn ≤ vp`
    3) limb 0 of `D = vp - vn` satisfies `1 ≤ d₀ ≤ m`
    4) remaining limbs satisfy `checkTail m nVars (nnMask >>> 1) (D >>> SH) = true`! -/
def checkContra (nVars nnMask vp vn m : Nat) : Bool :=
  @Bool.casesOn (fun _ => Bool) (Nat.ble (Nat.add (Nat.mul 2 m) 1) B80) false
    (@Bool.casesOn (fun _ => Bool) (Nat.ble vn vp) false
      (let D := Nat.sub vp vn
       let d0 := Nat.land D M80
       @Bool.casesOn (fun _ => Bool) (Nat.ble 1 d0) false
         (@Bool.casesOn (fun _ => Bool) (Nat.ble d0 m) false
           (checkTail m nVars (Nat.shiftRight nnMask 1) (Nat.shiftRight D SH)))))
private theorem land_M80_eq (D : Nat) : Nat.land D M80 = D % B80 := by
  have h1 : M80 = 2 ^ SH - 1 := by decide
  have h2 : B80 = 2 ^ SH := by decide
  rw [h1, h2]
  change D &&& (2 ^ SH - 1) = D % 2 ^ SH
  exact Nat.and_two_pow_sub_one_eq_mod D SH
private theorem shiftRight_SH_eq (D : Nat) : Nat.shiftRight D SH = D / B80 := by
  have h2 : B80 = 2 ^ SH := by decide
  rw [h2]
  change D >>> SH = D / 2 ^ SH
  exact Nat.shiftRight_eq_div_pow D SH
private theorem B80_pos : (0 : Int) < (B80 : Int) := by decide
private theorem dvd_small_zero {x : Int} (hd : (B80 : Int) ∣ x) (hs : |x| < (B80 : Int)) : x = 0 := by
  by_contra hne
  have hda : (B80 : Int) ∣ |x| := by
    rcases abs_choice x with h | h <;> rw [h]
    · exact hd
    · exact dvd_neg.mpr hd
  have hle := Int.le_of_dvd (abs_pos.mpr hne) hda
  linarith
private theorem fits_zero_eq {f : Nat → Int} {m : Nat}
    (hf : Fits (B80 : Int) f 0 m) (hm : (m : Int) < (B80 : Int)) :
    ∀ j, f j = 0 := by
  have aux : ∀ {f : Nat → Int} {v : Int} {m : Nat}, Fits (B80 : Int) f v m → (m : Int) < (B80 : Int) → v = 0 → ∀ j, f j = 0 := by
    intro f v m h
    induction h with
    | done => intro _ _ _; rfl
    | @step f' v' m' c hf' hc ih =>
      intro hm' hv
      have hc0 : c = 0 := dvd_small_zero ⟨-v', by linarith⟩ (lt_of_le_of_lt hc hm')
      have hv' : v' = 0 := by
        rw [hc0, zero_add] at hv
        exact (mul_eq_zero.mp hv).resolve_left (ne_of_gt B80_pos)
      intro j; cases j with
      | zero => exact hc0
      | succ j => exact ih hm' hv' j
  exact aux hf hm rfl
private theorem checkTail_sound :
    ∀ (fuel : Nat) (env : List Int) (nnMask D m : Nat) (f : Nat → Int),
      Fits (B80 : Int) f (D : Int) m →
      2 * (m : Int) < (B80 : Int) →
      NNEnv env nnMask →
      checkTail m fuel nnMask D = true →
      0 ≤ evalEnv env f
  | 0, env, _, D, m, f, hf, hm, _, hchk => by
    have hD : D = 0 := Nat.eq_of_beq_eq_true hchk
    subst hD
    have hz := fits_zero_eq hf (by omega)
    have hfeq : f = fun _ => 0 := funext hz
    rw [hfeq, evalEnv_zero]
  | Nat.succ fuel, env, nnMask, D, m, f, hf, hm, hnn, hchk => by
    unfold checkTail at hchk
    rw [land_M80_eq, shiftRight_SH_eq] at hchk
    have hdiv_eq : (D : Int) = ((D % B80 : Nat) : Int) + (B80 : Int) * ((D / B80 : Nat) : Int) := by
      have := Nat.mod_add_div D B80
      zify at this ⊢
      linarith
    cases hbit : Nat.beq (Nat.land nnMask 1) 1 with
    | false =>
      rw [hbit] at hchk; dsimp only at hchk
      cases hd0 : Nat.beq (D % B80) 0 with
      | false => rw [hd0] at hchk; cases hchk
      | true =>
        rw [hd0] at hchk; dsimp only at hchk
        have hd : D % B80 = 0 := Nat.eq_of_beq_eq_true hd0
        generalize hv_eq : (D : Int) = v at hf
        cases hf with
        | done =>
          rw [evalEnv_zero]
        | @step f' v' _ c hf' hc =>
          have hveq : c + (B80 : Int) * v' = (B80 : Int) * ((D / B80 : Nat) : Int) := by
            rw [hd] at hdiv_eq; simp only [Nat.cast_zero, zero_add] at hdiv_eq; linarith
          have hc0 : c = 0 := dvd_small_zero ⟨((D / B80 : Nat) : Int) - v', by linarith⟩ (by omega)
          have hv' : v' = ((D / B80 : Nat) : Int) := by
            rw [hc0, zero_add] at hveq
            exact mul_left_cancel₀ (ne_of_gt B80_pos) hveq
          rw [hv'] at hf'
          cases env with
          | nil => simp [evalEnv]
          | cons x xs =>
            simp only [evalEnv, hc0, zero_mul, zero_add]
            exact checkTail_sound fuel xs (Nat.shiftRight nnMask 1) (D / B80) m f' hf' hm hnn.2 hchk
    | true =>
      rw [hbit] at hchk; dsimp only at hchk
      cases hdm : Nat.ble (D % B80) m with
      | false => rw [hdm] at hchk; cases hchk
      | true =>
        rw [hdm] at hchk; dsimp only at hchk
        have hd_le : D % B80 ≤ m := Nat.le_of_ble_eq_true hdm
        generalize hv_eq : (D : Int) = v at hf
        cases hf with
        | done =>
          rw [evalEnv_zero]
        | @step f' v' _ c hf' hc =>
          have hveq : c + (B80 : Int) * v' = ((D % B80 : Nat) : Int) + (B80 : Int) * ((D / B80 : Nat) : Int) := by
            linarith
          have habs : |((D % B80 : Nat) : Int) - c| < (B80 : Int) := by
            have h1 : |((D % B80 : Nat) : Int)| ≤ (m : Int) := by
              rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact Int.ofNat_le.mpr hd_le
            have h2 : |((D % B80 : Nat) : Int) - c| ≤ |((D % B80 : Nat) : Int)| + |c| := abs_sub _ _
            linarith
          have hdiff : ((D % B80 : Nat) : Int) - c = 0 :=
            dvd_small_zero ⟨v' - ((D / B80 : Nat) : Int), by linarith⟩ habs
          have hc_eq : c = ((D % B80 : Nat) : Int) := by linarith
          have hv' : v' = ((D / B80 : Nat) : Int) := by
            have : (B80 : Int) * v' = (B80 : Int) * ((D / B80 : Nat) : Int) := by linarith
            exact mul_left_cancel₀ (ne_of_gt B80_pos) this
          rw [hv'] at hf'
          cases env with
          | nil => simp [evalEnv]
          | cons x xs =>
            have hx0 : 0 ≤ x := hnn.1 (Nat.eq_of_beq_eq_true hbit)
            have htail := checkTail_sound fuel xs (Nat.shiftRight nnMask 1) (D / B80) m f' hf' hm hnn.2 hchk
            simp only [evalEnv, hc_eq]
            exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) hx0) htail
theorem checkContra_sound {xs : List Int} {nVars nnMask : Nat} {acc : ZRow}
    (hvalid : ZValid (1 :: xs) acc)
    (hnn : NNEnv xs (Nat.shiftRight nnMask 1))
    (hchk : checkContra nVars nnMask acc.p acc.n acc.r = true) : False := by
  unfold checkContra at hchk
  cases hm_ok : Nat.ble (Nat.add (Nat.mul 2 acc.r) 1) B80 with
  | false => rw [hm_ok] at hchk; cases hchk
  | true =>
    rw [hm_ok] at hchk; dsimp only at hchk
    cases hvp : Nat.ble acc.n acc.p with
    | false => rw [hvp] at hchk; cases hchk
    | true =>
      rw [hvp] at hchk; dsimp only at hchk
      have hm_lt : 2 * (acc.r : Int) < (B80 : Int) := by
        have hle := Nat.le_of_ble_eq_true hm_ok
        simp only [Nat.add_eq, Nat.mul_eq] at hle
        omega
      have hnp : acc.n ≤ acc.p := Nat.le_of_ble_eq_true hvp
      set D := Nat.sub acc.p acc.n
      have hD_eq : ((acc.p : Int) - (acc.n : Int)) = (D : Int) := by
        dsimp [D]; omega
      rw [land_M80_eq, shiftRight_SH_eq] at hchk
      cases hd1 : Nat.ble 1 (D % B80) with
      | false => rw [hd1] at hchk; cases hchk
      | true =>
        rw [hd1] at hchk; dsimp only at hchk
        cases hdm : Nat.ble (D % B80) acc.r with
        | false => rw [hdm] at hchk; cases hchk
        | true =>
          rw [hdm] at hchk; dsimp only at hchk
          have hd_ge : 1 ≤ D % B80 := Nat.le_of_ble_eq_true hd1
          have hd_le : D % B80 ≤ acc.r := Nat.le_of_ble_eq_true hdm
          obtain ⟨f, hf, heval⟩ := hvalid
          rw [hD_eq] at hf
          have hdiv_eq : (D : Int) = ((D % B80 : Nat) : Int) + (B80 : Int) * ((D / B80 : Nat) : Int) := by
            have := Nat.mod_add_div D B80; zify at this ⊢; linarith
          generalize hv_eq : (D : Int) = v at hf
          cases hf with
          | done =>
            have hD0 : D = 0 := by omega
            rw [hD0] at hd_ge; simp at hd_ge
          | @step f' v' _ c hf' hc =>
            have hveq : c + (B80 : Int) * v' = ((D % B80 : Nat) : Int) + (B80 : Int) * ((D / B80 : Nat) : Int) := by
              linarith
            have habs : |((D % B80 : Nat) : Int) - c| < (B80 : Int) := by
              have h1 : |((D % B80 : Nat) : Int)| ≤ (acc.r : Int) := by
                rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact Int.ofNat_le.mpr hd_le
              have h2 : |((D % B80 : Nat) : Int) - c| ≤ |((D % B80 : Nat) : Int)| + |c| := abs_sub _ _
              linarith
            have hdiff : ((D % B80 : Nat) : Int) - c = 0 :=
              dvd_small_zero ⟨v' - ((D / B80 : Nat) : Int), by linarith⟩ habs
            have hc_eq : c = ((D % B80 : Nat) : Int) := by linarith
            have hv' : v' = ((D / B80 : Nat) : Int) := by
              have : (B80 : Int) * v' = (B80 : Int) * ((D / B80 : Nat) : Int) := by linarith
              exact mul_left_cancel₀ (ne_of_gt B80_pos) this
            rw [hv'] at hf'
            have htail := checkTail_sound nVars xs (Nat.shiftRight nnMask 1) (D / B80) acc.r f' hf' hm_lt hnn hchk
            simp only [evalEnv, hc_eq, mul_one] at heval
            have heval' : ((D % B80 : Nat) : Int) + evalEnv xs f' ≤ 0 := heval
            omega
def dropZ : Nat → List ZRow → List ZRow
  | 0, rs => rs
  | Nat.succ _, [] => []
  | Nat.succ k, _ :: rs => dropZ k rs
def runLeafAux (nVars nnMask : Nat) : Nat → List ZRow → Nat → ZRow → Bool
  | 0, _, _, acc => checkContra nVars nnMask acc.p acc.n acc.r
  | Nat.succ fuel, ctx, wpack, acc =>
    @Bool.casesOn (fun _ => Bool) (Nat.beq wpack 0)
      (let skip := Nat.land wpack 63
       let nb := Nat.land (Nat.shiftRight wpack 6) 15
       let bits := @Bool.casesOn (fun _ => Nat) (Nat.beq nb 15) (Nat.mul (Nat.add nb 1) 4) 128
       let rest0 := Nat.shiftRight wpack 10
       let w := Nat.land rest0 (Nat.sub (Nat.shiftLeft 1 bits) 1)
       let rest := Nat.shiftRight rest0 bits
       @List.casesOn ZRow (fun _ => Bool) (dropZ skip ctx) false fun row tail =>
         runLeafAux nVars nnMask fuel tail rest
           ⟨Nat.add acc.p (Nat.mul w row.p), Nat.add acc.n (Nat.mul w row.n), Nat.add acc.r (Nat.mul w row.r)⟩)
      (checkContra nVars nnMask acc.p acc.n acc.r)
def runLeaf (nVars nnMask : Nat) (ctx : List ZRow) (wpack : Nat) : Bool :=
  runLeafAux nVars nnMask 32 ctx wpack ⟨0, 0, 0⟩
def AllZ (env : List Int) : List ZRow → Prop
  | [] => True
  | r :: rs => ZValid env r ∧ AllZ env rs
theorem AllZ_drop {env : List Int} : ∀ (k : Nat) (rs : List ZRow), AllZ env rs → AllZ env (dropZ k rs)
  | 0, _, h => h
  | Nat.succ _, [], _ => True.intro
  | Nat.succ k, _ :: rs, ⟨_, hrs⟩ => AllZ_drop k rs hrs
theorem runLeafAux_sound {xs : List Int} {nVars nnMask : Nat} :
    ∀ (fuel : Nat) (ctx : List ZRow) (wpack : Nat) (acc : ZRow),
      AllZ (1 :: xs) ctx → ZValid (1 :: xs) acc →
      NNEnv xs (Nat.shiftRight nnMask 1) →
      runLeafAux nVars nnMask fuel ctx wpack acc = true → False
  | 0, _, _, acc, _, hacc, hnn, hok => by
    unfold runLeafAux at hok
    exact checkContra_sound hacc hnn hok
  | Nat.succ fuel, ctx, wpack, acc, hctx, hacc, hnn, hok => by
    unfold runLeafAux at hok
    cases hz : Nat.beq wpack 0 with
    | true =>
      rw [hz] at hok; dsimp only at hok
      exact checkContra_sound hacc hnn hok
    | false =>
      rw [hz] at hok; dsimp only at hok
      set skip := Nat.land wpack 63
      have hdrop := AllZ_drop skip ctx hctx
      cases hdl : dropZ skip ctx with
      | nil => rw [hdl] at hok; cases hok
      | cons row tail =>
        rw [hdl] at hok hdrop
        dsimp only at hok
        exact runLeafAux_sound fuel tail _ _ hdrop.2 (ZValid_addScale hacc hdrop.1) hnn hok
theorem runLeaf_sound {xs : List Int} {nVars nnMask : Nat} {ctx : List ZRow} {wpack : Nat}
    (hctx : AllZ (1 :: xs) ctx) (hnn : NNEnv xs (Nat.shiftRight nnMask 1))
    (hok : runLeaf nVars nnMask ctx wpack = true) : False :=
  runLeafAux_sound 32 ctx wpack ⟨0, 0, 0⟩ hctx (ZValid_zero _) hnn hok
def addTerm (acc : ZRow) (idx : Nat) (c : Int) : ZRow :=
  let sh := Nat.mul idx SH
  @Int.casesOn (fun _ => ZRow) c
    (fun k => ⟨Nat.add acc.p (Nat.shiftLeft k sh), acc.n, Nat.add acc.r k⟩)
    (fun k => let k' := Nat.succ k; ⟨acc.p, Nat.add acc.n (Nat.shiftLeft k' sh), Nat.add acc.r k'⟩)
def mkRow (ts : List (Nat × Int)) : ZRow :=
  @List.rec (Nat × Int) (fun _ => ZRow) ⟨0, 0, 0⟩
    (fun t _ ih => addTerm ih t.1 t.2) ts
def evalAt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, Nat.succ j => evalAt xs j
def termsVal (env : List Int) : List (Nat × Int) → Int
  | [] => 0
  | (idx, c) :: ts => c * evalAt env idx + termsVal env ts
private theorem fits_basis (idx : Nat) (c : Int) :
    Fits (B80 : Int) (fun j => if j = idx then c else 0) (c * (B80 : Int) ^ idx) c.natAbs := by
  induction idx with
  | zero =>
    have hfun : (fun j => if j = 0 then c else 0) = (fun j => match j with | 0 => c | _ + 1 => 0) := by
      funext j; cases j <;> rfl
    rw [hfun]
    simpa [Int.natAbs_eq] using Fits.step c (Fits.done (B := (B80 : Int)) (m := c.natAbs)) (by rw [Int.abs_eq_natAbs])
  | succ k ih =>
    have hfun : (fun j => if j = k + 1 then c else 0) =
        (fun j => match j with | 0 => 0 | j + 1 => if j = k then c else 0) := by
      funext j; cases j <;> simp
    rw [hfun]
    have hval : c * (B80 : Int) ^ (k + 1) = 0 + (B80 : Int) * (c * (B80 : Int) ^ k) := by ring
    rw [hval]
    exact Fits.step 0 ih (by simp)
private theorem evalEnv_basis (env : List Int) (idx : Nat) (c : Int) :
    evalEnv env (fun j => if j = idx then c else 0) = c * evalAt env idx := by
  induction env generalizing idx with
  | nil => simp [evalEnv, evalAt]
  | cons x xs ih =>
    cases idx with
    | zero => simp [evalEnv, evalAt, evalEnv_zero]
    | succ k => simp [evalEnv, evalAt, ih]
private theorem shiftLeft_mul_SH (k idx : Nat) :
    ((Nat.shiftLeft k (Nat.mul idx SH) : Nat) : Int) = (k : Int) * (B80 : Int) ^ idx := by
  have h1 : B80 = 2 ^ SH := by decide
  change ((k <<< (idx * SH) : Nat) : Int) = (k : Int) * (B80 : Int) ^ idx
  rw [Nat.shiftLeft_eq, h1, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← pow_mul, mul_comm SH idx]
private theorem fits_mkRow (env : List Int) (ts : List (Nat × Int)) :
    ∃ f : Nat → Int,
      Fits (B80 : Int) f (((mkRow ts).p : Int) - ((mkRow ts).n : Int)) (mkRow ts).r ∧
      evalEnv env f = termsVal env ts := by
  induction ts with
  | nil =>
    exact ⟨fun _ => 0, by simpa [mkRow] using Fits.done (B := (B80 : Int)) (m := 0), evalEnv_zero env⟩
  | cons t ts ih =>
    rcases t with ⟨idx, c⟩
    obtain ⟨f, hf, hev⟩ := ih
    refine ⟨fun j => f j + (if j = idx then c else 0), ?_, ?_⟩
    · have hcomb := hf.add (fits_basis idx c)
      change Fits (B80 : Int) _ _ _ at hcomb
      have heq : mkRow ((idx, c) :: ts) = addTerm (mkRow ts) idx c := rfl
      rw [heq]
      cases c with
      | ofNat k =>
        dsimp only [addTerm]
        have hnat : (Int.ofNat k).natAbs = k := rfl
        rw [hnat] at hcomb
        have hv : (((mkRow ts).p : Int) - ((mkRow ts).n : Int)) + (Int.ofNat k) * (B80 : Int) ^ idx =
            ((Nat.add (mkRow ts).p (Nat.shiftLeft k (Nat.mul idx SH)) : Nat) : Int) - ((mkRow ts).n : Int) := by
          rw [Nat.add_eq, Nat.cast_add, shiftLeft_mul_SH, Int.ofNat_eq_natCast]; ring
        rw [hv] at hcomb
        exact hcomb
      | negSucc k =>
        dsimp only [addTerm]
        have hnat : (Int.negSucc k).natAbs = Nat.succ k := rfl
        rw [hnat] at hcomb
        have hneg : Int.negSucc k = -((Nat.succ k : Nat) : Int) := rfl
        have hv : (((mkRow ts).p : Int) - ((mkRow ts).n : Int)) + (Int.negSucc k) * (B80 : Int) ^ idx =
            ((mkRow ts).p : Int) - ((Nat.add (mkRow ts).n (Nat.shiftLeft (Nat.succ k) (Nat.mul idx SH)) : Nat) : Int) := by
          rw [hneg, Nat.add_eq, Nat.cast_add, shiftLeft_mul_SH]; ring
        rw [hv] at hcomb
        exact hcomb
    · rw [evalEnv_add, hev, evalEnv_basis, termsVal]; ring
theorem mkRow_valid {env : List Int} {ts : List (Nat × Int)} (h : termsVal env ts ≤ 0) :
    ZValid env (mkRow ts) := by
  obtain ⟨f, hf, hev⟩ := fits_mkRow env ts
  exact ⟨f, hf, by rw [hev]; exact h⟩
def zzDec (n : Nat) : Int :=
  @Bool.casesOn (fun _ => Int) (Nat.beq (Nat.land n 1) 0)
    (Int.negSucc (Nat.shiftRight n 1))
    (Int.ofNat (Nat.shiftRight n 1))
end Core
end ProximityPrize.SubmissionBinaryLower.ZCert76
namespace ProximityPrize.SubmissionBinaryLower.ZCert76
open ProximityPrize.SubmissionBinaryLower.ube.ubf
section TreeAndEven53
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
inductive ZTree where
  | L (w : Nat) : ZTree
  | B2 (op : Nat) (t : Int) (a b : ZTree) : ZTree
  | B3 (op : Nat) (t : Int) (a b c : ZTree) : ZTree
  | B4 (op : Nat) (a b c d : ZTree) : ZTree
  | B5 (op : Nat) (a b c d e : ZTree) : ZTree
  | B7 (op : Nat) (a b c d e f g : ZTree) : ZTree
  | B8 (op : Nat) (a b c d e f g h : ZTree) : ZTree
/-- Non-negative variable mask for the 15 base variables (indices 1..15):
    k(1) and w(4) are FREE (0); r(2),e(3),a(5),ae(6),H(7),G(8),c(9),b(10),v(11),i(12),p(13),T(14),u(15) are NONNEG (1). -/
def NN_EVEN : Nat := 0b1111111111101100
def r_hH   : ZRow := mkRow [(0, 16), (7, -1)]
def r_he2  : ZRow := mkRow [(0, -1), (3, 1)]
def r_hv2  : ZRow := mkRow [(0, -1), (12, 1), (11, 1)]
def r_hK   : ZRow := mkRow [(12, -1), (1, -1)]
def r_hs   : ZRow := mkRow [(4, 2), (2, -1), (12, -6), (1, -4)]
def r_bi   : ZRow := mkRow [(10, 1), (12, -1)]
def r_so   : ZRow := mkRow [(11, 4), (12, -3), (10, 1), (1, -2), (4, 1)]
def r_lim  : ZRow := mkRow [(0, -1), (5, 1), (2, -2), (12, -1)]
def r_olim : ZRow := mkRow [(6, 1), (2, -2), (12, -2)]
def r_flr  : ZRow := mkRow [(0, -34), (1, 8), (4, -4), (12, -31), (5, 1), (3, 1), (13, -1)]
def r_re   : ZRow := mkRow [(3, 1), (2, -1)]
def r_um   : ZRow := mkRow [(0, -1), (15, 1)]
def r_ut   : ZRow := mkRow [(15, 2), (14, -1)]
def r_uv   : ZRow := mkRow [(0, -1), (11, 1), (15, 1)]
def r_av   : ZRow := mkRow [(11, 1), (15, 3), (5, -1)]
def r_uk   : ZRow := mkRow [(15, 1), (1, -1), (12, -1)]
def r_ur   : ZRow := mkRow [(15, 2), (2, -1), (12, -1)]
def r_ue   : ZRow := mkRow [(3, 1), (15, 1), (2, -1), (12, -1)]
def r_ya   : ZRow := mkRow [(6, 1), (5, -1)]
def r_ay   : ZRow := mkRow [(0, -1), (5, 1), (6, -1)]
def r_cm   : ZRow := mkRow [(8, 1), (7, -1), (9, -1)]
def r_rb   : ZRow := mkRow [(0, -170), (1, 40), (4, -20), (12, -155), (2, -40), (13, -3), (14, -24), (15, -12)]
def ubaBaseRows (P : Int) : List ZRow :=
  let levRows := if P == 2048 then [mkRow [(0, 2048), (7, -1)]]
                 else [mkRow [(0, -P), (7, 1)], mkRow [(0, P), (7, -1)]]
  levRows ++ [r_hH, r_he2, r_hv2, r_hK, r_hs, r_bi, r_so, r_lim, r_olim, r_flr,
              r_re, r_um, r_ut, r_uv, r_av, r_uk, r_ur, r_ue, r_ya, r_ay, r_cm, r_rb]
def r_G0   : ZRow := mkRow [(8, 1)]
def r_z_hw : ZRow := mkRow [(4, 1), (2, -1), (12, -1)]
def r_nG1  : ZRow := mkRow [(0, -1), (3, 1), (12, 1), (11, 1)]
def r_nG2  : ZRow := mkRow [(3, 1), (11, 2), (15, 2), (2, -1)]
def r_nG3  : ZRow := mkRow [(3, 1), (11, 2), (2, -1), (4, 1), (12, -1)]
def r_nG4  : ZRow := mkRow [(11, 2), (1, -1), (12, -1)]
def r_nG5  : ZRow := mkRow [(1, -1), (4, -1), (12, -1)]
def r_nG6  : ZRow := mkRow [(4, 2), (12, -2), (5, -1)]
def zeroExtraRows : List ZRow := [r_G0, r_z_hw, r_nG1, r_nG2, r_nG3, r_nG4, r_nG5, r_nG6]
def r_hg   : ZRow := mkRow [(7, 1), (8, -1)]
def r_ie   : ZRow := mkRow [(12, 1), (11, 1), (3, -1)]
def smallExtraRows : List ZRow := [r_hg, r_ie, r_z_hw]
def r_hw   : ZRow := mkRow [(0, 1), (2, 1), (4, -1)]
def r_heqp : ZRow := mkRow [(4, 1), (8, -2), (5, -1), (2, 1)]
def r_heqm : ZRow := mkRow [(4, -1), (8, 2), (5, 1), (2, -1)]
def r_hw2  : ZRow := mkRow [(4, 1), (2, -2), (12, -1), (11, 4)]
def r_hw5  : ZRow := mkRow [(0, -2), (4, 5), (8, -4), (2, -4), (3, 2), (12, -5)]
def r_pk1  : ZRow := mkRow [(5, 3), (12, -3), (3, 1), (2, -6), (8, 4)]
def r_pk2  : ZRow := mkRow [(3, 1), (10, 2), (1, -2), (4, 1), (12, -4), (11, 4), (5, -1)]
def r_pk3  : ZRow := mkRow [(0, -104), (1, 40), (4, -20), (12, -155), (2, -40), (13, -3), (14, -24), (15, -12)]
def mainExtraRows : List ZRow := [r_hg, r_ie, r_hw, r_heqp, r_heqm, r_hw2, r_hw5, r_pk1, r_pk2, r_pk3]
def r_v0   : ZRow := mkRow [(11, 1)]
def r_v1p  : ZRow := mkRow [(0, -1), (11, 1)]
def r_v1m  : ZRow := mkRow [(0, 1), (11, -1)]
def r_a1p  : ZRow := mkRow [(0, -1), (5, 1)]
def r_a1m  : ZRow := mkRow [(0, 1), (5, -1)]
def r_r1   : ZRow := mkRow [(0, 1), (2, -1)]
def r_2kw4 : ZRow := mkRow [(0, 4), (1, -2), (4, 1)]
def r_T0   : ZRow := mkRow [(14, 1)]
def r_u0   : ZRow := mkRow [(15, 1)]
def r_e0   : ZRow := mkRow [(3, 1)]
def r_r2   : ZRow := mkRow [(0, 2), (2, -1)]
def r_w0   : ZRow := mkRow [(4, 1)]
def r_u1   : ZRow := mkRow [(0, 1), (15, -1)]
def r_T2   : ZRow := mkRow [(0, 2), (14, -1)]
def r_a3   : ZRow := mkRow [(0, 3), (5, -1)]
def r_ri2  : ZRow := mkRow [(0, 2), (2, -1), (12, -1)]
def r_ki1  : ZRow := mkRow [(0, 1), (1, -1), (12, -1)]
def r_fix2 : ZRow := mkRow [(1, 40), (4, -20), (5, 5), (3, 5), (14, -18), (15, 10), (13, -1)]
def r_c67  : ZRow := mkRow [(0, -28), (1, 40), (4, -20), (5, 5), (3, 5), (14, -4), (15, 10), (12, 48), (13, -1)]
def r_wpos : ZRow := mkRow [(4, -1)]
def r_wm1  : ZRow := mkRow [(0, 1), (4, 1)]
def r_vkw  : ZRow := mkRow [(11, 1), (1, -1), (4, -1)]
def r_c0p  : ZRow := mkRow [(1, 1), (2, -1), (4, 1)]
def r_c0m  : ZRow := mkRow [(1, -1), (2, 1), (4, -1)]
def r_c1   : ZRow := mkRow [(7, 1), (1, -2), (2, 2), (4, -2)]
def r_c2   : ZRow := mkRow [(7, 1), (1, 2), (2, -2), (4, 2)]
def r_ngp0 : ZRow := mkRow [(0, -33), (1, 8), (4, -4), (5, 1), (3, 1), (12, -31)]
def r_ngp2 : ZRow := mkRow [(0, -104), (1, 40), (4, -20), (5, 15), (3, 5), (2, -40), (13, -3), (12, -93)]
def r_s66  : ZRow := mkRow [(4, 5), (8, -4), (2, -4), (12, -7), (14, -2)]
def r_GHp  : ZRow := mkRow [(8, 1), (7, -1)]
def r_GHm  : ZRow := mkRow [(8, -1), (7, 1)]
def r_G2Hp : ZRow := mkRow [(8, 1), (7, -2)]
def r_G2Hm : ZRow := mkRow [(8, -1), (7, 2)]
def r_cGp  : ZRow := mkRow [(9, 1), (8, -1)]
def r_cGm  : ZRow := mkRow [(9, -1), (8, 1)]
def r_G3Hp : ZRow := mkRow [(8, 1), (7, -3)]
def r_G3Hm : ZRow := mkRow [(8, -1), (7, 3)]
def r_2G3c : ZRow := mkRow [(8, 2), (9, -3)]
def r_4HG  : ZRow := mkRow [(7, 4), (8, -1)]
def r_4Hc  : ZRow := mkRow [(7, 4), (9, -1)]
def r_kaw  : ZRow := mkRow [(1, 1), (5, -1), (4, 2)]
def r_awk  : ZRow := mkRow [(0, 1), (5, 1), (4, -2), (1, -1)]
def r_r2w  : ZRow := mkRow [(2, 1), (4, 2), (5, -2)]
def r_ucJ2 : ZRow := mkRow [(0, -76), (1, 40), (4, -20), (5, -10), (3, 5), (12, -2), (11, -20), (13, -2)]
def r_ucJ3 : ZRow := mkRow [(0, -76), (1, 40), (4, 60), (5, -30), (3, 5), (12, -42), (13, -2)]
def r_ucJ4 : ZRow := mkRow [(0, -76), (1, 40), (4, -20), (5, 30), (3, 5), (12, -42), (2, -60), (13, -2)]
def r_ucJ5 : ZRow := mkRow [(0, -46), (1, 40), (4, 100), (5, -80), (3, 5), (12, -42), (2, 40), (13, -2)]
def r_ucJ6 : ZRow := mkRow [(0, -36), (1, 40), (4, 80), (5, -70), (3, 5), (12, -42), (2, 40), (13, -2)]
def r_a_le1 : ZRow := mkRow [(0, -1), (5, 1)]
def r_a_ge2 : ZRow := mkRow [(0, 2), (5, -1)]
def r_ucM3 : ZRow := mkRow [(0, -66), (1, 40), (4, -20), (5, -10), (3, 50), (12, -2), (11, -20), (13, -2)]
def r_ucM4a: ZRow := mkRow [(0, -66), (1, 40), (4, 60), (5, -30), (3, 30), (12, -42), (13, -2)]
def r_ucM4b: ZRow := mkRow [(0, -66), (1, 40), (4, 20), (5, -10), (3, 30), (12, -42), (2, -20), (13, -2)]
def r_ucM5 : ZRow := mkRow [(0, -66), (1, 40), (4, -20), (5, 30), (3, 50), (12, -42), (2, -60), (13, -2)]
def r_ucM6 : ZRow := mkRow [(0, -396), (1, 240), (4, 120), (5, -40), (3, 200), (12, -272), (2, -160), (13, -12)]
def r_ucM7 : ZRow := mkRow [(0, -772), (1, 480), (4, 160), (5, -40), (3, 400), (12, -504), (2, -320), (13, -24)]
def r_z67_2 : ZRow := mkRow [(0, -76), (1, 40), (4, -20), (5, -10), (3, 50), (12, -2), (11, -20), (13, -2)]
def r_z67_3a: ZRow := mkRow [(0, -76), (1, 40), (4, 60), (5, -30), (3, 30), (12, -42), (13, -2)]
def r_z67_3b: ZRow := mkRow [(0, -76), (1, 40), (4, 20), (5, -10), (3, 30), (12, -42), (2, -20), (13, -2)]
def r_z67_4 : ZRow := mkRow [(0, -76), (1, 40), (4, -20), (5, 30), (3, 50), (12, -42), (2, -60), (13, -2)]
def r_z67_5 : ZRow := mkRow [(0, -456), (1, 240), (4, 120), (5, -40), (3, 200), (12, -272), (2, -160), (13, -12)]
def r_z67_6 : ZRow := mkRow [(0, -892), (1, 480), (4, 160), (5, -40), (3, 400), (12, -504), (2, -320), (13, -24)]
def r_ubv_a : ZRow := mkRow [(2, -2), (4, 1), (3, -1), (5, 1)]                       -- 0 ≤ 2r-w+e-a
def r_ubv_b : ZRow := mkRow [(0, -1), (3, 2), (11, 1), (12, -2), (2, -2), (4, 1), (5, 1)] -- 3e+v-2i ≤ 2r-w+1+e-a
def r_ubv_c : ZRow := mkRow [(0, -51), (1, 40), (4, 0), (5, 10), (3, 0), (12, -42), (2, -40), (13, -2)]
def r_ubv_d : ZRow := mkRow [(0, 2), (3, -3), (11, -1), (12, 2)]                     -- 2 ≤ 3e+v-2i
def r_ubv_e : ZRow := mkRow [(0, 1), (2, 2), (4, -1), (3, -2), (5, -1), (11, -1), (12, 2)] -- 2r-w+1+e-a ≤ 3e+v-2i
def r_ubv_f : ZRow := mkRow [(0, -31), (1, 40), (4, -20), (5, -10), (3, -40), (12, -2), (11, -20), (13, -2)]
def r_ubv_g : ZRow := mkRow [(0, 1), (2, 2), (4, -1), (3, 1), (5, -1)]               -- 2r-w+1+e-a ≤ 0
def r_ubv_h : ZRow := mkRow [(0, -1), (3, 3), (11, 1), (12, -2)]                     -- 3e+v-2i ≤ 1
def r_ubv_i : ZRow := mkRow [(0, -25), (1, 40), (4, -20), (5, 5), (3, 40), (12, -21), (13, -1)]
def r_ueM_c : ZRow := mkRow [(0, -41), (1, 40), (5, 10), (12, -42), (2, -40), (13, -2)]
def r_ueM_f : ZRow := mkRow [(0, -21), (1, 40), (4, -20), (5, -10), (3, -40), (12, -2), (11, -20), (13, -2)]
inductive EvenField where
  | zero | small | main
  deriving DecidableEq
def pushRows : List ZRow → List ZRow → List ZRow
  | [], ctx => ctx
  | r :: rs, ctx => r :: pushRows rs ctx
theorem AllZ_push {env : List Int} : ∀ {rs ctx : List ZRow}, AllZ env rs → AllZ env ctx → AllZ env (pushRows rs ctx)
  | [], _, _, hctx => hctx
  | _ :: _, _, ⟨hr, hrs⟩, hctx => ⟨hr, AllZ_push hrs hctx⟩
def checkEvenTree (fld : EvenField) (ctx : List ZRow) : ZTree → Bool
  | .L w => runLeaf 15 NN_EVEN ctx w
  | .B2 op t a b =>
    if op < 15 then
      let idx := Nat.add op 1
      checkEvenTree fld (mkRow [(0, -t), (idx, 1)] :: ctx) a &&
      checkEvenTree fld (mkRow [(0, t + 1), (idx, -1)] :: ctx) b
    else if op == 30 then -- ubS h.q.hp: r-e ≤ 2t ∨ 2t+2 ≤ r-e
      checkEvenTree fld (mkRow [(0, -(2 * t)), (2, 1), (3, -1)] :: ctx) a &&
      checkEvenTree fld (mkRow [(0, 2 * t + 2), (2, -1), (3, 1)] :: ctx) b
    else if op == 31 then -- ubS ae: ae ≤ 2t ∨ 2t+2 ≤ ae
      checkEvenTree fld (mkRow [(0, -(2 * t)), (6, 1)] :: ctx) a &&
      checkEvenTree fld (mkRow [(0, 2 * t + 2), (6, -1)] :: ctx) b
    else if op == 32 then -- ubS modT: T-2u ≤ 4t ∨ 4t+4 ≤ T-2u
      checkEvenTree fld (mkRow [(0, -(4 * t)), (14, 1), (15, -2)] :: ctx) a &&
      checkEvenTree fld (mkRow [(0, 4 * t + 4), (14, -1), (15, 2)] :: ctx) b
    else if op == 33 then -- h.vCases
      checkEvenTree fld (r_v0 :: ctx) a &&
      checkEvenTree fld (pushRows [r_v1p, r_v1m, r_a1p, r_a1m, r_r1, r_2kw4, r_T0, r_u0] ctx) b
    else if op == 34 then -- h.uCases
      checkEvenTree fld (r_u0 :: ctx) a &&
      checkEvenTree fld (pushRows [r_u1, r_T2, r_a3, r_ri2, r_ki1] ctx) b
    else if op == 35 then -- h.fix
      checkEvenTree fld (r_T0 :: ctx) a &&
      checkEvenTree fld (pushRows [r_T2, r_v0, r_fix2] ctx) b
    else if op == 36 then -- h.cash67
      checkEvenTree fld (r_T0 :: ctx) a &&
      checkEvenTree fld (pushRows [r_T2, r_c67] ctx) b
    else if op == 40 then -- ubV hb0 (H ∣ 2*(k-r+w))
      checkEvenTree fld (mkRow [(1, 2), (2, -2), (4, 2), (7, -t)] :: ctx) a &&
      checkEvenTree fld (mkRow [(1, -2), (2, 2), (4, -2), (7, t + 1)] :: ctx) b
    else if op == 41 && fld == .zero then -- h.neg hz
      checkEvenTree fld (r_wpos :: ctx) a &&
      checkEvenTree fld (pushRows [r_wm1, r_vkw] ctx) b
    else if op == 42 && fld == .zero then -- h.vCases + hz.hv
      checkEvenTree fld (r_v0 :: ctx) a &&
      checkEvenTree fld (pushRows [r_v1p, r_v1m, r_a1p, r_a1m, r_r1, r_2kw4, r_T0, r_u0, r_e0, r_r2, r_w0] ctx) b
    else false
  | .B3 op t a b c =>
    if op == 0 && fld == .zero then -- cost
      checkEvenTree fld (pushRows [r_c0p, r_c0m] ctx) a &&
      checkEvenTree fld (r_c1 :: ctx) b &&
      checkEvenTree fld (r_c2 :: ctx) c
    else if op == 1 && fld == .main then -- high.step66 t
      checkEvenTree fld (r_s66 :: ctx) a &&
      checkEvenTree fld (mkRow [(0, -(4 * t)), (5, 1)] :: ctx) b &&
      checkEvenTree fld (mkRow [(0, 4 * t + 4), (5, -1)] :: ctx) c
    else if op == 2 && fld == .zero then -- h.noGPay
      checkEvenTree fld (r_ngp0 :: ctx) a &&
      checkEvenTree fld (pushRows [r_T2, r_fix2] ctx) b &&
      checkEvenTree fld (r_ngp2 :: ctx) c
    else false
  | .B4 op a b c d =>
    if op == 0 && fld != .zero then -- h.bucket
      checkEvenTree fld (pushRows [r_GHp, r_GHm] ctx) a &&
      checkEvenTree fld (pushRows [r_G2Hp, r_G2Hm, r_cGp, r_cGm] ctx) b &&
      checkEvenTree fld (pushRows [r_G3Hp, r_G3Hm, r_2G3c] ctx) c &&
      checkEvenTree fld (pushRows [r_4HG, r_4Hc] ctx) d
    else if op == 1 && fld == .main then -- h.ueM
      checkEvenTree fld (pushRows [r_T2, r_fix2] ctx) a &&
      checkEvenTree fld (r_a_le1 :: ctx) b &&
      checkEvenTree fld (pushRows [r_T0, r_a_ge2, r_ubv_b, r_ueM_c] ctx) c &&
      checkEvenTree fld (pushRows [r_T0, r_a_ge2, r_ubv_e, r_ueM_f] ctx) d
    else false
  | .B5 op a b c d e =>
    if op == 0 && fld == .main then -- h.ubv
      checkEvenTree fld (pushRows [r_T2, r_fix2] ctx) a &&
      checkEvenTree fld (pushRows [r_T0, r_ubv_a, r_ubv_b, r_ubv_c] ctx) b &&
      checkEvenTree fld (pushRows [r_T0, r_ubv_d, r_ubv_e, r_ubv_f] ctx) c &&
      checkEvenTree fld (pushRows [r_T0, r_ubv_g, r_ubv_h, r_ubv_i, r_ubv_c] ctx) d &&
      checkEvenTree fld (pushRows [r_T0, r_ubv_g, r_ubv_h, r_ubv_i, r_ubv_f] ctx) e
    else false
  | .B7 op a b c d e f g =>
    if op == 0 && fld == .zero then -- h.ucJ
      checkEvenTree fld (pushRows [r_T2, r_fix2] ctx) a &&
      checkEvenTree fld (pushRows [r_T0, r_kaw] ctx) b &&
      checkEvenTree fld (pushRows [r_T0, r_awk, r_r2w, r_ucJ2] ctx) c &&
      checkEvenTree fld (pushRows [r_T0, r_awk, r_r2w, r_ucJ3] ctx) d &&
      checkEvenTree fld (pushRows [r_T0, r_awk, r_r2w, r_ucJ4] ctx) e &&
      checkEvenTree fld (pushRows [r_T0, r_awk, r_r2w, r_ucJ5] ctx) f &&
      checkEvenTree fld (pushRows [r_T0, r_awk, r_r2w, r_ucJ6] ctx) g
    else if op == 1 && fld == .zero then -- h.zero67
      checkEvenTree fld (r_T2 :: ctx) a &&
      checkEvenTree fld (r_kaw :: ctx) b &&
      checkEvenTree fld (r_z67_2 :: ctx) c &&
      checkEvenTree fld (pushRows [r_z67_3a, r_z67_3b] ctx) d &&
      checkEvenTree fld (r_z67_4 :: ctx) e &&
      checkEvenTree fld (r_z67_5 :: ctx) f &&
      checkEvenTree fld (r_z67_6 :: ctx) g
    else false
  | .B8 op a b c d e f g h =>
    if op == 0 && fld == .zero then -- h.ucM
      checkEvenTree fld (r_T2 :: ctx) a &&
      checkEvenTree fld (r_kaw :: ctx) b &&
      checkEvenTree fld (r_a_le1 :: ctx) c &&
      checkEvenTree fld (r_ucM3 :: ctx) d &&
      checkEvenTree fld (pushRows [r_ucM4a, r_ucM4b] ctx) e &&
      checkEvenTree fld (r_ucM5 :: ctx) f &&
      checkEvenTree fld (r_ucM6 :: ctx) g &&
      checkEvenTree fld (r_ucM7 :: ctx) h
    else false
def evenGoalRow (d : Line53) (useJ : Bool) : ZRow :=
  let de := if useJ then d.e + d.j else d.e
  mkRow [(0, 1), (1, d.k), (2, d.r), (3, de), (4, d.w), (6, d.a), (8, d.g),
         (9, d.c), (10, d.b - d.n), (11, d.v), (12, d.n), (13, d.p),
         (14, 2 * d.a + d.t), (15, -d.r - d.w - 2 * d.a)]
def checkEvenRules53 (P : Int) (d : Line53) (tz ts tm : ZTree) : Bool :=
  let base := ubaBaseRows P
  checkEvenTree .zero  (evenGoalRow d false :: pushRows zeroExtraRows base) tz &&
  checkEvenTree .small (evenGoalRow d true  :: pushRows smallExtraRows base) ts &&
  checkEvenTree .main  (evenGoalRow d true  :: pushRows mainExtraRows base) tm
private theorem nnEnv_even {k r e w a H G c b v i p T u : Int}
    (hr : 0 ≤ r) (he : 0 ≤ e) (ha : 0 ≤ a) (hae : 0 ≤ a - a % 2)
    (hH : 0 ≤ H) (hG : 0 ≤ G) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hv : 0 ≤ v) (hi : 0 ≤ i) (hp : 0 ≤ p) (hT : 0 ≤ T) (hu : 0 ≤ u) :
    NNEnv [k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u] (Nat.shiftRight NN_EVEN 1) := by
  refine ⟨fun h => absurd h (by decide), fun _ => hr, fun _ => he,
          fun h => absurd h (by decide), fun _ => ha, fun _ => hae,
          fun _ => hH, fun _ => hG, fun _ => hc, fun _ => hb, fun _ => hv, fun _ => hi,
          fun _ => hp, fun _ => hT, fun _ => hu, trivial⟩
private theorem allZ_ubaBase {k r e w a H G c b v i p T u z L xT P : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (lev : ubJ P H) :
    AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u] (ubaBaseRows P) := by
  obtain ⟨re, un, um, ut, uv, av, uk, ur, ue, yn, ya, ay, cm, rb⟩ := h.basics
  have hH := h.q.hH
  have he2 := h.q.he.2
  have hv2 := h.q.hv.2
  have hK := h.q.hK
  have hs := h.q.hs
  have bi := h.bi
  have so := h.so
  have lim := h.limit
  have olim := h.oddLimit
  have flr := h.pay.floor
  have hrest : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u]
      [r_hH, r_he2, r_hv2, r_hK, r_hs, r_bi, r_so, r_lim, r_olim, r_flr,
       r_re, r_um, r_ut, r_uv, r_av, r_uk, r_ur, r_ue, r_ya, r_ay, r_cm, r_rb] := by
    refine ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
  unfold ubaBaseRows
  unfold ubJ at lev
  by_cases hP : P = 2048
  · subst hP
    simp only [↓reduceIte] at lev
    simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hrest⟩
  · have hPb : (P == 2048) = false := beq_false_of_ne hP
    simp only [hPb, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    simp only [hP, ↓reduceIte] at lev
    exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
           mkRow_valid (by simp [termsVal, evalAt]; omega), hrest⟩
private theorem checkEvenTree_sound {k r e w a H G c b v i p T u : Int} {fld : EvenField}
    (h : uba k r e w a H G c b v i p T u 0 0 0)
    (hb0 : H ∣ 2 * (k - r + w))
    (hG0 : 0 ≤ G)
    (hfld : match fld with
      | .zero  => G = 0 ∧ Zero53 k r e w v i ∧ Mode53.even.zero H (k - r + w) 0 0 0 0
      | .small => H ≤ G
      | .main  => EvenHigh66 k r e w a H G b v i T)
    (tree : ZTree) :
    ∀ (ctx : List ZRow),
      AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u] ctx →
      checkEvenTree fld ctx tree = true → False := by
  have hnn : NNEnv [k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u] (Nat.shiftRight NN_EVEN 1) := by
    obtain ⟨_, un, _, _, _, _, _, _, _, yn, _, _, _, _⟩ := h.basics
    exact nnEnv_even h.q.hr h.q.he.1 h.q.ha yn (by have := h.q.hH; omega) hG0
      h.q.hc h.b0 h.q.hv.1 h.q.hi h.pay.pos h.pay.pole.1 un
  induction tree with
  | L wpack =>
    intro ctx hctx hok
    exact runLeaf_sound hctx hnn hok
  | B2 op t ta tb iha ihb =>
    intro ctx hctx hok
    unfold checkEvenTree at hok
    by_cases h0 : op < 15
    · simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok
      set idx := Nat.add op 1
      rcases le_or_gt (evalAt [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u] idx) t with hle | hgt
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h30 : (op == 30) = true
    · simp only [h30, ↓reduceIte, Bool.and_eq_true] at hok
      rcases ubS h.q.hp (by decide) t with h1 | h2
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h30, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h31 : (op == 31) = true
    · simp only [h31, ↓reduceIte, Bool.and_eq_true] at hok
      rcases byA74 a t with h1 | h2
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h31, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h32 : (op == 32) = true
    · simp only [h32, ↓reduceIte, Bool.and_eq_true] at hok
      rcases ubS h.modT (by decide) t with h1 | h2
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h32, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h33 : (op == 33) = true
    · simp only [h33, ↓reduceIte, Bool.and_eq_true] at hok
      rcases h.vCases with h1 | ⟨h1, h2, h3, h4, h5, h6⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h33, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h34 : (op == 34) = true
    · simp only [h34, ↓reduceIte, Bool.and_eq_true] at hok
      rcases h.uCases with h1 | ⟨h1, h2, h3, h4, h5⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h34, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h35 : (op == 35) = true
    · simp only [h35, ↓reduceIte, Bool.and_eq_true] at hok
      rcases h.fix with h1 | ⟨h1, h2, h3⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h35, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h36 : (op == 36) = true
    · simp only [h36, ↓reduceIte, Bool.and_eq_true] at hok
      rcases h.cash67 with h1 | ⟨h1, h2⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h36, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h40 : (op == 40) = true
    · simp only [h40, ↓reduceIte, Bool.and_eq_true] at hok
      rcases ubV hb0 (by have := h.q.hH; omega) t with h1 | h2
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; linarith), hctx⟩
      · apply ihb _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; linarith), hctx⟩
    simp only [h40, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h41 : ((op == 41) && (fld == .zero)) = true
    · simp only [h41, ↓reduceIte, Bool.and_eq_true] at hok
      have hfz : fld = .zero := by simp at h41; exact h41.2
      subst hfz
      rcases hfld with ⟨hGe, hz, _⟩
      subst hGe
      rcases h.neg hz with h1 | ⟨h1, h2⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h41, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h42 : ((op == 42) && (fld == .zero)) = true
    · simp only [h42, ↓reduceIte, Bool.and_eq_true] at hok
      have hfz : fld = .zero := by simp at h42; exact h42.2
      subst hfz
      rcases hfld with ⟨hGe, hz, _⟩
      subst hGe
      rcases h.vCases with h1 | ⟨h1, h2, h3, h4, h5, h6⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · obtain ⟨he0, hr2, hw0, _⟩ := hz.hv h1
        apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h42, Bool.false_eq_true, ↓reduceIte] at hok
  | B3 op t ta tb tc iha ihb ihc =>
    intro ctx hctx hok
    unfold checkEvenTree at hok
    by_cases h0 : ((op == 0) && (fld == .zero)) = true
    · simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok
      have hfz : fld = .zero := by simp at h0; exact h0.2
      subst hfz
      rcases hfld with ⟨hGe, _, hcost⟩
      change k - r + w = 0 ∨ H ≤ 2 * (k - r + w) ∨ 2 * (k - r + w) ≤ -H at hcost
      rcases hcost with hc | hc | hc
      · apply iha _ _ hok.1.1
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihb _ _ hok.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihc _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h1 : ((op == 1) && (fld == .main)) = true
    · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hok
      have hfm : fld = .main := by simp at h1; exact h1.2
      subst hfm
      rcases hfld.step66 t h.q.hi h.q.he.1 h.pay.pole.1 with hs | hs | hs
      · apply iha _ _ hok.1.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihc _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : ((op == 2) && (fld == .zero)) = true
    · simp only [h2, ↓reduceIte, Bool.and_eq_true] at hok
      have hfz : fld = .zero := by simp at h2; exact h2.2
      subst hfz
      rcases hfld with ⟨hGe, _, _⟩
      subst hGe
      rcases h.noGPay with h0 | ⟨h1, h2⟩ | h3
      · apply iha _ _ hok.1.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihc _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
  | B4 op ta tb tc td iha ihb ihc ihd =>
    intro ctx hctx hok
    unfold checkEvenTree at hok
    by_cases h0 : ((op == 0) && (fld != .zero)) = true
    · simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok
      have hhg : H ≤ G := by
        cases fld with
        | zero => simp at h0
        | small => exact hfld
        | main => exact hfld.hi
      rcases h.bucket hhg with hb | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩
      · apply iha _ _ hok.1.1.1
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihb _ _ hok.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihc _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihd _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h1 : ((op == 1) && (fld == .main)) = true
    · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hok
      have hfm : fld = .main := by simp at h1; exact h1.2
      subst hfm
      rcases h.ueM hfld.toHigh53 with ⟨h1, h2⟩ | h1 | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · apply iha _ _ hok.1.1.1
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihb _ _ hok.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihc _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihd _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
  | B5 op ta tb tc td te iha ihb ihc ihd ihe =>
    intro ctx hctx hok
    unfold checkEvenTree at hok
    by_cases h0 : ((op == 0) && (fld == .main)) = true
    · simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok
      have hfm : fld = .main := by simp at h0; exact h0.2
      subst hfm
      rcases h.ubv hfld.toHigh53 with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · apply iha _ _ hok.1.1.1.1
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihb _ _ hok.1.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihc _ _ hok.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihd _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihe _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
  | B7 op ta tb tc td te tf tg iha ihb ihc ihd ihe ihf ihg =>
    intro ctx hctx hok
    unfold checkEvenTree at hok
    by_cases h0 : ((op == 0) && (fld == .zero)) = true
    · simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok
      have hfz : fld = .zero := by simp at h0; exact h0.2
      subst hfz
      rcases hfld with ⟨hGe, _, _⟩
      subst hGe
      rcases h.ucJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · apply iha _ _ hok.1.1.1.1.1.1
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihb _ _ hok.1.1.1.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihc _ _ hok.1.1.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihd _ _ hok.1.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihe _ _ hok.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihf _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihg _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h1 : ((op == 1) && (fld == .zero)) = true
    · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hok
      have hfz : fld = .zero := by simp at h1; exact h1.2
      subst hfz
      rcases hfld with ⟨hGe, _, _⟩
      subst hGe
      rcases h.zero67 with h1 | h1 | h1 | ⟨h1, h2⟩ | h1 | h1 | h1
      · apply iha _ _ hok.1.1.1.1.1.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.1.1.1.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihc _ _ hok.1.1.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihd _ _ hok.1.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihe _ _ hok.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihf _ _ hok.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihg _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
  | B8 op ta tb tc td te tf tg th iha ihb ihc ihd ihe ihf ihg ihh =>
    intro ctx hctx hok
    unfold checkEvenTree at hok
    by_cases h0 : ((op == 0) && (fld == .zero)) = true
    · simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok
      have hfz : fld = .zero := by simp at h0; exact h0.2
      subst hfz
      rcases hfld with ⟨hGe, _, _⟩
      subst hGe
      rcases h.ucM with h1 | h1 | h1 | h1 | ⟨h1, h2⟩ | h1 | h1 | h1
      · apply iha _ _ hok.1.1.1.1.1.1.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.1.1.1.1.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihc _ _ hok.1.1.1.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihd _ _ hok.1.1.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihe _ _ hok.1.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihf _ _ hok.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihg _ _ hok.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihh _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
theorem evenRules53_cert (P : Int) (d : Line53) (tz ts tm : ZTree)
    (hok : checkEvenRules53 P d tz ts tm = true) : EvenRules53 P d := by
  unfold checkEvenRules53 at hok
  simp only [Bool.and_eq_true] at hok
  constructor
  · intro k r e w a H c b v i p T u h lev hb0 hz cost
    by_contra hneg
    have hgoal : ZValid [1, k, r, e, w, a, a - a % 2, H, 0, c, b, v, i, p, T, u] (evenGoalRow d false) := by
      refine mkRow_valid ?_
      simp only [Line53.price, Line53.val, zero_mul, mul_zero, add_zero, zero_add] at hneg
      simp only [evenGoalRow, termsVal, evalAt, Bool.false_eq_true, ↓reduceIte]
      linarith
    obtain ⟨n1, n2, n3, n4, n5, n6, _⟩ := h.noG hz
    have hhw := hz.hw
    have hex : AllZ [1, k, r, e, w, a, a - a % 2, H, 0, c, b, v, i, p, T, u] zeroExtraRows := by
      unfold zeroExtraRows
      exact ⟨mkRow_valid (by simp [termsVal, evalAt]),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
    apply checkEvenTree_sound (fld := .zero) h hb0 le_rfl ⟨rfl, hz, cost⟩ tz _ _ hok.1.1
    exact ⟨hgoal, AllZ_push hex (allZ_ubaBase h lev)⟩
  · intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
    by_contra hneg
    have hgoal : ZValid [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u] (evenGoalRow d true) := by
      refine mkRow_valid ?_
      simp only [Line53.price, Line53.val, zero_mul, mul_zero, add_zero, zero_add] at hneg
      simp only [evenGoalRow, termsVal, evalAt, ↓reduceIte]
      linarith
    have hex : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u] smallExtraRows := by
      unfold smallExtraRows
      exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
    apply checkEvenTree_sound (fld := .small) h hb0 (by have := h.q.hH; omega) hg ts _ _ hok.1.2
    exact ⟨hgoal, AllZ_push hex (allZ_ubaBase h lev)⟩
  · intro k r e w a H G c b v i p T u h lev hb0 high
    by_contra hneg
    have hgoal : ZValid [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u] (evenGoalRow d true) := by
      refine mkRow_valid ?_
      simp only [Line53.price, Line53.val, zero_mul, mul_zero, add_zero, zero_add] at hneg
      simp only [evenGoalRow, termsVal, evalAt, ↓reduceIte]
      linarith
    have hg := high.hi
    have ie := high.src
    have hw := high.hw
    have heq := high.eq
    have hw2 := high.w2
    have hw5 := high.w5
    obtain ⟨lm, la, lb⟩ := h.peak high.toHigh53
    have hex : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u] mainExtraRows := by
      unfold mainExtraRows
      exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega),
       mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
    apply checkEvenTree_sound (fld := .main) h hb0 (by have := h.q.hH; omega) high tm _ _ hok.2
    exact ⟨hgoal, AllZ_push hex (allZ_ubaBase h lev)⟩
end TreeAndEven53
end ProximityPrize.SubmissionBinaryLower.ZCert76
namespace ProximityPrize.SubmissionBinaryLower.ZCert76
open ProximityPrize.SubmissionBinaryLower.ube.ubf
section Full24AndRules53
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
/-- Non-negative mask for 24 variables (indices 1..24):
    0=const(0), 1=k(0), 2=r(1), 3=e(1), 4=w(0), 5=a(1), 6=ae(1), 7=H(1), 8=G(1), 9=c(1),
    10=b(1), 11=v(1), 12=i(1), 13=p(1), 14=T(1), 15=u(1),
    16=z(1), 17=L(0), 18=xT(0), 19=yT(0), 20=yW(0), 21=yJ(0), 22=mt(1), 23=sp(1), 24=M(0). -/
def NN_FULL : Nat := 0x00C1FFEC
def r_hL   : ZRow := mkRow [(7, -1), (17, -1)]                                    -- -H ≤ L
def r_hX   : ZRow := mkRow [(7, -2), (18, -1)]                                    -- -2H ≤ xT
def r_sp   : ZRow := mkRow [(2, 2), (4, -1), (12, 2), (11, -4), (15, -1), (23, -1)] -- 2r-w+2i-4v-u ≤ sp
def r_f_wr : ZRow := mkRow [(4, 1), (2, -1)]                                      -- w ≤ r
def r_f_ef : ZRow := mkRow [(3, 1), (1, -2), (4, 2), (12, -4), (11, 4), (10, 1), (2, -1)] -- e ≤ 2k-w+4i-4v-b+r-w
def r_f_gr : ZRow := mkRow [(8, 1), (2, -1)]                                      -- G ≤ r
def r_f_hr : ZRow := mkRow [(7, 1), (3, 1), (2, -1)]                              -- H + e ≤ r
def r_hf0  : ZRow := mkRow [(8, 2), (12, -1), (2, -1)]                            -- 2G - i ≤ r
def r_hf1  : ZRow := mkRow [(8, 2), (5, 1), (4, -1), (2, -1)]                     -- 2G + a ≤ w + r
def r_hp0  : ZRow := mkRow [(1, 4), (2, -4), (4, 4), (7, -1)]                     -- 4(k-r+w) ≤ H
def r_hp1p : ZRow := mkRow [(1, 4), (2, -4), (4, 4), (7, -2)]                     -- 4(k-r+w) ≤ 2H
def r_hp1m : ZRow := mkRow [(1, -4), (2, 4), (4, -4), (7, 2)]                     -- 2H ≤ 4(k-r+w)
def r_L0   : ZRow := mkRow [(17, -1)]                                             -- 0 ≤ L
def r_hp2  : ZRow := mkRow [(7, 3), (1, -4), (2, 4), (4, -4)]                     -- 3H ≤ 4(k-r+w)
def r_n_kp : ZRow := mkRow [(1, 1), (2, -1), (4, 1)]                              -- k ≤ r - w
def r_n_km : ZRow := mkRow [(1, -1), (2, 1), (4, -1)]                             -- r - w ≤ k
def r_n_3w : ZRow := mkRow [(4, 3), (2, -2), (12, -3), (11, 4)]                   -- 3w ≤ 2r + 3i - 4v
def r_n_2v : ZRow := mkRow [(11, 2), (2, -1)]                                     -- 2v ≤ r
def r_n_X  : ZRow := mkRow [(7, -1), (18, -1)]                                    -- -H ≤ xT
def r_n_lM : ZRow := mkRow [(24, 1), (7, -1), (17, -1)]                           -- M - H ≤ L
def r_n_xM : ZRow := mkRow [(24, 1), (7, -2), (18, -1)]                           -- M - 2H ≤ xT
def r_nu0  : ZRow := mkRow [(5, 4), (8, 8), (4, -4), (2, -4), (24, -1)]           -- 4(a+2G-w-r) ≤ M
def r_nu1  : ZRow := mkRow [(8, 4), (2, -2), (12, -2), (24, -1)]                  -- 4G - 2(r+i) ≤ M
def r_uq0  : ZRow := mkRow [(24, 1), (8, -4), (7, 1)]                             -- M ≤ 4G - H
def r_uq1a : ZRow := mkRow [(8, 4), (17, -1)]                                     -- 4G ≤ L
def r_uq1b : ZRow := mkRow [(8, 4), (24, -1)]                                     -- 4G ≤ M
def r_hb2_0  : ZRow := mkRow [(1, 4), (2, -4), (4, 4), (7, -9)]                   -- 4t ≤ 9H
def r_hb2_1p : ZRow := mkRow [(1, 4), (2, -4), (4, 4), (7, -10)]
def r_hb2_1m : ZRow := mkRow [(1, -4), (2, 4), (4, -4), (7, 10)]
def r_hb2_2  : ZRow := mkRow [(7, 11), (1, -4), (2, 4), (4, -4)]                  -- 11H ≤ 4t
def r_hb3_0  : ZRow := mkRow [(1, 4), (2, -4), (4, 4), (7, -15)]                  -- 4t ≤ 15H
def r_hb3_1p : ZRow := mkRow [(1, 4), (2, -4), (4, 4), (7, -16)]
def r_hb3_1m : ZRow := mkRow [(1, -4), (2, 4), (4, -4), (7, 16)]
def r_hb3_2  : ZRow := mkRow [(7, 17), (1, -4), (2, 4), (4, -4)]                  -- 17H ≤ 4t
def r_4t_le (m : Int) : ZRow := mkRow [(1, 4), (2, -4), (4, 4), (7, -m)]          -- 4(k-r+w) ≤ m*H
def r_4t_ge (m : Int) : ZRow := mkRow [(7, m), (1, -4), (2, 4), (4, -4)]          -- m*H ≤ 4(k-r+w)
def r_y_ge  (slot : Nat) (c : Int) : ZRow := mkRow [(7, c), (slot, -1)]           -- c*H ≤ y_slot
def r_y_pen (slot : Nat) (lo pen : Int) : ZRow :=
  mkRow [(7, lo), (1, 4 * pen), (2, -4 * pen), (4, 4 * pen), (slot, -1)]          -- lo*H + pen*4t ≤ y_slot
def r_y_mul (slot : Nat) (rst mul : Int) : ZRow :=
  mkRow [(7, rst), (24, mul), (slot, -1)]                                         -- rst*H + mul*M ≤ y_slot
def r_X0   : ZRow := mkRow [(18, -1)]                                             -- 0 ≤ xT
def r_XH   : ZRow := mkRow [(7, 1), (18, -1)]                                     -- H ≤ xT
def r_X3H  : ZRow := mkRow [(7, 3), (18, -1)]                                     -- 3H ≤ xT
def r_L2H  : ZRow := mkRow [(7, 2), (17, -1)]                                     -- 2H ≤ L
def r_L4H  : ZRow := mkRow [(7, 4), (17, -1)]                                     -- 4H ≤ L
def r_Mle  (m : Int) : ZRow := mkRow [(24, 1), (7, -m)]                           -- M ≤ m*H
def r_Hz   : ZRow := mkRow [(7, 1), (16, -1)]                                     -- H ≤ z
def r_2HG  : ZRow := mkRow [(7, 2), (8, -1)]                                      -- 2H ≤ G
def r_farN0 : ZRow := mkRow [(5, 1), (8, 2), (1, -1), (4, -2)]                    -- a + 2G ≤ k + 2w
def r_farN1 : ZRow := mkRow [(8, 2), (2, 1), (12, -1), (1, -2), (4, -2)]          -- 2G + r - i ≤ 2k + 2w
def r_mt_le2 : ZRow := mkRow [(0, -2), (14, 1)]                                   -- T ≤ 2
def r_mt_0p  : ZRow := mkRow [(22, 1)]                                            -- mt ≤ 0
def r_mt_ep  : ZRow := mkRow [(22, 1), (14, -1), (0, 2)]                          -- mt ≤ T - 2
def r_mt_em  : ZRow := mkRow [(22, -1), (14, 1), (0, -2)]                         -- T - 2 ≤ mt
def r_Lm1    : ZRow := mkRow [(0, 1), (17, 1)]                                    -- L ≤ -1
def r_L4Hm1  : ZRow := mkRow [(0, 1), (17, 1), (7, -4)]                           -- L ≤ 4H - 1
def r_L6H    : ZRow := mkRow [(7, 6), (17, -1)]                                   -- 6H ≤ L
def ubaBaseRows24 (P : Int) : List ZRow :=
  r_hL :: r_hX :: ubaBaseRows P
def farExtraRows : List ZRow := [r_hg, r_ie, r_f_wr, r_f_ef, r_f_gr, r_f_hr, r_pk3]
def nearExtraRows : List ZRow := [r_hg, r_ie, r_n_kp, r_n_km, r_n_3w, r_n_2v, r_L0, r_n_X, r_n_lM, r_n_xM]
def goalRow24 (d : Line53) (useJ : Bool) (Pmt C E S : Int) : ZRow :=
  let de := if useJ then d.e + d.j else d.e
  mkRow [(0, 1), (1, d.k), (2, d.r), (3, de), (4, d.w), (6, d.a), (8, d.g),
         (9, d.c), (10, d.b - d.n), (11, d.v), (12, d.n), (13, d.p),
         (14, 2 * d.a + d.t), (15, -d.r - d.w - 2 * d.a),
         (16, d.z), (17, d.l), (18, d.x), (19, d.s),
         (20, C), (21, E), (22, Pmt * d.p), (23, S)]
inductive FullField where
  | zero | far | near | main | main2H | main3H | zeroMt | farMt | nearMt | mainMt | main2HMt | main3HMt
  deriving DecidableEq
def ffIsZero (f : FullField) : Bool := f == .zero || f == .zeroMt
def ffIsFar  (f : FullField) : Bool := f == .far || f == .farMt
def ffIsNear (f : FullField) : Bool := f == .near || f == .nearMt
def ffIsMain (f : FullField) : Bool := f == .main || f == .main2H || f == .main3H || f == .mainMt || f == .main2HMt || f == .main3HMt
def ffIs2H   (f : FullField) : Bool := f == .main2H || f == .main2HMt
def ffIs3H   (f : FullField) : Bool := f == .main3H || f == .main3HMt
def ffHasMt  (f : FullField) : Bool := f == .zeroMt || f == .farMt || f == .nearMt || f == .mainMt || f == .main2HMt || f == .main3HMt
def ffHasHb0 (f : FullField) : Bool := !ffIsNear f
def checkTree24 (fld : FullField) (ctx : List ZRow) : ZTree → Bool
  | .L w => runLeaf 24 NN_FULL ctx w
  | .B2 op t a b =>
    if op < 24 then
      let idx := Nat.add op 1
      checkTree24 fld (mkRow [(0, -t), (idx, 1)] :: ctx) a &&
      checkTree24 fld (mkRow [(0, t + 1), (idx, -1)] :: ctx) b
    else if op == 30 then -- ubS h.q.hp: r-e ≤ 2t ∨ 2t+2 ≤ r-e
      checkTree24 fld (mkRow [(0, -(2 * t)), (2, 1), (3, -1)] :: ctx) a &&
      checkTree24 fld (mkRow [(0, 2 * t + 2), (2, -1), (3, 1)] :: ctx) b
    else if op == 31 then -- ubS ae: ae ≤ 2t ∨ 2t+2 ≤ ae
      checkTree24 fld (mkRow [(0, -(2 * t)), (6, 1)] :: ctx) a &&
      checkTree24 fld (mkRow [(0, 2 * t + 2), (6, -1)] :: ctx) b
    else if op == 32 then -- ubS modT: T-2u ≤ 4t ∨ 4t+4 ≤ T-2u
      checkTree24 fld (mkRow [(0, -(4 * t)), (14, 1), (15, -2)] :: ctx) a &&
      checkTree24 fld (mkRow [(0, 4 * t + 4), (14, -1), (15, 2)] :: ctx) b
    else if op == 33 then -- h.vCases
      checkTree24 fld (r_v0 :: ctx) a &&
      checkTree24 fld (pushRows [r_v1p, r_v1m, r_a1p, r_a1m, r_r1, r_2kw4, r_T0, r_u0] ctx) b
    else if op == 34 then -- h.uCases
      checkTree24 fld (r_u0 :: ctx) a &&
      checkTree24 fld (pushRows [r_u1, r_T2, r_a3, r_ri2, r_ki1] ctx) b
    else if op == 35 then -- h.fix
      checkTree24 fld (r_T0 :: ctx) a &&
      checkTree24 fld (pushRows [r_T2, r_v0, r_fix2] ctx) b
    else if op == 36 then -- h.cash67
      checkTree24 fld (r_T0 :: ctx) a &&
      checkTree24 fld (pushRows [r_T2, r_c67] ctx) b
    else if op == 41 && ffIsZero fld then -- h.neg hz
      checkTree24 fld (r_wpos :: ctx) a &&
      checkTree24 fld (pushRows [r_wm1, r_vkw] ctx) b
    else if op == 42 && ffIsZero fld then -- h.vCases + hz.hv
      checkTree24 fld (r_v0 :: ctx) a &&
      checkTree24 fld (pushRows [r_v1p, r_v1m, r_a1p, r_a1m, r_r1, r_2kw4, r_T0, r_u0, r_e0, r_r2, r_w0] ctx) b
    else if op == 43 && ffHasHb0 fld then -- ubV hb0 (H ∣ 4*(k-r+w))
      checkTree24 fld (mkRow [(1, 4), (2, -4), (4, 4), (7, -t)] :: ctx) a &&
      checkTree24 fld (mkRow [(1, -4), (2, 4), (4, -4), (7, t + 1)] :: ctx) b
    else if op == 44 && ffIsFar fld then -- hf: 2G-i ≤ r ∨ 2G+a ≤ w+r
      checkTree24 fld (r_hf0 :: ctx) a &&
      checkTree24 fld (r_hf1 :: ctx) b
    else if op == 45 && ffIsNear fld then -- nu: 4(a+2G-w-r) ≤ M ∨ 4G-2(r+i) ≤ M
      checkTree24 fld (r_nu0 :: ctx) a &&
      checkTree24 fld (r_nu1 :: ctx) b
    else if op == 46 && ffIsNear fld then -- uca nuq: M ≤ 4G-H ∨ (4G ≤ L ∧ 4G ≤ M)
      checkTree24 fld (r_uq0 :: ctx) a &&
      checkTree24 fld (pushRows [r_uq1a, r_uq1b] ctx) b
    else if op == 47 && ffHasMt fld then -- mt = max (T-2) 0 split
      checkTree24 fld (pushRows [r_mt_le2, r_mt_0p] ctx) a &&
      checkTree24 fld (pushRows [r_T2, r_mt_ep, r_mt_em] ctx) b
    else false
  | .B3 op _ a b c =>
    if op == 2 && ffIsZero fld then -- h.noGPay
      checkTree24 fld (r_ngp0 :: ctx) a &&
      checkTree24 fld (pushRows [r_T2, r_fix2] ctx) b &&
      checkTree24 fld (r_ngp2 :: ctx) c
    else if op == 3 && ffIsFar fld then -- hp
      checkTree24 fld (r_hp0 :: ctx) a &&
      checkTree24 fld (pushRows [r_hp1p, r_hp1m, r_L0] ctx) b &&
      checkTree24 fld (r_hp2 :: ctx) c
    else if op == 4 && ffIs2H fld then -- hb2
      checkTree24 fld (r_hb2_0 :: ctx) a &&
      checkTree24 fld (pushRows [r_hb2_1p, r_hb2_1m, r_L0] ctx) b &&
      checkTree24 fld (r_hb2_2 :: ctx) c
    else if op == 5 && ffIs3H fld then -- hb3
      checkTree24 fld (r_hb3_0 :: ctx) a &&
      checkTree24 fld (pushRows [r_hb3_1p, r_hb3_1m, r_L0, r_n_X] ctx) b &&
      checkTree24 fld (r_hb3_2 :: ctx) c
    else false
  | .B4 op a b c d =>
    if op == 0 && !ffIsZero fld then -- h.bucket
      checkTree24 fld (pushRows [r_GHp, r_GHm] ctx) a &&
      checkTree24 fld (pushRows [r_G2Hp, r_G2Hm, r_cGp, r_cGm] ctx) b &&
      checkTree24 fld (pushRows [r_G3Hp, r_G3Hm, r_2G3c] ctx) c &&
      checkTree24 fld (pushRows [r_4HG, r_4Hc] ctx) d
    else if op == 1 && ffIsMain fld then -- h.ueM
      checkTree24 fld (pushRows [r_T2, r_fix2] ctx) a &&
      checkTree24 fld (r_a_le1 :: ctx) b &&
      checkTree24 fld (pushRows [r_T0, r_a_ge2, r_ubv_b, r_ueM_c] ctx) c &&
      checkTree24 fld (pushRows [r_T0, r_a_ge2, r_ubv_e, r_ueM_f] ctx) d
    else false
  | .B5 op a b c d e =>
    if op == 0 && ffIsMain fld then -- h.ubv
      checkTree24 fld (pushRows [r_T2, r_fix2] ctx) a &&
      checkTree24 fld (pushRows [r_T0, r_ubv_a, r_ubv_b, r_ubv_c] ctx) b &&
      checkTree24 fld (pushRows [r_T0, r_ubv_d, r_ubv_e, r_ubv_f] ctx) c &&
      checkTree24 fld (pushRows [r_T0, r_ubv_g, r_ubv_h, r_ubv_i, r_ubv_c] ctx) d &&
      checkTree24 fld (pushRows [r_T0, r_ubv_g, r_ubv_h, r_ubv_i, r_ubv_f] ctx) e
    else false
  | .B7 op a b c d e f g =>
    if op == 0 && ffIsZero fld then -- h.ucJ
      checkTree24 fld (pushRows [r_T2, r_fix2] ctx) a &&
      checkTree24 fld (pushRows [r_T0, r_kaw] ctx) b &&
      checkTree24 fld (pushRows [r_T0, r_awk, r_r2w, r_ucJ2] ctx) c &&
      checkTree24 fld (pushRows [r_T0, r_awk, r_r2w, r_ucJ3] ctx) d &&
      checkTree24 fld (pushRows [r_T0, r_awk, r_r2w, r_ucJ4] ctx) e &&
      checkTree24 fld (pushRows [r_T0, r_awk, r_r2w, r_ucJ5] ctx) f &&
      checkTree24 fld (pushRows [r_T0, r_awk, r_r2w, r_ucJ6] ctx) g
    else if op == 1 && ffIsZero fld then -- h.zero67
      checkTree24 fld (r_T2 :: ctx) a &&
      checkTree24 fld (r_kaw :: ctx) b &&
      checkTree24 fld (r_z67_2 :: ctx) c &&
      checkTree24 fld (pushRows [r_z67_3a, r_z67_3b] ctx) d &&
      checkTree24 fld (r_z67_4 :: ctx) e &&
      checkTree24 fld (r_z67_5 :: ctx) f &&
      checkTree24 fld (r_z67_6 :: ctx) g
    else false
  | .B8 op a b c d e f g h =>
    if op == 0 && ffIsZero fld then -- h.ucM
      checkTree24 fld (r_T2 :: ctx) a &&
      checkTree24 fld (r_kaw :: ctx) b &&
      checkTree24 fld (r_a_le1 :: ctx) c &&
      checkTree24 fld (r_ucM3 :: ctx) d &&
      checkTree24 fld (pushRows [r_ucM4a, r_ucM4b] ctx) e &&
      checkTree24 fld (r_ucM5 :: ctx) f &&
      checkTree24 fld (r_ucM6 :: ctx) g &&
      checkTree24 fld (r_ucM7 :: ctx) h
    else false
def checkCases24 (baseCtx : List ZRow) : List (FullField × List ZRow × ZTree) → Bool
  | [] => true
  | (fld, ex, t) :: rest => checkTree24 fld (pushRows ex baseCtx) t && checkCases24 baseCtx rest
private theorem nnEnv_full {k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M : Int}
    (hr : 0 ≤ r) (he : 0 ≤ e) (ha : 0 ≤ a) (hae : 0 ≤ a - a % 2)
    (hH : 0 ≤ H) (hG : 0 ≤ G) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hv : 0 ≤ v) (hi : 0 ≤ i) (hp : 0 ≤ p) (hT : 0 ≤ T) (hu : 0 ≤ u)
    (hz : 0 ≤ z) (hmt : 0 ≤ mt) (hsp : 0 ≤ sp) :
    NNEnv [k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, sp, M]
      (Nat.shiftRight NN_FULL 1) := by
  refine ⟨fun h => absurd h (by decide), fun _ => hr, fun _ => he,
          fun h => absurd h (by decide), fun _ => ha, fun _ => hae,
          fun _ => hH, fun _ => hG, fun _ => hc, fun _ => hb, fun _ => hv, fun _ => hi,
          fun _ => hp, fun _ => hT, fun _ => hu,
          fun _ => hz, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => hmt, fun _ => hsp, fun h => absurd h (by decide), trivial⟩
private theorem allZ_ubaBase24 {k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M P : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (lev : ubJ P H) :
    AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, sp, M]
      (ubaBaseRows24 P) := by
  have h1 := allZ_ubaBase h lev
  obtain ⟨re, un, um, ut, uv, av, uk, ur, ue, yn, ya, ay, cm, rb⟩ := h.basics
  have hH := h.q.hH; have hL := h.q.hL; have hX := h.q.hX
  have he2 := h.q.he.2; have hv2 := h.q.hv.2; have hK := h.q.hK; have hs := h.q.hs
  have bi := h.bi; have so := h.so; have lim := h.limit; have olim := h.oddLimit; have flr := h.pay.floor
  have hrest : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, sp, M]
      [r_hH, r_he2, r_hv2, r_hK, r_hs, r_bi, r_so, r_lim, r_olim, r_flr,
       r_re, r_um, r_ut, r_uv, r_av, r_uk, r_ur, r_ue, r_ya, r_ay, r_cm, r_rb] := by
    refine ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
  unfold ubaBaseRows24 ubaBaseRows
  unfold ubJ at lev
  refine ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), ?_⟩
  by_cases hP : P = 2048
  · subst hP
    simp only [↓reduceIte] at lev
    simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hrest⟩
  · have hPb : (P == 2048) = false := beq_false_of_ne hP
    simp only [hPb, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    simp only [hP, ↓reduceIte] at lev
    exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
           mkRow_valid (by simp [termsVal, evalAt]; omega), hrest⟩
structure FieldWit (k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M : Int) (fld : FullField) : Prop where
  hG0   : 0 ≤ G
  hmt0  : 0 ≤ mt
  hsp0  : 0 ≤ sp
  hmtEq : ffHasMt fld = true → mt = max (T - 2) 0
  hhb0  : ffHasHb0 fld = true → H ∣ 4 * (k - r + w)
  hZero : ffIsZero fld = true → G = 0 ∧ Zero53 k r e w v i
  hHG   : ffIsZero fld = false → H ≤ G
  hFar  : ffIsFar fld = true → (2 * G - i ≤ r ∨ 2 * G + a ≤ w + r) ∧
            (4 * (k - r + w) ≤ H ∨ (4 * (k - r + w) = 2 * H ∧ 0 ≤ L) ∨ 3 * H ≤ 4 * (k - r + w))
  hNear : ffIsNear fld = true → (4 * (a + 2 * G - w - r) ≤ M ∨ 4 * G - 2 * (r + i) ≤ M) ∧
            (4 * G - H < M → 4 * G ≤ L ∧ 4 * G ≤ M)
  hMain : ffIsMain fld = true → High53 k r e w a H G b v i
  h2H   : ffIs2H fld = true → 4 * (k - r + w) ≤ 9 * H ∨ (4 * (k - r + w) = 10 * H ∧ 0 ≤ L) ∨ 11 * H ≤ 4 * (k - r + w)
  h3H   : ffIs3H fld = true → 4 * (k - r + w) ≤ 15 * H ∨ (4 * (k - r + w) = 16 * H ∧ 0 ≤ L ∧ -H ≤ xT) ∨ 17 * H ≤ 4 * (k - r + w)
private theorem checkTree24_sound {k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M : Int} {fld : FullField}
    (h : uba k r e w a H G c b v i p T u z L xT)
    (fw : FieldWit k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M fld)
    (tree : ZTree) :
    ∀ (ctx : List ZRow),
      AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, sp, M] ctx →
      checkTree24 fld ctx tree = true → False := by
  have hnn : NNEnv [k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, sp, M]
      (Nat.shiftRight NN_FULL 1) := by
    obtain ⟨_, un, _, _, _, _, _, _, _, yn, _, _, _, _⟩ := h.basics
    exact nnEnv_full h.q.hr h.q.he.1 h.q.ha yn (by have := h.q.hH; omega) fw.hG0
      h.q.hc h.b0 h.q.hv.1 h.q.hi h.pay.pos h.pay.pole.1 un h.cz fw.hmt0 fw.hsp0
  induction tree with
  | L wpack =>
    intro ctx hctx hok
    exact runLeaf_sound hctx hnn hok
  | B2 op t ta tb iha ihb =>
    intro ctx hctx hok
    unfold checkTree24 at hok
    by_cases h0 : op < 24
    · simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok
      set idx := Nat.add op 1
      rcases le_or_gt (evalAt [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, sp, M] idx) t with hle | hgt
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h0, ↓reduceIte] at hok
    by_cases h30 : (op == 30) = true
    · simp only [h30, ↓reduceIte, Bool.and_eq_true] at hok
      rcases ubS h.q.hp (by decide) t with h1 | h2
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h30, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h31 : (op == 31) = true
    · simp only [h31, ↓reduceIte, Bool.and_eq_true] at hok
      rcases byA74 a t with h1 | h2
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h31, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h32 : (op == 32) = true
    · simp only [h32, ↓reduceIte, Bool.and_eq_true] at hok
      rcases ubS h.modT (by decide) t with h1 | h2
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h32, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h33 : (op == 33) = true
    · simp only [h33, ↓reduceIte, Bool.and_eq_true] at hok
      rcases h.vCases with h1 | ⟨h1, h2, h3, h4, h5, h6⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h33, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h34 : (op == 34) = true
    · simp only [h34, ↓reduceIte, Bool.and_eq_true] at hok
      rcases h.uCases with h1 | ⟨h1, h2, h3, h4, h5⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h34, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h35 : (op == 35) = true
    · simp only [h35, ↓reduceIte, Bool.and_eq_true] at hok
      rcases h.fix with h1 | ⟨h1, h2, h3⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h35, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h36 : (op == 36) = true
    · simp only [h36, ↓reduceIte, Bool.and_eq_true] at hok
      rcases h.cash67 with h1 | ⟨h1, h2⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h36, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h41 : ((op == 41) && ffIsZero fld) = true
    · simp only [h41, ↓reduceIte, Bool.and_eq_true] at hok
      have hfz : ffIsZero fld = true := (Bool.and_eq_true _ _).mp h41 |>.2
      obtain ⟨hGe, hz⟩ := fw.hZero hfz
      subst hGe
      rcases h.neg hz with h1 | ⟨h1, h2⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h41, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h42 : ((op == 42) && ffIsZero fld) = true
    · simp only [h42, ↓reduceIte, Bool.and_eq_true] at hok
      have hfz : ffIsZero fld = true := (Bool.and_eq_true _ _).mp h42 |>.2
      obtain ⟨hGe, hz⟩ := fw.hZero hfz
      subst hGe
      rcases h.vCases with h1 | ⟨h1, h2, h3, h4, h5, h6⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · obtain ⟨he0, hr2, hw0, _⟩ := hz.hv h1
        apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h42, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h43 : ((op == 43) && ffHasHb0 fld) = true
    · simp only [h43, ↓reduceIte, Bool.and_eq_true] at hok
      have hhb := fw.hhb0 ((Bool.and_eq_true _ _).mp h43 |>.2)
      rcases ubV hhb (by have := h.q.hH; omega) t with h1 | h2
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; linarith), hctx⟩
      · apply ihb _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; linarith), hctx⟩
    simp only [h43, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h44 : ((op == 44) && ffIsFar fld) = true
    · simp only [h44, ↓reduceIte, Bool.and_eq_true] at hok
      rcases (fw.hFar ((Bool.and_eq_true _ _).mp h44 |>.2)).1 with h1 | h2
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h44, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h45 : ((op == 45) && ffIsNear fld) = true
    · simp only [h45, ↓reduceIte, Bool.and_eq_true] at hok
      rcases (fw.hNear ((Bool.and_eq_true _ _).mp h45 |>.2)).1 with h1 | h2
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h45, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h46 : ((op == 46) && ffIsNear fld) = true
    · simp only [h46, ↓reduceIte, Bool.and_eq_true] at hok
      rcases uca (fw.hNear ((Bool.and_eq_true _ _).mp h46 |>.2)).2 with h1 | ⟨h1, h2⟩
      · apply iha _ _ hok.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h46, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h47 : ((op == 47) && ffHasMt fld) = true
    · simp only [h47, ↓reduceIte, Bool.and_eq_true] at hok
      have hmt := fw.hmtEq ((Bool.and_eq_true _ _).mp h47 |>.2)
      rcases le_or_gt T 2 with hT | hT
      · apply iha _ _ hok.1
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihb _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h47, Bool.false_eq_true, ↓reduceIte] at hok
  | B3 op _ ta tb tc iha ihb ihc =>
    intro ctx hctx hok
    unfold checkTree24 at hok
    by_cases h2 : ((op == 2) && ffIsZero fld) = true
    · simp only [h2, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨hGe, _⟩ := fw.hZero ((Bool.and_eq_true _ _).mp h2 |>.2)
      subst hGe
      rcases h.noGPay with h0 | ⟨h1, h2⟩ | h3
      · apply iha _ _ hok.1.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihc _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h3 : ((op == 3) && ffIsFar fld) = true
    · simp only [h3, ↓reduceIte, Bool.and_eq_true] at hok
      rcases (fw.hFar ((Bool.and_eq_true _ _).mp h3 |>.2)).2 with h0 | ⟨h1, h2⟩ | h3
      · apply iha _ _ hok.1.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihc _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h4 : ((op == 4) && ffIs2H fld) = true
    · simp only [h4, ↓reduceIte, Bool.and_eq_true] at hok
      rcases fw.h2H ((Bool.and_eq_true _ _).mp h4 |>.2) with h0 | ⟨h1, h2⟩ | h3
      · apply iha _ _ hok.1.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihc _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h5 : ((op == 5) && ffIs3H fld) = true
    · simp only [h5, ↓reduceIte, Bool.and_eq_true] at hok
      rcases fw.h3H ((Bool.and_eq_true _ _).mp h5 |>.2) with h0 | ⟨h1, h2, h3⟩ | h4
      · apply iha _ _ hok.1.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihc _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at hok
  | B4 op ta tb tc td iha ihb ihc ihd =>
    intro ctx hctx hok
    unfold checkTree24 at hok
    by_cases h0 : ((op == 0) && !ffIsZero fld) = true
    · simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok
      have hnz : ffIsZero fld = false := by
        have := (Bool.and_eq_true _ _).mp h0 |>.2; simpa using this
      rcases h.bucket (fw.hHG hnz) with hb | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩
      · apply iha _ _ hok.1.1.1
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihb _ _ hok.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihc _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihd _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h1 : ((op == 1) && ffIsMain fld) = true
    · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hok
      have hhigh := fw.hMain ((Bool.and_eq_true _ _).mp h1 |>.2)
      rcases h.ueM hhigh with ⟨h1, h2⟩ | h1 | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · apply iha _ _ hok.1.1.1
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihb _ _ hok.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihc _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihd _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
  | B5 op ta tb tc td te iha ihb ihc ihd ihe =>
    intro ctx hctx hok
    unfold checkTree24 at hok
    by_cases h0 : ((op == 0) && ffIsMain fld) = true
    · simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok
      have hhigh := fw.hMain ((Bool.and_eq_true _ _).mp h0 |>.2)
      rcases h.ubv hhigh with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · apply iha _ _ hok.1.1.1.1
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihb _ _ hok.1.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihc _ _ hok.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihd _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihe _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
  | B7 op ta tb tc td te tf tg iha ihb ihc ihd ihe ihf ihg =>
    intro ctx hctx hok
    unfold checkTree24 at hok
    by_cases h0 : ((op == 0) && ffIsZero fld) = true
    · simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨hGe, _⟩ := fw.hZero ((Bool.and_eq_true _ _).mp h0 |>.2)
      subst hGe
      rcases h.ucJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · apply iha _ _ hok.1.1.1.1.1.1
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihb _ _ hok.1.1.1.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihc _ _ hok.1.1.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihd _ _ hok.1.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihe _ _ hok.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihf _ _ hok.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihg _ _ hok.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h1 : ((op == 1) && ffIsZero fld) = true
    · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨hGe, _⟩ := fw.hZero ((Bool.and_eq_true _ _).mp h1 |>.2)
      subst hGe
      rcases h.zero67 with h1 | h1 | h1 | ⟨h1, h2⟩ | h1 | h1 | h1
      · apply iha _ _ hok.1.1.1.1.1.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.1.1.1.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihc _ _ hok.1.1.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihd _ _ hok.1.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihe _ _ hok.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihf _ _ hok.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihg _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
  | B8 op ta tb tc td te tf tg th iha ihb ihc ihd ihe ihf ihg ihh =>
    intro ctx hctx hok
    unfold checkTree24 at hok
    by_cases h0 : ((op == 0) && ffIsZero fld) = true
    · simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨hGe, _⟩ := fw.hZero ((Bool.and_eq_true _ _).mp h0 |>.2)
      subst hGe
      rcases h.ucM with h1 | h1 | h1 | h1 | ⟨h1, h2⟩ | h1 | h1 | h1
      · apply iha _ _ hok.1.1.1.1.1.1.1; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihb _ _ hok.1.1.1.1.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihc _ _ hok.1.1.1.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihd _ _ hok.1.1.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihe _ _ hok.1.1.1.2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hctx
      · apply ihf _ _ hok.1.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihg _ _ hok.1.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
      · apply ihh _ _ hok.2; exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
def checkTreeList (fld : FullField) (baseCtx : List ZRow) : List (List ZRow) → List ZTree → Bool
  | [], [] => true
  | r :: rs, t :: ts => checkTree24 fld (pushRows r baseCtx) t && checkTreeList fld baseCtx rs ts
  | _, _ => false
def r_zero_neg : ZRow := mkRow [(7, 1), (2, -4), (3, 4), (12, -8)] -- H ≤ 4*r - 4*e + 8*i
def spRows (useSp : Bool) : List ZRow := match useSp with | true => [r_sp] | false => []
def mainK7 (m : Mode53) : Int := match m with | .g => -8 | .f => -9 | _ => -6
private theorem AllZ_append {xs : List Int} {rs1 rs2 : List ZRow}
    (h1 : AllZ xs rs1) (h2 : AllZ xs rs2) : AllZ xs (rs1 ++ rs2) := by
  induction rs1 with
  | nil => exact h2
  | cons r rs ih => exact ⟨h1.1, ih h1.2⟩
private theorem allZ_spRows {k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M : Int} {useSp : Bool}
    (hspB : useSp = true → 2 * r - w + 2 * i - 4 * v - u ≤ sp) :
    AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, sp, M] (spRows useSp) := by
  cases useSp
  · trivial
  · exact ⟨mkRow_valid (by have := hspB rfl; simp [termsVal, evalAt]; omega), trivial⟩
def modeZeroRows (m : Mode53) : List (List ZRow) :=
  match m with
  | .g => [
      [r_c0p, r_c0m, r_L0, r_X0, r_y_ge 19 0],
      [r_4t_le 1, r_4t_ge 1, r_y_ge 19 (-4)],
      [r_4t_le 2, r_4t_ge 2, r_y_ge 19 (-8)],
      [r_4t_ge 3, r_y_ge 19 (-12)],
      [r_4t_le (-1), r_y_pen 19 0 3, r_zero_neg]
    ]
  | .f => [
      [r_c0p, r_c0m, r_L0, r_X0, r_y_ge 19 0],
      [r_4t_ge 1, r_y_pen 19 0 (-9)],
      [r_4t_le (-1), r_y_pen 19 0 11, r_zero_neg]
    ]
  | _ =>
    let s := m.spec
    [
      [r_c0p, r_c0m, r_L0, r_X0, r_y_ge 19 0],
      [r_c0p, r_c0m, r_L0, r_X0, r_Hz, r_y_ge 19 s.zero],
      [r_4t_le 1, r_4t_ge 1, r_y_ge 19 s.one],
      [r_4t_le 1, r_4t_ge 1, r_Hz, r_y_ge 19 s.zero],
      [r_4t_ge 2, r_y_ge 19 s.low],
      [r_4t_le (-1), r_4t_ge (-1), r_n_X, r_y_ge 19 s.minus, r_zero_neg],
      [r_4t_le (-1), r_4t_ge (-1), r_Hz, r_y_ge 19 s.zero, r_zero_neg],
      [r_4t_le (-2), r_y_pen 19 s.low s.penalty, r_zero_neg]
    ]
def modeFarRows (m : Mode53) : List (List ZRow) :=
  match m with
  | .g => [
      [r_4t_le 0, r_4t_ge 0, r_y_pen 19 (-12) 3],
      [r_4t_le (-1), r_y_pen 19 (-12) 3, r_farN0],
      [r_4t_le (-1), r_y_pen 19 (-12) 3, r_farN1],
      [r_4t_le 1, r_4t_ge 1, r_y_ge 19 (-12), r_X0],
      [r_4t_le 1, r_4t_ge 1, r_y_ge 19 (-12), r_2HG],
      [r_4t_ge 2, r_4t_le 4, r_y_pen 19 (-15) 3],
      [r_4t_ge 5, r_4t_le 6, r_y_ge 19 (-4)],
      [r_4t_ge 7, r_y_ge 19 (-12)]
    ]
  | .f => [
      [r_4t_le (-1), r_y_pen 19 (-15) 11, r_farN0],
      [r_4t_le (-1), r_y_pen 19 (-15) 11, r_farN1],
      [r_4t_ge 0, r_y_ge 19 (-15)]
    ]
  | _ =>
    let s := m.spec
    [
      [r_4t_le 0, r_y_pen 19 s.low s.penalty],
      [r_4t_ge 0, r_4t_le 1, r_y_ge 19 s.low],
      [r_4t_le 2, r_4t_ge 2, r_L0, r_y_ge 19 s.low],
      [r_4t_ge 3, r_y_ge 19 s.low]
    ]
def modeNearRows (m : Mode53) : List (List ZRow) :=
  let s := m.spec
  [
    [r_GHp, r_GHm, r_Mle 1, r_y_ge 19 s.near1],
    [r_GHp, r_GHm, r_Mle 2, r_L2H, r_X0, r_y_ge 19 s.near2],
    [r_GHp, r_GHm, r_Mle 3, r_L2H, r_XH, r_y_ge 19 s.near3],
    [r_GHp, r_GHm, r_L4H, r_X3H, r_y_ge 19 s.near4],
    [r_2HG, r_y_mul 19 s.rest s.multi]
  ]
def modeMainCases (m : Mode53) : List (FullField × List ZRow) :=
  let s := m.spec
  let k7 : Int := mainK7 m
  [
    (.main, [r_GHp, r_GHm, r_4t_le 0, r_4t_ge 0, r_L0, r_n_X, r_y_ge 19 s.main0]),
    (.main, [r_GHp, r_GHm, r_4t_le 1, r_4t_ge 1, r_X0, r_y_ge 19 s.main1]),
    (.main, [r_GHp, r_GHm, r_4t_le 2, r_4t_ge 2, r_L0, r_y_ge 19 s.main2]),
    (.main, [r_GHp, r_GHm, r_4t_le 3, r_4t_ge 3, r_y_ge 19 s.main3]),
    (.main, [r_GHp, r_GHm, r_4t_le 4, r_4t_ge 4, r_L0, r_n_X, r_y_ge 19 s.main4]),
    (.main, [r_GHp, r_GHm, r_4t_le 5, r_4t_ge 5, r_X0, r_y_ge 19 s.main5]),
    (.main, [r_GHp, r_GHm, r_4t_le 6, r_4t_ge 6, r_L0, r_y_ge 19 s.main6]),
    (.main, [r_GHp, r_GHm, r_4t_le 7, r_4t_ge 7, r_y_ge 19 s.main7, r_y_ge 19 k7]),
    (.main, [r_GHp, r_GHm, r_4t_ge 8, r_y_ge 19 s.main7]),
    (.main2H, [r_G2Hp, r_G2Hm, r_cGp, r_cGm, r_y_ge 19 s.rest]),
    (.main3H, [r_G3Hp, r_G3Hm, r_2G3c, r_y_ge 19 s.rest]),
    (.main, [r_4HG, r_4Hc, r_y_ge 19 s.rest])
  ]
def checkMainList (baseCtx : List ZRow) : List (FullField × List ZRow) → List ZTree → Bool
  | [], [] => true
  | (fld, r) :: rs, t :: ts => checkTree24 fld (pushRows r baseCtx) t && checkMainList baseCtx rs ts
  | _, _ => false
def checkRules53Gen (m : Mode53) (P : Int) (d : Line53) (S : Int) (useSp : Bool)
    (tz tf tn tm : List ZTree) : Bool :=
  let base := ubaBaseRows24 P
  let spL := spRows useSp
  checkTreeList .zero (goalRow24 d false 0 0 0 0 :: pushRows zeroExtraRows base) (modeZeroRows m) tz &&
  checkTreeList .far  (goalRow24 d true  0 0 0 S :: pushRows (spL ++ farExtraRows) base) (modeFarRows m) tf &&
  checkTreeList .near (goalRow24 d true  0 0 0 S :: pushRows (spL ++ nearExtraRows) base) (modeNearRows m) tn &&
  checkMainList (goalRow24 d true 0 0 0 S :: pushRows (spL ++ mainExtraRows) base) (modeMainCases m) tm
private theorem rules53_zero_aux {k r e w a H c b v i p T u z L xT yT P : Int} {m : Mode53} {d : Line53} {tz : List ZTree}
    (hmne : m ≠ .even) (h : uba k r e w a H 0 c b v i p T u z L xT) (lev : ubJ P H) (hb0 : H ∣ 4 * (k - r + w))
    (hz : Zero53 k r e w v i) (cost : m.zero H (k - r + w) z L xT yT)
    (hok : checkTreeList .zero (goalRow24 d false 0 0 0 0 :: pushRows zeroExtraRows (ubaBaseRows24 P)) (modeZeroRows m) tz = true) :
    0 ≤ d.price k r e w a 0 c b v i p T u z L xT yT 0 := by
  by_contra hneg
  have hgoal : ZValid [1, k, r, e, w, a, a - a % 2, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, 0, 0, 0, 0, 0]
      (goalRow24 d false 0 0 0 0) := by
    refine mkRow_valid ?_
    simp only [Line53.price, Line53.val, zero_mul, mul_zero, add_zero, zero_add] at hneg
    simp only [goalRow24, termsVal, evalAt, Bool.false_eq_true, ↓reduceIte]
    linarith
  obtain ⟨n1, n2, n3, n4, n5, n6, _⟩ := h.noG hz
  have hhw := hz.hw
  have hex : AllZ [1, k, r, e, w, a, a - a % 2, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, 0, 0, 0, 0, 0] zeroExtraRows := by
    unfold zeroExtraRows
    exact ⟨mkRow_valid (by simp [termsVal, evalAt]),
     mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
     mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
     mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
     mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
  have hbase : AllZ [1, k, r, e, w, a, a - a % 2, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, 0, 0, 0, 0, 0]
      (goalRow24 d false 0 0 0 0 :: pushRows zeroExtraRows (ubaBaseRows24 P)) :=
    ⟨hgoal, AllZ_push hex (allZ_ubaBase24 h lev)⟩
  have fw : FieldWit k r e w a H 0 c b v i p T u z L xT yT 0 0 0 0 0 .zero :=
    ⟨le_rfl, le_rfl, le_rfl, (by intro h; cases h), fun _ => hb0, fun _ => ⟨rfl, hz⟩,
     (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     (by intro h; cases h), (by intro h; cases h)⟩
  have hzn : 4 * (k - r + w) ≤ -H → H ≤ 4 * r - 4 * e + 8 * i := by
    intro h4
    obtain ⟨qH, hqH⟩ := h.hd
    have hhp := h.q.hp; have he0 := h.q.he.1; have hi0 := h.q.hi; have hv0 := h.q.hv.1
    omega
  cases m with
  | g =>
    rcases tz with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩⟩ <;>
      simp only [modeZeroRows, checkTreeList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
    obtain ⟨h0, h1, h2, h3, h4⟩ := hok
    change Zero45 H (k - r + w) L xT yT at cost
    rcases cost with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
    · apply checkTree24_sound h fw t0 _ _ h0
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t1 _ _ h1
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t2 _ _ h2
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t3 _ _ h3
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · have := hzn c1
      apply checkTree24_sound h fw t4 _ _ h4
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
  | f =>
    rcases tz with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩⟩ <;>
      simp only [modeZeroRows, checkTreeList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
    obtain ⟨h0, h1, h2⟩ := hok
    change udL H (k - r + w) L xT yT at cost
    rcases cost with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
    · apply checkTree24_sound h fw t0 _ _ h0
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t1 _ _ h1
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · have hH := h.q.hH
      have hc1 : 4 * (k - r + w) ≤ -H := by rcases c1 with c1 | c1 <;> omega
      have := hzn hc1
      apply checkTree24_sound h fw t2 _ _ h2
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
  | p =>
    rcases tz with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [modeZeroRows, checkTreeList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hok
    change ube.ubf.Zero Mode53.p.spec H (k - r + w) z L xT yT at cost
    simp [ube.ubf.Zero, Mode53.spec] at cost
    rcases cost with ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3,c4,c5⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩
    · apply checkTree24_sound h fw t0 _ _ h0
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t1 _ _ h1
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t2 _ _ h2
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t3 _ _ h3
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t4 _ _ h4
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · have := hzn (by omega)
      apply checkTree24_sound h fw t5 _ _ h5
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · have := hzn (by omega)
      apply checkTree24_sound h fw t6 _ _ h6
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · have hH := h.q.hH; have := hzn (by omega)
      apply checkTree24_sound h fw t7 _ _ h7
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
  | a =>
    rcases tz with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [modeZeroRows, checkTreeList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hok
    change ube.ubf.Zero Mode53.a.spec H (k - r + w) z L xT yT at cost
    simp [ube.ubf.Zero, Mode53.spec] at cost
    rcases cost with ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3,c4,c5⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩
    · apply checkTree24_sound h fw t0 _ _ h0
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t1 _ _ h1
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t2 _ _ h2
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t3 _ _ h3
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t4 _ _ h4
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · have := hzn (by omega)
      apply checkTree24_sound h fw t5 _ _ h5
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · have := hzn (by omega)
      apply checkTree24_sound h fw t6 _ _ h6
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · have hH := h.q.hH; have := hzn (by omega)
      apply checkTree24_sound h fw t7 _ _ h7
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
  | even => exact (hmne rfl).elim
private theorem rules53_far_aux {k r e w a H G c b v i p T u z L xT yT sp P S : Int}
    {m : Mode53} {d : Line53} {useSp : Bool} {tf : List ZTree}
    (hmne : m ≠ .even)
    (hsp0 : 0 ≤ sp) (hspB : useSp = true → 2 * r - w + 2 * i - 4 * v - u ≤ sp)
    (h : uba k r e w a H G c b v i p T u z L xT) (lev : ubJ P H) (hb0 : H ∣ 4 * (k - r + w))
    (hg : H ≤ G) (ie : i + v ≤ e) (hw : w ≤ r)
    (hf : 2 * G - i ≤ r ∨ 2 * G + a ≤ w + r)
    (hp : 4 * (k - r + w) ≤ H ∨ (4 * (k - r + w) = 2 * H ∧ 0 ≤ L) ∨ 3 * H ≤ 4 * (k - r + w))
    (cost : m.far H (k - r + w) G a k r w i xT yT)
    (hok : checkTreeList .far (goalRow24 d true 0 0 0 S :: pushRows (spRows useSp ++ farExtraRows) (ubaBaseRows24 P)) (modeFarRows m) tf = true) :
    0 ≤ d.price k r e w a G c b v i p T u z L xT yT e + S * sp := by
  by_contra hneg
  have hgoal : ZValid [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, 0, 0, 0, sp, 0]
      (goalRow24 d true 0 0 0 S) := by
    refine mkRow_valid ?_
    simp only [Line53.price, Line53.val, zero_mul, mul_zero, add_zero, zero_add] at hneg
    simp only [goalRow24, termsVal, evalAt, ↓reduceIte]
    linarith
  obtain ⟨ef, gr, her, lf⟩ := h.outside hg hw hf
  have hfarEx : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, 0, 0, 0, sp, 0] farExtraRows := by
    unfold farExtraRows
    exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
  have hbase : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, 0, 0, 0, sp, 0]
      (goalRow24 d true 0 0 0 S :: pushRows (spRows useSp ++ farExtraRows) (ubaBaseRows24 P)) :=
    ⟨hgoal, AllZ_push (AllZ_append (allZ_spRows hspB) hfarEx) (allZ_ubaBase24 h lev)⟩
  have hH := h.q.hH
  have fw : FieldWit k r e w a H G c b v i p T u z L xT yT 0 0 0 sp 0 .far :=
    ⟨by omega, le_rfl, hsp0, (by intro h; cases h), fun _ => hb0, (by intro h; cases h),
     fun _ => hg, fun _ => ⟨hf, hp⟩, (by intro h; cases h), (by intro h; cases h),
     (by intro h; cases h), (by intro h; cases h)⟩
  cases m with
  | g =>
    rcases tf with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [modeFarRows, checkTreeList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hok
    obtain ⟨qf, more⟩ := cost
    change Far45 H (k - r + w) yT at qf
    rcases qf with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2⟩
    · rcases ubV hb0 (by omega) (-1) with hneg4 | hge0
      · rcases more.2 (by omega) with hn0 | hn1
        · apply checkTree24_sound h fw t1 _ _ h1
          exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
        · apply checkTree24_sound h fw t2 _ _ h2
          exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
      · apply checkTree24_sound h fw t0 _ _ h0
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · rcases h.far1 hg more c1 with hx0 | h2hg
      · apply checkTree24_sound h fw t3 _ _ h3
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
      · apply checkTree24_sound h fw t4 _ _ h4
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t5 _ _ h5
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t6 _ _ h6
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t7 _ _ h7
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
  | f =>
    rcases tf with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩⟩ <;>
      simp only [modeFarRows, checkTreeList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
    obtain ⟨h0, h1, h2⟩ := hok
    obtain ⟨qf, fx⟩ := cost
    change FarP45 H (k - r + w) yT at qf
    rcases qf with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · rcases fx (by omega) with hn0 | hn1
      · apply checkTree24_sound h fw t0 _ _ h0
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
      · apply checkTree24_sound h fw t1 _ _ h1
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t2 _ _ h2
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
  | p =>
    rcases tf with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | _⟩⟩⟩⟩ <;>
      simp only [modeFarRows, checkTreeList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
    obtain ⟨h0, h1, h2, h3⟩ := hok
    change Mode53.p.spec.low * H + Mode53.p.spec.penalty * min 0 (4 * (k - r + w)) ≤ yT at cost
    have hcost := ucN cost hp
    simp [Mode53.spec] at hcost
    rcases hcost with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2⟩
    · apply checkTree24_sound h fw t0 _ _ h0
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t1 _ _ h1
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t2 _ _ h2
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t3 _ _ h3
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
  | a =>
    rcases tf with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | _⟩⟩⟩⟩ <;>
      simp only [modeFarRows, checkTreeList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
    obtain ⟨h0, h1, h2, h3⟩ := hok
    change Mode53.a.spec.low * H + Mode53.a.spec.penalty * min 0 (4 * (k - r + w)) ≤ yT at cost
    have hcost := ucN cost hp
    simp [Mode53.spec] at hcost
    rcases hcost with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2⟩
    · apply checkTree24_sound h fw t0 _ _ h0
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t1 _ _ h1
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t2 _ _ h2
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
    · apply checkTree24_sound h fw t3 _ _ h3
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec]; omega), trivial⟩ hbase
  | even => exact (hmne rfl).elim
private theorem rules53_near_aux {k r e w a H G c b v i p T u z L xT yT sp P S : Int}
    {m : Mode53} {d : Line53} {useSp : Bool} {tn : List ZTree}
    (hsp0 : 0 ≤ sp) (hspB : useSp = true → 2 * r - w + 2 * i - 4 * v - u ≤ sp)
    (h : uba k r e w a H G c b v i p T u z L xT) (lev : ubJ P H)
    (hg : H ≤ G) (ie : i + v ≤ e) (hk : k = r - w) (hs : 3 * w ≤ 2 * r + 3 * i - 4 * v)
    (hv : v = 1 → 2 ≤ r) (hL : 0 ≤ L) (hX : -H ≤ xT)
    (cost : Near m.spec G H a r w i L xT yT)
    (hok : checkTreeList .near (goalRow24 d true 0 0 0 S :: pushRows (spRows useSp ++ nearExtraRows) (ubaBaseRows24 P)) (modeNearRows m) tn = true) :
    0 ≤ d.price k r e w a G c b v i p T u z L xT yT e + S * sp := by
  by_contra hneg
  rcases tn with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩⟩ <;>
    simp only [modeNearRows, checkTreeList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
  obtain ⟨h0, h1, h2, h3, h4⟩ := hok
  obtain ⟨M, nu, lmu, xmu, nuq, rest, eqn⟩ := cost
  have rv : 2 * v ≤ r := h.twoV73 hv
  have hH := h.q.hH
  have hgoal : ZValid [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, 0, 0, 0, sp, M]
      (goalRow24 d true 0 0 0 S) := by
    refine mkRow_valid ?_
    simp only [Line53.price, Line53.val, zero_mul, mul_zero, add_zero, zero_add] at hneg
    simp only [goalRow24, termsVal, evalAt, ↓reduceIte]
    linarith
  have hnearEx : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, 0, 0, 0, sp, M] nearExtraRows := by
    unfold nearExtraRows
    exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
  have hbase : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, 0, 0, 0, sp, M]
      (goalRow24 d true 0 0 0 S :: pushRows (spRows useSp ++ nearExtraRows) (ubaBaseRows24 P)) :=
    ⟨hgoal, AllZ_push (AllZ_append (allZ_spRows hspB) hnearEx) (allZ_ubaBase24 h lev)⟩
  have fw : FieldWit k r e w a H G c b v i p T u z L xT yT 0 0 0 sp M .near :=
    ⟨by omega, le_rfl, hsp0, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
     fun _ => hg, (by intro h; cases h), fun _ => ⟨nu, nuq⟩, (by intro h; cases h),
     (by intro h; cases h), (by intro h; cases h)⟩
  rcases h.step hg with hGH | h2HG
  · rcases eqn hGH with ⟨c1, c2⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3⟩
    · apply checkTree24_sound h fw t0 _ _ h0
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · apply checkTree24_sound h fw t1 _ _ h1
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · apply checkTree24_sound h fw t2 _ _ h2
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · apply checkTree24_sound h fw t3 _ _ h3
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have hy := rest (by omega)
    apply checkTree24_sound h fw t4 _ _ h4
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
private theorem rules53_main_aux {k r e w a H G c b v i p T u z L xT yT sp P S : Int}
    {m : Mode53} {d : Line53} {useSp : Bool} {tm : List ZTree}
    (hsp0 : 0 ≤ sp) (hspB : useSp = true → 2 * r - w + 2 * i - 4 * v - u ≤ sp)
    (h : uba k r e w a H G c b v i p T u z L xT) (lev : ubJ P H) (hb0 : H ∣ 4 * (k - r + w))
    (high : High53 k r e w a H G b v i) (cost : m.main H (k - r + w) G L xT yT)
    (hok : checkMainList (goalRow24 d true 0 0 0 S :: pushRows (spRows useSp ++ mainExtraRows) (ubaBaseRows24 P)) (modeMainCases m) tm = true) :
    0 ≤ d.price k r e w a G c b v i p T u z L xT yT e + S * sp := by
  by_contra hneg
  rcases tm with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, _ | ⟨t8, _ | ⟨t9, _ | ⟨t10, _ | ⟨t11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [modeMainCases, checkMainList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hok
  have hgoal : ZValid [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, 0, 0, 0, sp, 0]
      (goalRow24 d true 0 0 0 S) := by
    refine mkRow_valid ?_
    simp only [Line53.price, Line53.val, zero_mul, mul_zero, add_zero, zero_add] at hneg
    simp only [goalRow24, termsVal, evalAt, ↓reduceIte]
    linarith
  have hg := high.hi; have ie := high.src; have hw := high.hw
  have heq := high.eq; have hw2 := high.w2; have hw5 := high.w5
  obtain ⟨lm, la, lb⟩ := h.peak high
  have hmainEx : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, 0, 0, 0, sp, 0] mainExtraRows := by
    unfold mainExtraRows
    exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
  have hbase : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, 0, 0, 0, sp, 0]
      (goalRow24 d true 0 0 0 S :: pushRows (spRows useSp ++ mainExtraRows) (ubaBaseRows24 P)) :=
    ⟨hgoal, AllZ_push (AllZ_append (allZ_spRows hspB) hmainEx) (allZ_ubaBase24 h lev)⟩
  have hH := h.q.hH
  obtain ⟨rest, hb2, hb3, one, se⟩ := cost
  have fwMain : FieldWit k r e w a H G c b v i p T u z L xT yT 0 0 0 sp 0 .main :=
    ⟨by omega, le_rfl, hsp0, (by intro h; cases h), fun _ => hb0, (by intro h; cases h),
     fun _ => hg, (by intro h; cases h), (by intro h; cases h), fun _ => high,
     (by intro h; cases h), (by intro h; cases h)⟩
  rcases h.bucket hg with hGH | ⟨hG2, hcG⟩ | ⟨hG3, hc3⟩ | ⟨hG4, hc4⟩
  · rcases one hGH with ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3,_⟩ | ⟨c1,c2⟩
    · apply checkTree24_sound h fwMain t0 _ _ h0
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · apply checkTree24_sound h fwMain t1 _ _ h1
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · apply checkTree24_sound h fwMain t2 _ _ h2
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · apply checkTree24_sound h fwMain t3 _ _ h3
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · apply checkTree24_sound h fwMain t4 _ _ h4
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · apply checkTree24_sound h fwMain t5 _ _ h5
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · apply checkTree24_sound h fwMain t6 _ _ h6
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · rcases se hGH c1 with ⟨e7, y7⟩ | ge8
      · have hy7 : mainK7 m * H ≤ yT := by
          cases m <;> simpa [mainK7] using y7
        apply checkTree24_sound h fwMain t7 _ _ h7
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
      · apply checkTree24_sound h fwMain t8 _ _ h8
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have hy := rest (by omega)
    have fw2 : FieldWit k r e w a H G c b v i p T u z L xT yT 0 0 0 sp 0 .main2H :=
      ⟨by omega, le_rfl, hsp0, (by intro h; cases h), fun _ => hb0, (by intro h; cases h),
       fun _ => hg, (by intro h; cases h), (by intro h; cases h), fun _ => high,
       fun _ => hb2 hG2, (by intro h; cases h)⟩
    apply checkTree24_sound h fw2 t9 _ _ h9
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have hy := rest (by omega)
    have fw3 : FieldWit k r e w a H G c b v i p T u z L xT yT 0 0 0 sp 0 .main3H :=
      ⟨by omega, le_rfl, hsp0, (by intro h; cases h), fun _ => hb0, (by intro h; cases h),
       fun _ => hg, (by intro h; cases h), (by intro h; cases h), fun _ => high,
       (by intro h; cases h), fun _ => hb3 hG3⟩
    apply checkTree24_sound h fw3 t10 _ _ h10
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have hy := rest (by omega)
    apply checkTree24_sound h fwMain t11 _ _ h11
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
theorem rules53_cert (m : Mode53) (P : Int) (d : Line53) (tz tf tn tm : List ZTree)
    (hmne : m ≠ .even)
    (hok : checkRules53Gen m P d 0 false tz tf tn tm = true) : Rules53 m P d := by
  unfold checkRules53Gen at hok
  simp only [Bool.and_eq_true] at hok
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    exact rules53_zero_aux hmne h lev hb0 hz cost hok.1.1.1
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    have res := rules53_far_aux (useSp := false) hmne le_rfl (fun h => by cases h) h lev hb0 hg ie hw hf hp cost hok.1.1.2
    simpa using res
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    have res := rules53_near_aux (useSp := false) le_rfl (fun h => by cases h) h lev hg ie hk hs hv hL hX cost hok.1.2
    simpa using res
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    have res := rules53_main_aux (useSp := false) le_rfl (fun h => by cases h) h lev hb0 high cost hok.2
    simpa using res
theorem rulesSp73_cert (m : Mode53) (P : Int) (d : Line53) (u73 : Int) (tz tf tn tm : List ZTree)
    (hmne : m ≠ .even)
    (hok : checkRules53Gen m P d u73 true tz tf tn tm = true) : RulesSp73 m P d u73 := by
  unfold checkRules53Gen at hok
  simp only [Bool.and_eq_true] at hok
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    exact rules53_zero_aux hmne h lev hb0 hz cost hok.1.1.1
  · intro k r e w a H G c b v i p T u z L xT yT sp hsp0 hspB h lev hb0 hg ie hw hf hp cost
    exact rules53_far_aux (useSp := true) hmne hsp0 (fun _ => hspB) h lev hb0 hg ie hw hf hp cost hok.1.1.2
  · intro k r e w a H G c b v i p T u z L xT yT sp hsp0 hspB h lev hg ie hk hs hv hL hX cost
    exact rules53_near_aux (useSp := true) hsp0 (fun _ => hspB) h lev hg ie hk hs hv hL hX cost hok.1.2
  · intro k r e w a H G c b v i p T u z L xT yT sp hsp0 hspB h lev hb0 high cost
    exact rules53_main_aux (useSp := true) hsp0 (fun _ => hspB) h lev hb0 high cost hok.2
end Full24AndRules53
section MixJetAndUAos
open ProximityPrize.SubmissionBinaryLower.ube ProximityPrize.SubmissionBinaryLower.ube.ubf
def r_z0   : ZRow := mkRow [(16, 1)]                         -- z ≤ 0
def r_zHm1 : ZRow := mkRow [(0, 1), (16, 1), (7, -1)]        -- z ≤ H - 1
def r_xHm1 : ZRow := mkRow [(0, 1), (18, 1), (7, 1)]         -- xT ≤ -H - 1
def mtRows (useMt : Bool) : List ZRow := match useMt with | true => [r_mt_em] | false => []
def mtScale (useMt : Bool) : Int := match useMt with | true => 25 | false => 0
def optRow (b : Bool) (r : ZRow) : List ZRow := match b with | true => [r] | false => []
private theorem allZ_mtRows {k r e w a H G c b v i p T u z L xT yT yW yJ mt sp M : Int} {useMt : Bool}
    (hmt : useMt = true → T - 2 ≤ mt) :
    AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, sp, M] (mtRows useMt) := by
  cases useMt
  · trivial
  · exact ⟨mkRow_valid (by have := hmt rfl; simp [termsVal, evalAt]; omega), trivial⟩
private theorem allZ_optRow {env : List Int} {b : Bool} {r : ZRow} (h : b = true → ZValid env r) :
    AllZ env (optRow b r) := by
  cases b
  · trivial
  · exact ⟨h rfl, trivial⟩
def isBranchD : FifthJet.Branch → Bool | .d => true | _ => false
def isBranchZ : FifthJet.Branch → Bool | .z => true | _ => false
def isTrialPsi : FifthJet.Trial → Bool | .psi => true | _ => false
def SpecMono (s : Spec) : Prop :=
  s.near1 ≤ s.near2 ∧ s.near2 ≤ s.near3 ∧ s.near3 ≤ s.near4 ∧ 0 ≤ s.multi
private theorem zeroSpec_cases {s : Spec} {H t z L xT y : Int}
    (hH : 16 ≤ H) (hz : ube.ubf.Zero s H t z L xT y) :
    (t = 0 → z < H → 0 ≤ y) ∧
    (t = 0 → H ≤ z → min 0 s.zero * H ≤ y) ∧
    (4 * t = H → z < H → s.one * H ≤ y) ∧
    (4 * t = H → H ≤ z → min s.one s.zero * H ≤ y) ∧
    (2 * H ≤ 4 * t → s.low * H ≤ y) ∧
    (4 * t = -H → z < H → -H ≤ xT ∧ s.minus * H ≤ y) ∧
    (4 * t = -H → H ≤ z → min s.minus s.zero * H ≤ y) ∧
    (4 * t = -H → H ≤ z → xT < -H → s.zero * H ≤ y) ∧
    (4 * t ≤ -2 * H → s.low * H + s.penalty * (4 * t) ≤ y) := by
  rcases hz with ⟨a,_,_,b⟩ | ⟨a,_,_,c,b⟩ | ⟨a,b⟩ | ⟨a,c,b⟩ | ⟨a,b⟩ | ⟨a,c,b⟩ | ⟨a,c,b⟩ | ⟨a,b⟩
  · refine ⟨fun _ _ => b, fun _ _ => by have := min_le_left 0 s.zero; nlinarith,
      fun h _ => by omega, fun h _ => by omega, fun h => by omega,
      fun h _ => by omega, fun h _ => by omega, fun h _ _ => by omega, fun h => by omega⟩
  · refine ⟨fun _ h => by omega, fun _ _ => by have := min_le_right 0 s.zero; nlinarith,
      fun h _ => by omega, fun h _ => by omega, fun h => by omega,
      fun h _ => by omega, fun h _ => by omega, fun h _ _ => by omega, fun h => by omega⟩
  · refine ⟨fun h _ => by omega, fun h _ => by omega,
      fun _ _ => b, fun _ _ => by have := min_le_left s.one s.zero; nlinarith,
      fun h => by omega, fun h _ => by omega, fun h _ => by omega, fun h _ _ => by omega, fun h => by omega⟩
  · refine ⟨fun h _ => by omega, fun h _ => by omega,
      fun _ h => by omega, fun _ _ => by have := min_le_right s.one s.zero; nlinarith,
      fun h => by omega, fun h _ => by omega, fun h _ => by omega, fun h _ _ => by omega, fun h => by omega⟩
  · refine ⟨fun h _ => by omega, fun h _ => by omega,
      fun h _ => by omega, fun h _ => by omega,
      fun _ => b, fun h _ => by omega, fun h _ => by omega, fun h _ _ => by omega, fun h => by omega⟩
  · refine ⟨fun h _ => by omega, fun h _ => by omega,
      fun h _ => by omega, fun h _ => by omega, fun h => by omega,
      fun _ _ => ⟨c, b⟩, fun _ _ => by have := min_le_left s.minus s.zero; nlinarith,
      fun _ _ h => by omega, fun h => by omega⟩
  · refine ⟨fun h _ => by omega, fun h _ => by omega,
      fun h _ => by omega, fun h _ => by omega, fun h => by omega,
      fun _ h => by omega, fun _ _ => by have := min_le_right s.minus s.zero; nlinarith,
      fun _ _ _ => b, fun h => by omega⟩
  · refine ⟨fun h _ => by omega, fun h _ => by omega,
      fun h _ => by omega, fun h _ => by omega, fun h => by omega,
      fun h _ => by omega, fun h _ => by omega, fun h _ _ => by omega, fun _ => b⟩
private theorem nearSpec_cases {s : Spec} {H L xT y M U : Int}
    (hH : 0 < H) (hm : SpecMono s) (hU : U ≤ M)
    (eqn : (M ≤ H ∧ s.near1 * H ≤ y) ∨
           (M ≤ 2 * H ∧ 2 * H ≤ L ∧ 0 ≤ xT ∧ s.near2 * H ≤ y) ∨
           (M ≤ 3 * H ∧ 2 * H ≤ L ∧ H ≤ xT ∧ s.near3 * H ≤ y) ∨
           (4 * H ≤ L ∧ 3 * H ≤ xT ∧ s.near4 * H ≤ y)) :
    (U ≤ H → s.near1 * H ≤ y) ∧
    (H < U → U ≤ 2 * H → 2 * H ≤ L ∧ 0 ≤ xT ∧ s.near2 * H ≤ y) ∧
    (2 * H < U → U ≤ 3 * H → 2 * H ≤ L ∧ H ≤ xT ∧ s.near3 * H ≤ y) ∧
    (3 * H < U → 4 * H ≤ L ∧ 3 * H ≤ xT ∧ s.near4 * H ≤ y) := by
  obtain ⟨h12, h23, h34, _⟩ := hm
  rcases eqn with ⟨c1, c2⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3⟩
  · exact ⟨fun _ => c2, fun h _ => by omega, fun h _ => by omega, fun h => by omega⟩
  · exact ⟨fun _ => by nlinarith, fun _ _ => ⟨c2, c3, c4⟩, fun h _ => by omega, fun h => by omega⟩
  · exact ⟨fun _ => by nlinarith, fun _ _ => ⟨c2, by omega, by nlinarith⟩,
           fun _ _ => ⟨c2, c3, c4⟩, fun h => by omega⟩
  · exact ⟨fun _ => by nlinarith, fun _ _ => ⟨by omega, by omega, by nlinarith⟩,
           fun _ _ => ⟨by omega, by omega, by nlinarith⟩, fun _ => ⟨c1, c2, c3⟩⟩
private theorem mainSpec_cases {s : Spec} {H t L xT y : Int}
    (hH : 16 ≤ H) (hm : Main s H t L xT y) :
    (4 * t = 0 → s.main0 * H ≤ y) ∧
    (4 * t = H → s.main1 * H ≤ y) ∧
    (4 * t = 2 * H → s.main2 * H ≤ y) ∧
    (4 * t = 3 * H → s.main3 * H ≤ y) ∧
    (4 * t = 4 * H → s.main4 * H ≤ y) ∧
    (4 * t = 5 * H → s.main5 * H ≤ y) ∧
    (4 * t = 6 * H → s.main6 * H ≤ y ∧ s.skip = false) ∧
    (7 * H ≤ 4 * t → s.main7 * H ≤ y) := by
  rcases hm with ⟨a,_,_,b⟩ | ⟨a,_,b⟩ | ⟨a,_,b⟩ | ⟨a,b⟩ | ⟨a,_,_,b⟩ | ⟨a,_,b⟩ | ⟨a,_,b,sk⟩ | ⟨a,b⟩
  · exact ⟨fun _ => b, fun h => by omega, fun h => by omega, fun h => by omega,
           fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun _ => b, fun h => by omega, fun h => by omega,
           fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega, fun _ => b, fun h => by omega,
           fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => b,
           fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
           fun _ => b, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
           fun h => by omega, fun _ => b, fun h => by omega, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
           fun h => by omega, fun h => by omega, fun _ => ⟨b, sk⟩, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
           fun h => by omega, fun h => by omega, fun h => by omega, fun _ => b⟩
def mixJetZeroRows (sW sJ : Spec) (useHz useD usePsi : Bool) : List (List ZRow) :=
  let zlt : ZRow := if useHz then r_z0 else r_zHm1
  let d1 := optRow (useHz && useD) (r_y_ge 21 2)
  let d2 := optRow (useHz && useD) (r_y_ge 21 4)
  let p2 := optRow (useHz && usePsi) (r_y_ge 20 (-4))
  [
    [r_c0p, r_c0m, r_L0, r_X0, r_y_ge 19 0, zlt, r_y_ge 20 0, r_y_ge 21 0],
    [r_c0p, r_c0m, r_L0, r_X0, r_y_ge 19 0, r_Hz, r_y_ge 20 (min 0 sW.zero), r_y_ge 21 (min 0 sJ.zero)],
    [r_4t_le 1, r_4t_ge 1, r_y_ge 19 (-4), zlt, r_y_ge 20 sW.one, r_y_ge 21 sJ.one],
    [r_4t_le 1, r_4t_ge 1, r_y_ge 19 (-4), r_Hz, r_y_ge 20 (min sW.one sW.zero), r_y_ge 21 (min sJ.one sJ.zero)],
    [r_4t_le 2, r_4t_ge 2, r_y_ge 19 (-8), r_y_ge 20 sW.low, r_y_ge 21 sJ.low],
    [r_4t_ge 3, r_y_ge 19 (-12), r_y_ge 20 sW.low, r_y_ge 21 sJ.low],
    [r_4t_le (-1), r_4t_ge (-1), r_y_pen 19 0 3, r_zero_neg, zlt, r_n_X, r_y_ge 20 sW.minus, r_y_ge 21 sJ.minus] ++ d1,
    [r_4t_le (-1), r_4t_ge (-1), r_y_pen 19 0 3, r_zero_neg, r_Hz, r_n_X, r_y_ge 20 (min sW.minus sW.zero), r_y_ge 21 (min sJ.minus sJ.zero)],
    [r_4t_le (-1), r_4t_ge (-1), r_y_pen 19 0 3, r_zero_neg, r_Hz, r_xHm1, r_y_ge 20 sW.zero, r_y_ge 21 sJ.zero],
    [r_4t_le (-2), r_4t_ge (-2), r_y_pen 19 0 3, r_zero_neg, zlt, r_y_pen 20 sW.low sW.penalty, r_y_pen 21 sJ.low sJ.penalty] ++ p2 ++ d2,
    [r_4t_le (-2), r_4t_ge (-2), r_y_pen 19 0 3, r_zero_neg, r_Hz, r_y_pen 20 sW.low sW.penalty, r_y_pen 21 sJ.low sJ.penalty],
    [r_4t_le (-3), r_y_pen 19 0 3, r_zero_neg, r_y_pen 20 sW.low sW.penalty, r_y_pen 21 sJ.low sJ.penalty]
  ]
def mixJetFarRows (sW sJ : Spec) : List (List ZRow) := [
  [r_4t_le 0, r_4t_ge 0, r_y_pen 19 (-12) 3, r_y_pen 20 sW.low sW.penalty, r_y_ge 21 sJ.low],
  [r_4t_le (-1), r_y_pen 19 (-12) 3, r_farN0, r_y_pen 20 sW.low sW.penalty, r_y_ge 21 sJ.low],
  [r_4t_le (-1), r_y_pen 19 (-12) 3, r_farN1, r_y_pen 20 sW.low sW.penalty, r_y_ge 21 sJ.low],
  [r_4t_le 1, r_4t_ge 1, r_y_ge 19 (-12), r_X0, r_y_ge 20 sW.low, r_y_ge 21 sJ.low],
  [r_4t_le 1, r_4t_ge 1, r_y_ge 19 (-12), r_2HG, r_y_ge 20 sW.low, r_y_ge 21 sJ.low],
  [r_4t_ge 2, r_4t_le 4, r_y_pen 19 (-15) 3, r_y_ge 20 sW.low, r_y_ge 21 sJ.low],
  [r_4t_ge 5, r_4t_le 6, r_y_ge 19 (-4), r_y_ge 20 sW.low, r_y_ge 21 sJ.low],
  [r_4t_ge 7, r_y_ge 19 (-12), r_y_ge 20 sW.low, r_y_ge 21 sJ.low]
]
def mixJetNearRows (sW sJ : Spec) (useJLogZ : Bool) : List (List ZRow) :=
  let jl := optRow useJLogZ r_L2H
  let jl6 := optRow useJLogZ r_L6H
  [
    [r_GHp, r_GHm, r_Mle 1, r_y_ge 19 (-5), r_y_ge 20 sW.near1, r_y_ge 21 sJ.near1] ++ jl,
    [r_GHp, r_GHm, r_Mle 2, r_L2H, r_X0, r_y_ge 19 2, r_y_ge 20 sW.near2, r_y_ge 21 sJ.near2] ++ jl,
    [r_GHp, r_GHm, r_Mle 3, r_L2H, r_XH, r_y_ge 19 9, r_y_ge 20 sW.near3, r_y_ge 21 sJ.near3] ++ jl,
    [r_GHp, r_GHm, r_L4H, r_X3H, r_y_ge 19 9, r_y_ge 20 sW.near4, r_y_ge 21 sJ.near4] ++ jl ++ jl6,
    [r_2HG, r_y_mul 19 (-3) 3, r_y_mul 20 sW.rest sW.multi, r_y_mul 21 sJ.rest sJ.multi]
  ]
def checkMainListOpt (baseCtx : List ZRow) : List (FullField × List ZRow × Bool) → List ZTree → Bool
  | [], [] => true
  | (fld, r, sk) :: rs, t :: ts =>
    (if sk then true else checkTree24 fld (pushRows r baseCtx) t) && checkMainListOpt baseCtx rs ts
  | _, _ => false
def mixJetMainCases (sW sJ : Spec) (useJLogZ usePsi3H useMt : Bool) : List (FullField × List ZRow × Bool) :=
  let fM := if useMt then FullField.mainMt else FullField.main
  let f2 := if useMt then FullField.main2HMt else FullField.main2H
  let f3 := if useMt then FullField.main3HMt else FullField.main3H
  let jl := optRow useJLogZ r_L2H
  let p3 := optRow usePsi3H (r_y_ge 20 (-3))
  let sk6 := sW.skip || sJ.skip
  [
    (fM, [r_GHp, r_GHm, r_4t_le 0, r_4t_ge 0, r_L0, r_n_X, r_y_ge 19 (-12), r_y_ge 20 sW.main0, r_y_ge 21 sJ.main0] ++ jl, false),
    (fM, [r_GHp, r_GHm, r_4t_le 1, r_4t_ge 1, r_X0, r_y_ge 19 (-12), r_y_ge 20 sW.main1, r_y_ge 21 sJ.main1], false),
    (fM, [r_GHp, r_GHm, r_4t_le 2, r_4t_ge 2, r_L0, r_y_ge 19 (-9), r_y_ge 20 sW.main2, r_y_ge 21 sJ.main2] ++ jl, false),
    (fM, [r_GHp, r_GHm, r_4t_le 3, r_4t_ge 3, r_y_ge 19 (-6), r_y_ge 20 sW.main3, r_y_ge 21 sJ.main3] ++ p3, false),
    (fM, [r_GHp, r_GHm, r_4t_le 4, r_4t_ge 4, r_L0, r_n_X, r_y_ge 19 (-3), r_y_ge 20 sW.main4, r_y_ge 21 sJ.main4] ++ jl, false),
    (fM, [r_GHp, r_GHm, r_4t_le 5, r_4t_ge 5, r_X0, r_y_ge 19 0, r_y_ge 20 sW.main5, r_y_ge 21 sJ.main5], false),
    (fM, [r_GHp, r_GHm, r_4t_le 6, r_4t_ge 6, r_L0, r_y_ge 19 (-4), r_y_ge 20 sW.main6, r_y_ge 21 sJ.main6] ++ jl, sk6),
    (fM, [r_GHp, r_GHm, r_4t_le 7, r_4t_ge 7, r_y_ge 19 (-12), r_y_ge 19 (-8), r_y_ge 20 sW.main7, r_y_ge 21 sJ.main7], false),
    (fM, [r_GHp, r_GHm, r_4t_ge 8, r_y_ge 19 (-12), r_y_ge 20 sW.main7, r_y_ge 21 sJ.main7], false),
    (f2, [r_G2Hp, r_G2Hm, r_cGp, r_cGm, r_y_ge 19 (-3), r_y_ge 20 sW.rest, r_y_ge 21 sJ.rest], false),
    (f3, [r_G3Hp, r_G3Hm, r_2G3c, r_y_ge 19 (-3), r_y_ge 20 sW.rest, r_y_ge 21 sJ.rest], false),
    (fM, [r_4HG, r_4Hc, r_y_ge 19 (-3), r_y_ge 20 sW.rest, r_y_ge 21 sJ.rest], false)
  ]
def checkMixJetGen (sW sJ : Spec) (useHz useD usePsi useJLogZ useMt : Bool)
    (P : Int) (d : Line53) (C E : Int) (tz tf tn tm : List ZTree) : Bool :=
  let base := ubaBaseRows24 P
  let mtL := mtRows useMt
  let pm := mtScale useMt
  let fZ := if useMt then FullField.zeroMt else FullField.zero
  let fF := if useMt then FullField.farMt else FullField.far
  let fN := if useMt then FullField.nearMt else FullField.near
  checkTreeList fZ (goalRow24 d false pm C E 0 :: pushRows (mtL ++ zeroExtraRows) base) (mixJetZeroRows sW sJ useHz useD usePsi) tz &&
  checkTreeList fF (goalRow24 d true  pm C E 0 :: pushRows (mtL ++ farExtraRows) base)  (mixJetFarRows sW sJ) tf &&
  checkTreeList fN (goalRow24 d true  pm C E 0 :: pushRows (mtL ++ nearExtraRows) base) (mixJetNearRows sW sJ useJLogZ) tn &&
  checkMainListOpt (goalRow24 d true  pm C E 0 :: pushRows (mtL ++ mainExtraRows) base) (mixJetMainCases sW sJ useJLogZ (useHz && usePsi && useD) useMt) tm
private theorem mixJet_zero_aux {k r e w a H c b v i p T u z L xT yT yW yJ P C E : Int} {d : Line53}
    {sW sJ : Spec} {useHz useD usePsi useMt : Bool} {tz : List ZTree}
    (h : uba k r e w a H 0 c b v i p T u z L xT) (lev : ubJ P H) (hb0 : H ∣ 4 * (k - r + w))
    (hz : Zero53 k r e w v i) (cost : Mode53.g.zero H (k - r + w) z L xT yT)
    (mix : ube.ubf.Zero sW H (k - r + w) z L xT yW) (jet : ube.ubf.Zero sJ H (k - r + w) z L xT yJ)
    (hdivZ : useHz = true → H ∣ z)
    (hd1 : (useHz && useD) = true → z = 0 → 4 * (k - r + w) = -H → 2 * H ≤ yJ)
    (hd2 : (useHz && useD) = true → z = 0 → 4 * (k - r + w) = -2 * H → 4 * H ≤ yJ)
    (hp2 : (useHz && usePsi) = true → z = 0 → 4 * (k - r + w) = -2 * H → -4 * H ≤ yW)
    (hok : checkTreeList (if useMt then FullField.zeroMt else FullField.zero)
      (goalRow24 d false (mtScale useMt) C E 0 :: pushRows (mtRows useMt ++ zeroExtraRows) (ubaBaseRows24 P))
      (mixJetZeroRows sW sJ useHz useD usePsi) tz = true) :
    0 ≤ d.price k r e w a 0 c b v i (p + mtScale useMt * max (T - 2) 0) T u z L xT yT 0 + C * yW + E * yJ := by
  by_contra hneg
  rcases tz with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, _ | ⟨t8, _ | ⟨t9, _ | ⟨t10, _ | ⟨t11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [mixJetZeroRows, checkTreeList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hok
  set mt : Int := max (T - 2) 0
  have hmt0 : 0 ≤ mt := le_max_right _ _
  have hmtT : T - 2 ≤ mt := le_max_left _ _
  have hgoal : ZValid [1, k, r, e, w, a, a - a % 2, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0]
      (goalRow24 d false (mtScale useMt) C E 0) := by
    refine mkRow_valid ?_
    simp only [Line53.price, Line53.val, zero_mul, mul_zero, add_zero, zero_add] at hneg
    simp only [goalRow24, termsVal, evalAt, Bool.false_eq_true, ↓reduceIte]
    linarith
  obtain ⟨n1, n2, n3, n4, n5, n6, _⟩ := h.noG hz
  have hhw := hz.hw
  have hex : AllZ [1, k, r, e, w, a, a - a % 2, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0] zeroExtraRows := by
    unfold zeroExtraRows
    exact ⟨mkRow_valid (by simp [termsVal, evalAt]),
     mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
     mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
     mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
     mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
  have hbase : AllZ [1, k, r, e, w, a, a - a % 2, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0]
      (goalRow24 d false (mtScale useMt) C E 0 :: pushRows (mtRows useMt ++ zeroExtraRows) (ubaBaseRows24 P)) :=
    ⟨hgoal, AllZ_push (AllZ_append (allZ_mtRows (fun _ => hmtT)) hex) (allZ_ubaBase24 h lev)⟩
  have fw : FieldWit k r e w a H 0 c b v i p T u z L xT yT yW yJ mt 0 0 (if useMt then FullField.zeroMt else FullField.zero) :=
    ⟨le_rfl, hmt0, le_rfl, (fun _ => rfl), (fun _ => hb0), (fun _ => ⟨rfl, hz⟩),
     (by cases useMt <;> simp [ffIsZero]), (by cases useMt <;> simp [ffIsFar]),
     (by cases useMt <;> simp [ffIsNear]), (by cases useMt <;> simp [ffIsMain]),
     (by cases useMt <;> simp [ffIs2H]), (by cases useMt <;> simp [ffIs3H])⟩
  have hH := h.q.hH; have hz0 := h.cz
  have hzn : 4 * (k - r + w) ≤ -H → H ≤ 4 * r - 4 * e + 8 * i := by
    intro h4; obtain ⟨qH, hqH⟩ := h.hd
    have hhp := h.q.hp; have he0 := h.q.he.1; have hi0 := h.q.hi; have hv0 := h.q.hv.1; omega
  have hzlt_eq : z < H → useHz = true → z = 0 := by
    intro hlt hu; obtain ⟨qz, hqz⟩ := hdivZ hu; have : qz = 0 := by nlinarith
    rw [hqz, this, mul_zero]
  have hzlt_valid : z < H →
      ZValid [1, k, r, e, w, a, a - a % 2, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0]
        (if useHz then r_z0 else r_zHm1) := by
    intro hlt
    by_cases hu : useHz = true
    · rw [if_pos hu]; have := hzlt_eq hlt hu; exact mkRow_valid (by simp [r_z0, termsVal, evalAt]; omega)
    · rw [if_neg hu]; exact mkRow_valid (by simp [r_zHm1, termsVal, evalAt]; omega)
  obtain ⟨w0, w0z, w1, w1z, w2p, wm1, wm1z, wm1x, wm2⟩ := zeroSpec_cases hH mix
  obtain ⟨j0, j0z, j1, j1z, j2p, jm1, jm1z, jm1x, jm2⟩ := zeroSpec_cases hH jet
  change Zero45 H (k - r + w) L xT yT at cost
  rcases cost with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
  · by_cases hzh : z < H
    · have := w0 c1 hzh; have := j0 c1 hzh
      apply checkTree24_sound h fw t0 _ _ h0
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), hzlt_valid hzh,
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩ hbase
    · have hHz : H ≤ z := by omega
      have := w0z c1 hHz; have := j0z c1 hHz
      apply checkTree24_sound h fw t1 _ _ h1
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · by_cases hzh : z < H
    · have := w1 c1 hzh; have := j1 c1 hzh
      apply checkTree24_sound h fw t2 _ _ h2
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), hzlt_valid hzh,
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · have hHz : H ≤ z := by omega
      have := w1z c1 hHz; have := j1z c1 hHz
      apply checkTree24_sound h fw t3 _ _ h3
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have := w2p (by omega); have := j2p (by omega)
    apply checkTree24_sound h fw t4 _ _ h4
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have := w2p (by omega); have := j2p (by omega)
    apply checkTree24_sound h fw t5 _ _ h5
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have hnegB := hzn c1
    obtain ⟨qt, hqt⟩ := hb0
    have hqcases : qt = -1 ∨ qt = -2 ∨ qt ≤ -3 := by
      have : qt ≤ -1 := by nlinarith
      omega
    rcases hqcases with rfl | rfl | hq3
    · have h4m1 : 4 * (k - r + w) = -H := by linarith
      by_cases hzh : z < H
      · obtain ⟨hx, hyw⟩ := wm1 h4m1 hzh
        obtain ⟨_, hyj⟩ := jm1 h4m1 hzh
        apply checkTree24_sound h fw t6 _ _ h6
        refine AllZ_push (AllZ_append ?_ (allZ_optRow fun hu => ?_)) hbase
        · exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            hzlt_valid hzh, mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩
        · have hzE : z = 0 := hzlt_eq hzh (Bool.and_eq_true_iff.mp hu).1
          have := hd1 hu hzE h4m1
          exact mkRow_valid (by simp [termsVal, evalAt]; omega)
      · have hHz : H ≤ z := by omega
        by_cases hx : -H ≤ xT
        · have := wm1z h4m1 hHz; have := jm1z h4m1 hHz
          apply checkTree24_sound h fw t7 _ _ h7
          exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
        · have hxlt : xT < -H := by omega
          have := wm1x h4m1 hHz hxlt; have := jm1x h4m1 hHz hxlt
          apply checkTree24_sound h fw t8 _ _ h8
          exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [r_xHm1, termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · have h4m2 : 4 * (k - r + w) = -2 * H := by linarith
      have := wm2 (by omega); have := jm2 (by omega)
      by_cases hzh : z < H
      · apply checkTree24_sound h fw t9 _ _ h9
        refine AllZ_push (AllZ_append (AllZ_append ?_ (allZ_optRow fun hu => ?_)) (allZ_optRow fun hu => ?_)) hbase
        · exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            hzlt_valid hzh,
            mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩
        · have hzE : z = 0 := hzlt_eq hzh (Bool.and_eq_true_iff.mp hu).1
          have := hp2 hu hzE h4m2
          exact mkRow_valid (by simp [termsVal, evalAt]; omega)
        · have hzE : z = 0 := hzlt_eq hzh (Bool.and_eq_true_iff.mp hu).1
          have := hd2 hu hzE h4m2
          exact mkRow_valid (by simp [termsVal, evalAt]; omega)
      · have hHz : H ≤ z := by omega
        apply checkTree24_sound h fw t10 _ _ h10
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · have h4m3 : 4 * (k - r + w) ≤ -3 * H := by nlinarith
      have := wm2 (by omega); have := jm2 (by omega)
      apply checkTree24_sound h fw t11 _ _ h11
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
private theorem mixJet_far_aux {k r e w a H G c b v i p T u z L xT yT yW yJ P C E : Int} {d : Line53}
    {sW sJ : Spec} {useMt : Bool} {tf : List ZTree}
    (h : uba k r e w a H G c b v i p T u z L xT) (lev : ubJ P H) (hb0 : H ∣ 4 * (k - r + w))
    (hg : H ≤ G) (ie : i + v ≤ e) (hw : w ≤ r)
    (hf : 2 * G - i ≤ r ∨ 2 * G + a ≤ w + r)
    (hp : 4 * (k - r + w) ≤ H ∨ (4 * (k - r + w) = 2 * H ∧ 0 ≤ L) ∨ 3 * H ≤ 4 * (k - r + w))
    (cost : Mode53.g.far H (k - r + w) G a k r w i xT yT)
    (mix : sW.low * H + sW.penalty * min 0 (4 * (k - r + w)) ≤ yW)
    (jet : sJ.low * H ≤ yJ)
    (hok : checkTreeList (if useMt then FullField.farMt else FullField.far)
      (goalRow24 d true (mtScale useMt) C E 0 :: pushRows (mtRows useMt ++ farExtraRows) (ubaBaseRows24 P))
      (mixJetFarRows sW sJ) tf = true) :
    0 ≤ d.price k r e w a G c b v i (p + mtScale useMt * max (T - 2) 0) T u z L xT yT e + C * yW + E * yJ := by
  by_contra hneg
  rcases tf with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [mixJetFarRows, checkTreeList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hok
  set mt : Int := max (T - 2) 0
  have hmt0 : 0 ≤ mt := le_max_right _ _
  have hmtT : T - 2 ≤ mt := le_max_left _ _
  have hgoal : ZValid [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0]
      (goalRow24 d true (mtScale useMt) C E 0) := by
    refine mkRow_valid ?_
    simp only [Line53.price, Line53.val, zero_mul, mul_zero, add_zero, zero_add] at hneg
    simp only [goalRow24, termsVal, evalAt, ↓reduceIte]
    linarith
  obtain ⟨ef, gr, her, lf⟩ := h.outside hg hw hf
  have hfarEx : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0] farExtraRows := by
    unfold farExtraRows
    exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
  have hbase : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0]
      (goalRow24 d true (mtScale useMt) C E 0 :: pushRows (mtRows useMt ++ farExtraRows) (ubaBaseRows24 P)) :=
    ⟨hgoal, AllZ_push (AllZ_append (allZ_mtRows (fun _ => hmtT)) hfarEx) (allZ_ubaBase24 h lev)⟩
  have hH := h.q.hH
  have fw : FieldWit k r e w a H G c b v i p T u z L xT yT yW yJ mt 0 0 (if useMt then FullField.farMt else FullField.far) :=
    ⟨by omega, hmt0, le_rfl, (fun _ => rfl), (fun _ => hb0), (by cases useMt <;> simp [ffIsZero]),
     (fun _ => hg), (fun _ => ⟨hf, hp⟩), (by cases useMt <;> simp [ffIsNear]),
     (by cases useMt <;> simp [ffIsMain]), (by cases useMt <;> simp [ffIs2H]), (by cases useMt <;> simp [ffIs3H])⟩
  have hmixLe : 4 * (k - r + w) ≤ 0 → sW.low * H + sW.penalty * (4 * (k - r + w)) ≤ yW := by
    intro hle; rw [min_eq_right hle] at mix; exact mix
  have hmixGe : 0 ≤ 4 * (k - r + w) → sW.low * H ≤ yW := by
    intro hge; rw [min_eq_left hge, mul_zero, add_zero] at mix; exact mix
  obtain ⟨qf, more⟩ := cost
  change Far45 H (k - r + w) yT at qf
  rcases qf with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2⟩
  · have hmw := hmixLe c1
    rcases ubV hb0 (by omega) (-1) with hneg4 | hge0
    · rcases more.2 (by omega) with hn0 | hn1
      · apply checkTree24_sound h fw t1 _ _ h1
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
      · apply checkTree24_sound h fw t2 _ _ h2
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · apply checkTree24_sound h fw t0 _ _ h0
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have hmw := hmixGe (by omega)
    rcases h.far1 hg more c1 with hx0 | h2hg
    · apply checkTree24_sound h fw t3 _ _ h3
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · apply checkTree24_sound h fw t4 _ _ h4
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have hmw := hmixGe (by omega)
    apply checkTree24_sound h fw t5 _ _ h5
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have hmw := hmixGe (by omega)
    apply checkTree24_sound h fw t6 _ _ h6
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have hmw := hmixGe (by omega)
    apply checkTree24_sound h fw t7 _ _ h7
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
private theorem mixJet_near_aux {k r e w a H G c b v i p T u z L xT yT yW yJ P C E : Int} {d : Line53}
    {sW sJ : Spec} {useJLogZ useMt : Bool} {tn : List ZTree}
    (hmW : SpecMono sW) (hmJ : SpecMono sJ)
    (h : uba k r e w a H G c b v i p T u z L xT) (lev : ubJ P H)
    (hg : H ≤ G) (ie : i + v ≤ e) (hk : k = r - w) (hs : 3 * w ≤ 2 * r + 3 * i - 4 * v)
    (hv : v = 1 → 2 ≤ r) (hL : 0 ≤ L) (hX : -H ≤ xT)
    (cost : Near Mode53.g.spec G H a r w i L xT yT)
    (mix : Near sW G H a r w i L xT yW)
    (jet : Near sJ G H a r w i L xT yJ)
    (hjl : useJLogZ = true → G = H → (0 ≤ L → 2 * H ≤ L) ∧ (4 * H ≤ L → 6 * H ≤ L))
    (hok : checkTreeList (if useMt then FullField.nearMt else FullField.near)
      (goalRow24 d true (mtScale useMt) C E 0 :: pushRows (mtRows useMt ++ nearExtraRows) (ubaBaseRows24 P))
      (mixJetNearRows sW sJ useJLogZ) tn = true) :
    0 ≤ d.price k r e w a G c b v i (p + mtScale useMt * max (T - 2) 0) T u z L xT yT e + C * yW + E * yJ := by
  by_contra hneg
  rcases tn with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩⟩ <;>
    simp only [mixJetNearRows, checkTreeList, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
  obtain ⟨h0, h1, h2, h3, h4⟩ := hok
  set mt : Int := max (T - 2) 0
  have hmt0 : 0 ≤ mt := le_max_right _ _
  have hmtT : T - 2 ≤ mt := le_max_left _ _
  obtain ⟨M1, nu1, lmu1, xmu1, nuq1, rest1, eqn1⟩ := cost
  obtain ⟨M2, nu2, lmu2, xmu2, nuq2, rest2, eqn2⟩ := mix
  obtain ⟨M3, nu3, lmu3, xmu3, nuq3, rest3, eqn3⟩ := jet
  set U : Int := min M1 (min M2 M3)
  have hU1 : U ≤ M1 := min_le_left _ _
  have hU2 : U ≤ M2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hU3 : U ≤ M3 := le_trans (min_le_right _ _) (min_le_right _ _)
  have nuU : 4 * (a + 2 * G - w - r) ≤ U ∨ 4 * G - 2 * (r + i) ≤ U := by
    by_cases hle : 4 * (a + 2 * G - w - r) ≤ 4 * G - 2 * (r + i)
    · left; have : 4 * (a + 2 * G - w - r) ≤ M1 := by rcases nu1 with h | h <;> omega
      have : 4 * (a + 2 * G - w - r) ≤ M2 := by rcases nu2 with h | h <;> omega
      have : 4 * (a + 2 * G - w - r) ≤ M3 := by rcases nu3 with h | h <;> omega
      exact le_min ‹_› (le_min ‹_› ‹_›)
    · right; have : 4 * G - 2 * (r + i) ≤ M1 := by rcases nu1 with h | h <;> omega
      have : 4 * G - 2 * (r + i) ≤ M2 := by rcases nu2 with h | h <;> omega
      have : 4 * G - 2 * (r + i) ≤ M3 := by rcases nu3 with h | h <;> omega
      exact le_min ‹_› (le_min ‹_› ‹_›)
  have nuqU : 4 * G - H < U → 4 * G ≤ L ∧ 4 * G ≤ U := by
    intro hlt
    have ⟨qL, q1⟩ := nuq1 (by omega)
    have ⟨_, q2⟩ := nuq2 (by omega)
    have ⟨_, q3⟩ := nuq3 (by omega)
    exact ⟨qL, le_min q1 (le_min q2 q3)⟩
  have rv : 2 * v ≤ r := h.twoV73 hv
  have hH := h.q.hH
  have hgoal : ZValid [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, U]
      (goalRow24 d true (mtScale useMt) C E 0) := by
    refine mkRow_valid ?_
    simp only [Line53.price, Line53.val, zero_mul, mul_zero, add_zero, zero_add] at hneg
    simp only [goalRow24, termsVal, evalAt, ↓reduceIte]
    linarith
  have hnearEx : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, U] nearExtraRows := by
    unfold nearExtraRows
    exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
  have hbase : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, U]
      (goalRow24 d true (mtScale useMt) C E 0 :: pushRows (mtRows useMt ++ nearExtraRows) (ubaBaseRows24 P)) :=
    ⟨hgoal, AllZ_push (AllZ_append (allZ_mtRows (fun _ => hmtT)) hnearEx) (allZ_ubaBase24 h lev)⟩
  have fw : FieldWit k r e w a H G c b v i p T u z L xT yT yW yJ mt 0 U (if useMt then FullField.nearMt else FullField.near) :=
    ⟨by omega, hmt0, le_rfl, (fun _ => rfl), (by cases useMt <;> simp [ffHasHb0, ffIsNear]),
     (by cases useMt <;> simp [ffIsZero]), (fun _ => hg), (by cases useMt <;> simp [ffIsFar]),
     (fun _ => ⟨nuU, nuqU⟩), (by cases useMt <;> simp [ffIsMain]),
     (by cases useMt <;> simp [ffIs2H]), (by cases useMt <;> simp [ffIs3H])⟩
  rcases h.step hg with hGH | h2HG
  · have hMg : SpecMono Mode53.g.spec := by simp [SpecMono, Mode53.spec, ubL]
    obtain ⟨g1, g2, g3, g4⟩ := nearSpec_cases (by omega) hMg hU1 (eqn1 hGH)
    obtain ⟨w1, w2, w3, w4⟩ := nearSpec_cases (by omega) hmW hU2 (eqn2 hGH)
    obtain ⟨j1, j2, j3, j4⟩ := nearSpec_cases (by omega) hmJ hU3 (eqn3 hGH)
    have hjl2 : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, U] (optRow useJLogZ r_L2H) :=
      allZ_optRow fun hu => mkRow_valid (by have := (hjl hu hGH).1 hL; simp [termsVal, evalAt]; omega)
    by_cases q1 : U ≤ H
    · have := g1 q1; have := w1 q1; have := j1 q1
      apply checkTree24_sound h fw t0 _ _ h0
      exact AllZ_push (AllZ_append ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hjl2) hbase
    · by_cases q2 : U ≤ 2 * H
      · obtain ⟨l2, x2, y2⟩ := g2 (by omega) q2
        have ⟨_, _, wy2⟩ := w2 (by omega) q2
        have ⟨_, _, jy2⟩ := j2 (by omega) q2
        apply checkTree24_sound h fw t1 _ _ h1
        exact AllZ_push (AllZ_append ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
          mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hjl2) hbase
      · by_cases q3 : U ≤ 3 * H
        · obtain ⟨l3, x3, y3⟩ := g3 (by omega) q3
          have ⟨_, _, wy3⟩ := w3 (by omega) q3
          have ⟨_, _, jy3⟩ := j3 (by omega) q3
          apply checkTree24_sound h fw t2 _ _ h2
          exact AllZ_push (AllZ_append ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
            mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hjl2) hbase
        · obtain ⟨l4, x4, y4⟩ := g4 (by omega)
          have ⟨_, _, wy4⟩ := w4 (by omega)
          have ⟨_, _, jy4⟩ := j4 (by omega)
          have hjl6 : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, U] (optRow useJLogZ r_L6H) :=
            allZ_optRow fun hu => mkRow_valid (by have := (hjl hu hGH).2 l4; simp [r_L6H, termsVal, evalAt]; omega)
          apply checkTree24_sound h fw t3 _ _ h3
          exact AllZ_push (AllZ_append (AllZ_append ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
            mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
            mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hjl2) hjl6) hbase
  · have hne : G ≠ H := by omega
    have yr1 := rest1 hne; have yr2 := rest2 hne; have yr3 := rest3 hne
    have hmw0 := hmW.2.2.2; have hmj0 := hmJ.2.2.2
    have hy1 : -3 * H + 3 * U ≤ yT := by simp [Mode53.spec, ubL] at yr1; nlinarith
    have hy2 : sW.rest * H + sW.multi * U ≤ yW := by nlinarith
    have hy3 : sJ.rest * H + sJ.multi * U ≤ yJ := by nlinarith
    apply checkTree24_sound h fw t4 _ _ h4
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; linarith),
      mkRow_valid (by simp [termsVal, evalAt]; linarith),
      mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
private theorem mixJet_main_aux {k r e w a H G c b v i p T u z L xT yT yW yJ P C E : Int} {d : Line53}
    {sW sJ : Spec} {useJLogZ usePsi3H useMt : Bool} {tm : List ZTree}
    (h : uba k r e w a H G c b v i p T u z L xT) (lev : ubJ P H) (hb0 : H ∣ 4 * (k - r + w))
    (high : High53 k r e w a H G b v i) (cost : Mode53.g.main H (k - r + w) G L xT yT)
    (restW : 2 * H ≤ G → sW.rest * H ≤ yW) (mainW : G = H → Main sW H (k - r + w) L xT yW)
    (restJ : 2 * H ≤ G → sJ.rest * H ≤ yJ) (mainJ : G = H → Main sJ H (k - r + w) L xT yJ)
    (hjl : useJLogZ = true → G = H → 0 ≤ L → 2 * H ≤ L)
    (hp3 : usePsi3H = true → G = H → 4 * (k - r + w) = 3 * H → -3 * H ≤ yW)
    (hok : checkMainListOpt
      (goalRow24 d true (mtScale useMt) C E 0 :: pushRows (mtRows useMt ++ mainExtraRows) (ubaBaseRows24 P))
      (mixJetMainCases sW sJ useJLogZ usePsi3H useMt) tm = true) :
    0 ≤ d.price k r e w a G c b v i (p + mtScale useMt * max (T - 2) 0) T u z L xT yT e + C * yW + E * yJ := by
  by_contra hneg
  rcases tm with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, _ | ⟨t8, _ | ⟨t9, _ | ⟨t10, _ | ⟨t11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [mixJetMainCases, checkMainListOpt, Bool.and_true, Bool.and_false, Bool.and_eq_true, Bool.false_eq_true] at hok <;> try contradiction
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hok
  set mt : Int := max (T - 2) 0
  have hmt0 : 0 ≤ mt := le_max_right _ _
  have hmtT : T - 2 ≤ mt := le_max_left _ _
  have hgoal : ZValid [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0]
      (goalRow24 d true (mtScale useMt) C E 0) := by
    refine mkRow_valid ?_
    simp only [Line53.price, Line53.val, zero_mul, mul_zero, add_zero, zero_add] at hneg
    simp only [goalRow24, termsVal, evalAt, ↓reduceIte]
    linarith
  have hg := high.hi; have ie := high.src; have hw := high.hw
  have heq := high.eq; have hw2 := high.w2; have hw5 := high.w5
  obtain ⟨lm, la, lb⟩ := h.peak high
  have hmainEx : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0] mainExtraRows := by
    unfold mainExtraRows
    exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega), trivial⟩
  have hbase : AllZ [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0]
      (goalRow24 d true (mtScale useMt) C E 0 :: pushRows (mtRows useMt ++ mainExtraRows) (ubaBaseRows24 P)) :=
    ⟨hgoal, AllZ_push (AllZ_append (allZ_mtRows (fun _ => hmtT)) hmainEx) (allZ_ubaBase24 h lev)⟩
  have hH := h.q.hH
  obtain ⟨rest, hb2, hb3, one, se⟩ := cost
  have fwMain : FieldWit k r e w a H G c b v i p T u z L xT yT yW yJ mt 0 0 (if useMt then FullField.mainMt else FullField.main) :=
    ⟨by omega, hmt0, le_rfl, (fun _ => rfl), (fun _ => hb0), (by cases useMt <;> simp [ffIsZero]),
     (fun _ => hg), (by cases useMt <;> simp [ffIsFar]), (by cases useMt <;> simp [ffIsNear]),
     (fun _ => high), (by cases useMt <;> simp [ffIs2H]), (by cases useMt <;> simp [ffIs3H])⟩
  rcases h.bucket hg with hGH | ⟨hG2, hcG⟩ | ⟨hG3, hc3⟩ | ⟨hG4, hc4⟩
  · obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := mainSpec_cases hH (mainW hGH)
    obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7⟩ := mainSpec_cases hH (mainJ hGH)
    rcases one hGH with ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2⟩ | ⟨c1,c2,c3,c4⟩ | ⟨c1,c2,c3⟩ | ⟨c1,c2,c3,_⟩ | ⟨c1,c2⟩
    · have := w0 (by omega); have := j0 (by omega)
      have hjl2 := allZ_optRow (b := useJLogZ) (r := r_L2H) (env := [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0])
        (fun hu => mkRow_valid (by have := hjl hu hGH c2; simp [termsVal, evalAt]; omega))
      apply checkTree24_sound h fwMain t0 _ _ h0
      exact AllZ_push (AllZ_append ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hjl2) hbase
    · have := w1 (by omega); have := j1 (by omega)
      apply checkTree24_sound h fwMain t1 _ _ h1
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · have := w2 (by omega); have := j2 (by omega)
      have hjl2 := allZ_optRow (b := useJLogZ) (r := r_L2H) (env := [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0])
        (fun hu => mkRow_valid (by have := hjl hu hGH c2; simp [termsVal, evalAt]; omega))
      apply checkTree24_sound h fwMain t2 _ _ h2
      exact AllZ_push (AllZ_append ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hjl2) hbase
    · have := w3 (by omega); have := j3 (by omega)
      have hp3r := allZ_optRow (b := usePsi3H) (r := r_y_ge 20 (-3)) (env := [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0])
        (fun hu => mkRow_valid (by have := hp3 hu hGH (by omega); simp [termsVal, evalAt]; omega))
      apply checkTree24_sound h fwMain t3 _ _ h3
      exact AllZ_push (AllZ_append ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hp3r) hbase
    · have := w4 (by omega); have := j4 (by omega)
      have hjl2 := allZ_optRow (b := useJLogZ) (r := r_L2H) (env := [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0])
        (fun hu => mkRow_valid (by have := hjl hu hGH c2; simp [termsVal, evalAt]; omega))
      apply checkTree24_sound h fwMain t4 _ _ h4
      exact AllZ_push (AllZ_append ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hjl2) hbase
    · have := w5 (by omega); have := j5 (by omega)
      apply checkTree24_sound h fwMain t5 _ _ h5
      exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
    · obtain ⟨wy6, skW⟩ := w6 (by omega)
      obtain ⟨jy6, skJ⟩ := j6 (by omega)
      have hskF : (sW.skip || sJ.skip) = false := by rw [skW, skJ]; rfl
      rw [if_neg (by rw [hskF]; decide)] at h6
      have hjl2 := allZ_optRow (b := useJLogZ) (r := r_L2H) (env := [1, k, r, e, w, a, a - a % 2, H, G, c, b, v, i, p, T, u, z, L, xT, yT, yW, yJ, mt, 0, 0])
        (fun hu => mkRow_valid (by have := hjl hu hGH c2; simp [termsVal, evalAt]; omega))
      apply checkTree24_sound h fwMain t6 _ _ h6
      exact AllZ_push (AllZ_append ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt]; omega),
        mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
        mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hjl2) hbase
    · have := w7 c1; have := j7 c1
      rcases se hGH c1 with ⟨e7, y7⟩ | ge8
      · apply checkTree24_sound h fwMain t7 _ _ h7
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
          mkRow_valid (by simp [termsVal, evalAt] at *; linarith),
          mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
      · apply checkTree24_sound h fwMain t8 _ _ h8
        exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt]; omega),
          mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
          mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have hy := rest (by omega); have hyw := restW (by omega); have hyj := restJ (by omega)
    have fw2 : FieldWit k r e w a H G c b v i p T u z L xT yT yW yJ mt 0 0 (if useMt then FullField.main2HMt else FullField.main2H) :=
      ⟨by omega, hmt0, le_rfl, (fun _ => rfl), (fun _ => hb0), (by cases useMt <;> simp [ffIsZero]),
       (fun _ => hg), (by cases useMt <;> simp [ffIsFar]), (by cases useMt <;> simp [ffIsNear]),
       (fun _ => high), (fun _ => hb2 hG2), (by cases useMt <;> simp [ffIs3H])⟩
    apply checkTree24_sound h fw2 t9 _ _ h9
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
      mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have hy := rest (by omega); have hyw := restW (by omega); have hyj := restJ (by omega)
    have fw3 : FieldWit k r e w a H G c b v i p T u z L xT yT yW yJ mt 0 0 (if useMt then FullField.main3HMt else FullField.main3H) :=
      ⟨by omega, hmt0, le_rfl, (fun _ => rfl), (fun _ => hb0), (by cases useMt <;> simp [ffIsZero]),
       (fun _ => hg), (by cases useMt <;> simp [ffIsFar]), (by cases useMt <;> simp [ffIsNear]),
       (fun _ => high), (by cases useMt <;> simp [ffIs2H]), (fun _ => hb3 hG3)⟩
    apply checkTree24_sound h fw3 t10 _ _ h10
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
      mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
  · have hy := rest (by omega); have hyw := restW (by omega); have hyj := restJ (by omega)
    apply checkTree24_sound h fwMain t11 _ _ h11
    exact AllZ_push ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), mkRow_valid (by simp [termsVal, evalAt]; omega),
      mkRow_valid (by simp [termsVal, evalAt, Mode53.spec, ubL] at *; omega),
      mkRow_valid (by simp [termsVal, evalAt]; linarith), mkRow_valid (by simp [termsVal, evalAt]; linarith), trivial⟩ hbase
theorem mixRules62_cert (sel : FifthJet.Trial) (P : Int) (d : Line53) (C : Int)
    (tz tf tn tm : List ZTree)
    (hok : checkMixJetGen (ubq sel) ujE false false false false false P d C 0 tz tf tn tm = true) :
    MixRules62 sel P d C := by
  unfold checkMixJetGen at hok
  simp only [Bool.and_eq_true] at hok
  have hmW : SpecMono (ubq sel) := by cases sel <;> simp [SpecMono, ubq, psiSpec, auxSpec, skipSpec]
  have hmJ : SpecMono ujE := by simp [SpecMono, ujE]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
    have hzj : ube.ubf.Zero ujE H (k - r + w) z L xT 0 := by
      rcases mix with ⟨a,b,c,_⟩|⟨a,b,c,d,_⟩|⟨a,_⟩|⟨a,d,_⟩|⟨a,_⟩|⟨a,c,_⟩|⟨a,d,_⟩|⟨a,_⟩
      · exact .inl ⟨a,b,c,le_rfl⟩
      · exact .inr (.inl ⟨a,b,c,d,by simp [ujE]⟩)
      · exact .inr (.inr (.inl ⟨a,by simp [ujE]⟩))
      · exact .inr (.inr (.inr (.inl ⟨a,d,by simp [ujE]⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨a,by simp [ujE]⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,c,by simp [ujE]⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,d,by simp [ujE]⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a,by simp [ujE]⟩))))))
    have res := mixJet_zero_aux (useHz := false) (useD := false) (usePsi := false) (useMt := false)
      h lev hb0 hz cost mix hzj (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hok.1.1.1
    simpa [mtScale] using res
  · intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
    have res := mixJet_far_aux (useMt := false) (sJ := ujE) (yJ := 0)
      h lev hb0 hg ie hw hf hp cost mix (by simp [ujE]) hok.1.1.2
    simpa [mtScale] using res
  · intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
    have hnj : Near ujE G H a r w i L xT 0 := by
      obtain ⟨M, nu, lmu, xmu, nuq, _, eqn⟩ := cost
      refine ⟨M, nu, lmu, xmu, nuq, fun _ => by simp [ujE], fun hGH => ?_⟩
      rcases eqn hGH with ⟨a,_⟩|⟨a,b,c,_⟩|⟨a,b,c,_⟩|⟨a,b,_⟩
      · exact .inl ⟨a, by simp [ujE]⟩
      · exact .inr (.inl ⟨a, b, c, by simp [ujE]⟩)
      · exact .inr (.inr (.inl ⟨a, b, c, by simp [ujE]⟩))
      · exact .inr (.inr (.inr ⟨a, b, by simp [ujE]⟩))
    have res := mixJet_near_aux (useJLogZ := false) (useMt := false) hmW hmJ
      h lev hg ie hk hs hv hL hX cost mix hnj (fun h => by cases h) hok.1.2
    simpa [mtScale] using res
  · intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
    have hmj : G = H → Main ujE H (k - r + w) L xT 0 := fun hGH => by
      rcases cost.2.2.2.1 hGH with ⟨a,b,c,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,_⟩|⟨a,b,c,_⟩|⟨a,b,_⟩|⟨a,b,_,_⟩|⟨a,_⟩
      · exact .inl ⟨a,b,c,by simp [ujE]⟩
      · exact .inr (.inl ⟨a,b,by simp [ujE]⟩)
      · exact .inr (.inr (.inl ⟨a,b,by simp [ujE]⟩))
      · exact .inr (.inr (.inr (.inl ⟨a,by simp [ujE]⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨a,b,c,by simp [ujE]⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,by simp [ujE]⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,by simp [ujE],rfl⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a,by simp [ujE]⟩))))))
    have res := mixJet_main_aux (useJLogZ := false) (usePsi3H := false) (useMt := false)
      h lev hb0 high cost restY mainY (fun _ => by simp [ujE]) hmj (fun h => by cases h) (fun h => by cases h) hok.2
    simpa [mtScale] using res
theorem jRulesB72_cert (mode : FifthJet.Branch) (sel : FifthJet.Trial) (P : Int) (d : Line53) (C E : Int)
    (tz tf tn tm : List ZTree)
    (hok : checkMixJetGen (ubq sel) (urn mode) true (isBranchD mode) (isTrialPsi sel) (isBranchZ mode) true P d C E tz tf tn tm = true) :
    JRulesB72 mode sel P d C E := by
  unfold checkMixJetGen at hok
  simp only [Bool.and_eq_true] at hok
  have hmW : SpecMono (ubq sel) := by cases sel <;> simp [SpecMono, ubq, psiSpec, auxSpec, skipSpec]
  have hmJ : SpecMono (urn mode) := by cases mode <;> simp [SpecMono, urn, eSpec, dSpec, ujE]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet hay hdiv hpsi2
    have res := mixJet_zero_aux (useHz := true) (useD := isBranchD mode) (usePsi := isTrialPsi sel) (useMt := true)
      h lev hb0 hz cost mix jet (fun _ => hdiv)
      (fun hu hz0 h4 => by cases mode <;> simp [isBranchD] at hu; exact (hay rfl hz0).1 h4)
      (fun hu hz0 h4 => by cases mode <;> simp [isBranchD] at hu; exact (hay rfl hz0).2 h4)
      (fun hu hz0 h4 => by cases sel <;> simp [isTrialPsi] at hu; exact hpsi2 rfl hz0 h4)
      hok.1.1.1
    simpa [mtScale] using res
  · intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
    have res := mixJet_far_aux (useMt := true) h lev hb0 hg ie hw hf hp cost mix jet hok.1.1.2
    simpa [mtScale] using res
  · intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
    have res := mixJet_near_aux (useJLogZ := isBranchZ mode) (useMt := true) hmW hmJ
      h lev hg ie hk hs hv hL hX cost mix jet
      (fun hu hGH => by cases mode <;> simp [isBranchZ] at hu; exact logs rfl hGH)
      hok.1.2
    simpa [mtScale] using res
  · intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex3
    have res := mixJet_main_aux (useJLogZ := isBranchZ mode) (usePsi3H := true && isTrialPsi sel && isBranchD mode) (useMt := true)
      h lev hb0 high cost restY mainY jr jm
      (fun hu hGH hL => by cases mode <;> simp [isBranchZ] at hu; exact (logs rfl hGH).1 hL)
      (fun hu hGH h4 => by cases sel <;> cases mode <;> simp [isTrialPsi, isBranchD] at hu; exact ex3 rfl rfl hGH h4)
      hok.2
    simpa [mtScale] using res
theorem uAos_cert (sel : FifthJet.Trial) (P : Int) (d : Line53) (C E : Int)
    (tz tf tn tm : List ZTree)
    (hok : checkMixJetGen (ubq sel) urj false false false false false P d C E tz tf tn tm = true) :
    uAos sel P d C E := by
  unfold checkMixJetGen at hok
  simp only [Bool.and_eq_true] at hok
  have hmW : SpecMono (ubq sel) := by cases sel <;> simp [SpecMono, ubq, psiSpec, auxSpec, skipSpec]
  have hmJ : SpecMono urj := by simp [SpecMono, urj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
    have res := mixJet_zero_aux (useHz := false) (useD := false) (usePsi := false) (useMt := false)
      h lev hb0 hz cost mix jet (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hok.1.1.1
    simpa [mtScale] using res
  · intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
    have res := mixJet_far_aux (useMt := false) h lev hb0 hg ie hw hf hp cost mix jet hok.1.1.2
    simpa [mtScale] using res
  · intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet _
    have res := mixJet_near_aux (useJLogZ := false) (useMt := false) hmW hmJ
      h lev hg ie hk hs hv hL hX cost mix jet (fun h => by cases h) hok.1.2
    simpa [mtScale] using res
  · intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm _
    have res := mixJet_main_aux (useJLogZ := false) (usePsi3H := false) (useMt := false)
      h lev hb0 high cost restY mainY jr jm (fun h => by cases h) (fun h => by cases h) hok.2
    simpa [mtScale] using res
theorem evC {P : Int} {d : Line53} (tz ts tm : ZTree)
    (hok : checkEvenRules53 P d tz ts tm = true) : EvenRules53 P d :=
  evenRules53_cert P d tz ts tm hok
theorem rC {m : Mode53} {P : Int} {d : Line53} (tz tf tn tm : List ZTree)
    (hok : (m != .even) && checkRules53Gen m P d 0 false tz tf tn tm = true) : Rules53 m P d := by
  simp only [Bool.and_eq_true, bne_iff_ne] at hok
  exact rules53_cert m P d tz tf tn tm hok.1 hok.2
theorem spC {m : Mode53} {P : Int} {d : Line53} {u73 : Int} (tz tf tn tm : List ZTree)
    (hok : (m != .even) && checkRules53Gen m P d u73 true tz tf tn tm = true) : RulesSp73 m P d u73 := by
  simp only [Bool.and_eq_true, bne_iff_ne] at hok
  exact rulesSp73_cert m P d u73 tz tf tn tm hok.1 hok.2
theorem mC {sel : FifthJet.Trial} {P : Int} {d : Line53} {C : Int} (tz tf tn tm : List ZTree)
    (hok : checkMixJetGen (ubq sel) ujE false false false false false P d C 0 tz tf tn tm = true) : MixRules62 sel P d C :=
  mixRules62_cert sel P d C tz tf tn tm hok
theorem jC {mode : FifthJet.Branch} {sel : FifthJet.Trial} {P : Int} {d : Line53} {C E : Int} (tz tf tn tm : List ZTree)
    (hok : checkMixJetGen (ubq sel) (urn mode) true (isBranchD mode) (isTrialPsi sel) (isBranchZ mode) true P d C E tz tf tn tm = true) : JRulesB72 mode sel P d C E :=
  jRulesB72_cert mode sel P d C E tz tf tn tm hok
theorem aC {sel : FifthJet.Trial} {P : Int} {d : Line53} {C E : Int} (tz tf tn tm : List ZTree)
    (hok : checkMixJetGen (ubq sel) urj false false false false false P d C E tz tf tn tm = true) : uAos sel P d C E :=
  uAos_cert sel P d C E tz tf tn tm hok
end MixJetAndUAos
end ProximityPrize.SubmissionBinaryLower.ZCert76
end ZCert76Sec
