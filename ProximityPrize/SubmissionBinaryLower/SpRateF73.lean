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
