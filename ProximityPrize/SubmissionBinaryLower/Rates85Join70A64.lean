import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsPrice73bill73F606r0gen71
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uASI {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,g,um,I,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,B,C,E,D,m,K,S,U,_,n,_,N,E0,_,_,_,_,_,F0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[B,F0,E0,D,C,re,g,I,ezr,erz,t0,l0,y0]
  ·linarith only[B,E,K,m,D,C,h.oddLimit,g,I,yn,hmin,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   obtain Q|Q:=ubV hwke (by decide) (-1)
   ·linarith only[m,ez,kwz,Q]
   ·rcases h.neg hz with V|⟨V,o⟩
    ·rcases h.vCases with A|⟨A,s,t,j,x,d⟩
     ·rcases h.ucJ with ⟨J,F⟩|⟨J,F⟩|⟨J,F,O,W⟩|⟨J,F,O,W⟩|⟨J,F,O,W⟩|⟨J,F,O,W⟩|⟨J,F,O,W⟩;linarith only[B,E,U,K,D,S,C,uk,hmin,tf,y0,Q,A,J];obtain l|l:=ubS (ubj a) (by decide) 0;obtain R|R:=step53 e 0;linarith only[B,E,D,S,C,N,I,hmin,tf,y0,Q,V,A,R];linarith only[B,E,K,D,C,N,I,ay,hmin,tf,y0,Q,A,F,l,R];obtain R|R:=step53 w 0;linarith only[B,E,n,K,D,C,N,I,hmin,tf,y0,Q,A,R];linarith only[B,E,U,m,D,S,C,N,I,hmin,ez,tf,y0,R];linarith only[B,E,U,K,D,S,C,N,I,hmin,tf,y0,A,F,O];linarith only[B,E,U,K,D,S,C,N,I,hmin,tf,y0,A,F,O];linarith only[B,E,U,K,D,S,C,N,I,hmin,tf,y0,A,F,O];linarith only[B,E,U,K,D,S,C,N,I,hmin,tf,y0,A,F,O];linarith only[B,E,U,K,D,S,C,N,I,hmin,tf,y0,A,F,O]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv A
      linarith only[B,E,K,D,C,N,hmin,tf,y0,V,A,j,d,ve]
    ·rcases h.vCases with A|⟨A,s,t,j,x,d⟩
     ·linarith only[B,E,n,K,D,C,g,I,hmin,tf,y0,Q,V,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv A
      obtain J|J:=ubV hwke (by decide) 0;linarith only[o,A,ve,J];linarith only[B,E,n,K,D,C,N,hmin,tf,y0,V,A,d,J]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨d,D,g,E,N,S,j,l,m,n,o,s,V,t⟩,O,F,I,J,_,R,K,_,_,W,U,_,_,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,B⟩|⟨C,B⟩;rcases hf with Q|Q;rcases more (by omega) with A|A;linarith only[O,I,R,J,K,F,D,E,N,S,hmin,hg,ie,B,Q,A];linarith only[O,I,U,J,K,F,D,E,N,hmin,hg,ie,C,B,A];rcases more (by omega) with A|A;linarith only[O,I,W,R,J,K,F,D,E,S,hmin,hg,ie,C,B,A];linarith only[O,I,U,J,K,F,D,E,N,hmin,hg,ie,C,B,A];linarith only[I,R,J,K,F,D,E,N,V,hmin,ie,gr,her,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,B,um,C,U,g,uk,ur,ue,yn,ya,ay,j,rb⟩,I,D,_,E,_,S,F,V,_,D0,W,_,F0,_,_,_,E0,_,H0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,O⟩|⟨J,O,l,K⟩|⟨J,O,l,K⟩|⟨J,O,l⟩;rcases nu with A|A;linarith only[I,S,E0,E,F,D,B,C,g,hmin,hg,ie,hk,hL,J,O,A];linarith only[I,W,E,F,D,B,C,U,hmin,hg,ie,hk,hL,J,O,A];rcases nu with A|A;linarith only[I,S,E0,E,F,D,B,C,g,hmin,hg,ie,hk,J,O,K,A];linarith only[I,V,E,F,D,B,C,U,hmin,hg,ie,hk,J,O,K,A];rcases nu with A|A;linarith only[I,S,E0,E,F,D,B,C,g,hmin,hg,ie,hk,lmu,J,K,A];obtain Q|Q:=h.byR74 31;linarith only[I,V,W,E,F,D,B,C,hmin,hg,hk,lmu,J,K,A,Q];obtain R|R:=h.byH74 8;linarith only[I,S,E,F,D,B,C,U,ie,hk,N,O,K,Q,R];obtain m|m:=h.byR74 35;linarith only[I,V,W,E,F,D,B,C,hg,hk,lmu,J,K,A,R,m];obtain n|n:=h.byH74 9;linarith only[I,S,E,F,D,B,C,U,ie,hk,N,O,K,m,n];obtain o|o:=h.byR74 39;linarith only[I,V,W,E,F,D,B,C,hg,hk,lmu,J,K,A,n,o];obtain s|s:=h.byH74 10;linarith only[I,S,E,F,D,B,C,U,ie,hk,N,O,K,o,s];obtain t|t:=h.byR74 43;linarith only[I,V,W,E,F,D,B,C,hg,hk,lmu,J,K,A,s,t];obtain x|x:=h.byH74 11;linarith only[I,S,E,F,D,B,C,U,ie,hk,N,O,K,t,x];obtain A0|A0:=h.byR74 47;linarith only[I,V,W,E,F,D,B,C,hg,hk,lmu,J,K,A,x,A0];obtain B0|B0:=h.byH74 12;linarith only[I,S,E,F,D,B,C,U,ie,hk,N,O,K,A0,B0];obtain C0|C0:=h.byR74 51;linarith only[I,V,W,E,F,D,B,C,hg,hk,lmu,J,K,A,B0,C0];linarith only[I,W,E,F,D,B,C,U,hg,ie,hk,lmu,J,K,A,C0];linarith only[I,D0,S,H0,E,F,D,B,C,hmin,hk,rv,N,J,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[S,E0,E,F,D,B,C,g,j,hmin,ie,hk,rv,lmu,N,y,A];rcases uca nuq with Q|⟨Q,G0⟩;linarith only[V,E,F,D,B,C,U,j,hmin,ie,hk,lmu,N,y,A,Q];rcases h.bucket hg with R|⟨R,d⟩|⟨R,d⟩|⟨R,d⟩;linarith only[hmin,N,R];linarith only[D0,F0,E,F,D,B,C,hmin,ie,hk,rv,N,y,A,Q,d];linarith only[D0,F0,E,F,D,B,C,j,hmin,ie,hk,rv,y,A,Q,R];linarith only[D0,F0,E,F,D,B,C,j,hmin,ie,hk,rv,y,A,Q,d]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,N,um,F,uv,R,uk,ur,ue,yn,ya,ay,cm,rb⟩,K,D,U,J,n,E,Q,x,_,d,A0,l,B0,_,_,_,o,_,_,_⟩:=h.udq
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
  rcases h.bucket hg with C|⟨C,W⟩|⟨C,W⟩|⟨C,W⟩
  ·specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,B,I,m⟩|⟨A,B,I⟩|⟨A,B,I⟩|⟨A,B⟩|⟨A,B,I,m⟩|⟨A,B,I⟩|⟨A,B,I,_⟩|⟨A,B⟩
   ·linarith only[n,A0,o,B0,Q,hmin,hg,hw,high.eq,A]
   ·linarith only[n,A0,o,B0,Q,hmin,hg,hw,high.eq,A]
   ·linarith only[K,x,n,Q,D,N,F,hmin,hg,ie,la,hw,high.eq,A,B,I]
   ·linarith only[K,U,d,E,J,Q,D,N,F,R,hmin,hg,ie,high.eq,A,B]
   ·linarith only[K,d,E,J,Q,D,N,F,R,hmin,hg,ie,high.eq,A,B,m]
   ·linarith only[K,U,d,E,J,Q,D,N,F,R,hmin,hg,ie,high.eq,A,I]
   ·rcases h.ubv high with ⟨V,O⟩|⟨V,O,S,g⟩|⟨V,O,S,g⟩|⟨V,O,S,g,s⟩|⟨V,O,S,g,s⟩;linarith only[K,E,J,D,uv,R,hmin,ie,lm,high.eq,high.w2,C,A,B,I,V];linarith only[K,d,E,J,D,l,F,hmin,ie,high.eq,high.w2,C,A,B,I,O];rcases h.vCases with j|⟨j,t,E0,F0,G0,H0⟩;linarith only[K,E,o,J,D,l,F,hmin,lm,high.eq,C,A,B,I,O,j];linarith only[x,E,high.w2,S,j,t];linarith only[K,E,J,D,l,F,hmin,ie,lm,high.eq,C,A,B,I,O,S];linarith only[K,E,J,D,l,F,hmin,ie,lm,high.eq,C,A,B,I,O,S]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[K,U,E,J,D,N,F,hmin,ie,lm,high.eq,high.w2,high.w5,C,A,y7]
    ·linarith only[K,U,E,J,D,N,F,hmin,ie,lm,high.eq,high.w2,high.w5,C,B,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,E,J,Q,D,N,F,R,hmin,ie,lm,high.eq,high.w2,C,W,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,d,E,J,Q,D,N,F,R,cm,hmin,ie,high.eq,high.w2,C,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,E,J,D,N,F,R,hmin,ie,lm,la,high.eq,high.w2,C,W,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPrice73bill73F606r0gen71
