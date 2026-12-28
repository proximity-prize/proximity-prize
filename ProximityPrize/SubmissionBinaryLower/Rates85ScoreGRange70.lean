import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
section ProofsJoinPayG128x72
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem k_D {P:ℤ} (hp0:128<=P):Rules53 .g P ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have a7:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨m,R,um,U,uv,av,s,ur,ue,yn,ya,ay,cm,rb⟩,C,D,l,E,n,f,S,_,_,B0,o,W,_,_,V,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have a9:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,A,D0,F⟩|⟨B,A⟩|⟨B,A⟩|⟨B,A⟩|⟨B,A⟩
  ·rcases h.ucJ with ⟨I,J⟩|⟨I,J⟩|⟨I,J,N,d⟩|⟨I,J,N,d⟩|⟨I,J,N,d⟩|⟨I,J,N,d⟩|⟨I,J,N,d⟩
   ·obtain K|K:=step53 e 0
    ·obtain O|O:=h.byT74 0
     ·linarith only[C,n,E,S,D,ez,ezr,B,A,F,I,K,O]
     ·obtain Q|Q:=step53 k (-1)
      ·linarith only[C,n,o,V,S,D,ezr,B,A,F,K,O,Q]
      ·rcases h.vCases with j|⟨j,E0,F0,G0,t,H0⟩
       ·linarith only[C,V,E,D,s,ezr,erz,A,F,K,O,Q,j]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        clear * - I t;omega
    ·linarith only[C,f,E,D,m,ez,ezr,erz,B,A,F,I,K]
   ·obtain K|K:=step53 e 0
    ·obtain O|O:=step53 k (-1)
     ·linarith only[C,n,o,V,S,D,U,B,A,F,I,K,O]
     ·rcases h.vCases with Q|⟨Q,x,I0,J0,K0,A0⟩
      ·linarith only[C,f,V,E,D,U,B,A,F,I,K,O,Q]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       linarith only[C,f,E,D,W,B,A,F,J,K,Q,x,A0,vr]
    ·linarith only[C,f,E,D,m,U,ez,erz,B,A,F,I,K]
   ·linarith only[C,E,S,D,W,R,ez,ezr,erz,B,A,F,J,N]
   ·linarith only[C,E,S,D,W,R,ez,ezr,erz,B,A,F,J,N]
   ·linarith only[C,E,S,D,W,R,ez,ezr,erz,B,A,F,J,N]
   ·linarith only[C,E,S,D,W,R,ez,ezr,erz,B,A,F,J,N]
   ·linarith only[C,E,S,D,W,R,ez,ezr,erz,B,A,F,J,N]
  ·linarith only[C,l,o,V,E,D,m,R,U,a7,ezr,erz,B,A]
  ·linarith only[C,l,B0,V,E,D,R,U,a7,ez,ezr,erz,B,A]
  ·linarith only[C,l,B0,V,E,D,R,U,a7,ez,ezr,erz,B,A]
  ·linarith only[C,l,f,E,D,U,uv,s,a7,ez,kz,kwz,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have a7:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨l,J,m,D,K,V,f,n,o,s,t,x,R,rb⟩,S,E,I,F,_,N,Q,j,_,d,U,_,_,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have a9:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,a8,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩;rcases hf with A|A;linarith only[S,I,U,F,Q,E,J,D,K,f,a7,hg,ie,C,A];linarith only[S,I,d,N,F,Q,E,J,D,V,a7,hg,ie,B,C,A];rcases hf with A|A;linarith only[S,I,U,F,Q,E,J,D,K,a7,hg,ie,B,C,A];linarith only[S,I,d,N,F,Q,E,J,D,V,a7,hg,ie,B,C,A];rcases id hp with A|⟨A,W⟩|A;linarith only[a7,B,A];linarith only[N,U,F,Q,E,D,K,R,a7,ie,gr,a8,B,O,W];linarith only[I,N,F,E,J,D,K,R,a7,ie,gr,a8,hw,O,A];linarith only[I,j,N,F,E,D,K,R,a7,ie,gr,a8,hw,B,O];linarith only[I,N,F,E,J,D,K,R,a7,ie,gr,a8,hw,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have a7:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨m,O,n,C,Q,R,o,d,s,t,x,ay,f,rb⟩,J,D,_,E,_,U,F,_,_,j,W,_,l,_,_,_,V,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,I⟩|⟨B,I,S,N⟩|⟨B,I,S,N⟩|⟨B,I,S⟩;rcases nu with A|A;linarith only[J,V,E,F,D,O,C,R,a7,hg,ie,hk,hs,lmu,B,I,A];linarith only[J,W,l,E,F,D,C,Q,a7,hg,ie,hs,lmu,B,I,A];rcases nu with A|A;linarith only[J,V,E,F,D,O,C,R,a7,hg,ie,hk,hs,B,I,N,A];linarith only[J,U,W,E,F,D,C,Q,a7,hg,ie,hs,B,I,N,A];rcases nu with A|A;linarith only[J,V,E,F,D,O,C,R,a7,hg,ie,hk,hs,lmu,B,N,A];linarith only[J,U,W,E,F,D,C,Q,a7,hg,ie,hs,lmu,B,N,A];linarith only[J,j,U,E,F,D,C,d,a7,ie,hk,rv,K,B,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[V,E,F,D,O,C,R,f,a7,ie,hk,hs,hL,lmu,K,y,A];linarith only[U,E,F,D,C,Q,d,f,a7,ie,hs,rv,lmu,K,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have a7:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,o,um,J,uv,U,uk,ur,ue,yn,ya,ay,cm,rb⟩,O,D,R,E,D0,S,W,E0,_,V,G0,H0,f,_,_,_,A0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have a9:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,ai,ab,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,j⟩|⟨B,j⟩|⟨B,j⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,K,Q,C0⟩|⟨C,K,Q⟩|⟨C,K,Q⟩|⟨C,K⟩|⟨C,K,Q,C0⟩|⟨C,K,Q⟩|⟨C,K,Q,_⟩|⟨C,K⟩
   ·linarith only[D0,G0,A0,f,W,a7,hg,hw,high.eq,C]
   ·linarith only[D0,G0,A0,f,W,a7,hg,hw,high.eq,C]
   ·linarith only[O,E0,D0,W,D,J,U,a7,hg,ie,la,hw,high.eq,C,K,Q]
   ·linarith only[O,R,V,f,E,W,D,o,J,U,a7,hg,ie,high.eq,C,K]
   ·linarith only[O,V,f,E,W,D,o,J,U,a7,hg,ie,high.eq,C,K,C0]
   ·linarith only[O,R,V,f,E,W,D,o,J,U,a7,hg,ie,high.eq,C,Q]
   ·rcases h.ubv high with ⟨A,F⟩|⟨A,F,N,l⟩|⟨A,F,N,l⟩|⟨A,F,N,l,x⟩|⟨A,F,N,l,x⟩;rcases h.vCases with I|⟨I,d,s,t,m,n⟩;linarith only[O,V,E,D,U,a7,ie,lm,high.eq,high.w2,B,C,K,Q,A,I];clear * - A m;omega;rcases h.vCases with I|⟨I,d,s,t,m,n⟩;linarith only[O,V,S,E,D,J,a7,high.eq,high.w2,B,C,K,Q,A,F,I];linarith only[O,S,E,D,H0,a7,ie,high.eq,high.w2,B,C,K,Q,I,d,n];rcases h.vCases with I|⟨I,d,s,t,m,n⟩;linarith only[O,S,A0,E,D,J,a7,lm,high.eq,B,C,K,Q,A,F,I];linarith only[E0,S,high.w2,N,I,d];linarith only[O,S,E,D,J,a7,ie,lm,high.eq,B,C,K,Q,A,F,N];linarith only[O,S,E,D,J,a7,ie,lm,high.eq,B,C,K,Q,A,F,N]
   ·rcases se B C with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨A,F⟩|⟨A,F,N,l⟩|⟨A,F,N,l⟩|⟨A,F,N,l,x⟩|⟨A,F,N,l,x⟩;rcases h.vCases with I|⟨I,d,s,t,m,n⟩;linarith only[O,R,V,E,D,U,a7,ie,lm,high.eq,high.w2,B,C,y7,A,I];clear * - A m;omega;linarith only[O,R,S,E,D,J,a7,ie,high.eq,high.w2,B,C,y7,A,F,N];rcases h.vCases with I|⟨I,d,s,t,m,n⟩;linarith only[O,R,S,A0,E,D,J,a7,lm,high.eq,B,C,y7,A,F,I];linarith only[E0,S,high.w2,N,I,d];linarith only[O,R,S,E,D,J,a7,ie,lm,high.eq,B,C,y7,A,F,N];linarith only[O,R,S,E,D,J,a7,ie,lm,high.eq,B,C,y7,A,F,N]
    ·linarith only[O,R,S,E,D,J,uv,a7,ie,lm,high.eq,high.w2,high.w5,B,K,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ai B with A|⟨A,F⟩|A;linarith only[R,V,f,E,W,D,o,J,U,a7,ie,high.eq,B,j,y,A];linarith only[V,f,E,W,D,o,J,U,a7,ie,high.eq,B,j,y,A,F];rcases h.vCases with I|⟨I,d,s,t,m,n⟩;linarith only[R,V,E,D,J,U,a7,ie,lm,high.eq,high.w2,B,j,y,A,I];linarith only[R,S,E,D,H0,a7,ie,high.eq,high.w2,B,j,y,A,I,d,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ab B with A|⟨A,F,N⟩|A;linarith only[R,V,f,E,W,D,o,J,U,cm,a7,ie,high.eq,B,y,A];linarith only[V,S,E,W,D,J,U,cm,a7,ie,lm,high.w2,B,y,A,F];linarith only[R,f,E,D,J,uv,cm,a7,ie,lm,high.eq,high.w2,high.w5,B,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,V,E,W,D,o,J,U,a7,ie,lm,high.eq,high.w2,B,j,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end ProofsJoinPayG128x72
section ProofsScoreGRange70
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem k_C:Rules53 .g 128 ⟨27444720445,8722361722,-13484026484,2981182562,3760848180,-6742014742,-1831803643,0,164975483,13484034484,0,100000006000,-2025762747,100,199347461,0,136486545⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨S,C,U,D,V,W,d,f,j,l,m,n,o,s⟩,E,F,K,I,N,J,R,_,_,_,_,_,_,_,O,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,Q,P⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,J,N,I,F,C,D,ezr,erz,kz,A,B,P]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,K,J,N,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,K,J,N,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,K,J,N,O,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,K,J,I,R,F,C,D,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨n,D,o,E,U,Q,s,t,x,yn,ya,ay,N,rb⟩,j,F,K,I,l,J,O,_,_,S,_,_,_,_,_,_,_,_,_,m⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a7,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,V⟩|⟨A,C,V⟩|⟨A,C⟩
  ·rcases hf with B|B
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,J,m,I,O,F,D,E,U,N,hg,ie,C,B]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,S,J,I,O,F,D,E,Q,N,hg,ie,A,C,B]
  ·rcases hf with B|B
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,J,I,O,F,D,E,U,N,hg,ie,A,C,B]
   ·rcases h.far1 hg more A with d|d
    ·obtain W|W:=h.byR74 70
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,J,l,I,O,F,D,E,Q,N,hg,A,C,B,W]
     ·rcases h.bucket hg with P|⟨P,R⟩|⟨P,R⟩|⟨P,R⟩
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[j,K,S,J,I,O,F,D,E,ie,A,C,W,P]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,S,J,I,O,F,D,E,Q,ie,A,C,B,P,R]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,S,J,I,O,F,D,E,Q,ie,A,C,B,P,R]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,S,J,I,O,F,D,E,Q,ie,A,C,B,P,R]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,S,J,I,O,F,D,E,Q,N,ie,A,C,B,d]
  ·rcases id hp with B|⟨B,f⟩|B
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[A,B]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[J,I,F,D,E,N,hg,ie,ef,gr,a7,A,V,f]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,J,I,F,D,E,U,N,ie,gr,a7,hw,V,B]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,J,I,F,D,E,U,N,ie,gr,a7,hw,A,V]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,J,I,F,D,E,U,N,ie,gr,a7,hw,A,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,D,l,E,S,U,m,n,o,W,s,t,V,x⟩,N,F,_,I,_,J,K,_,_,Q,_,_,_,_,d,_,f,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,R,P⟩|⟨B,C,R,P⟩|⟨B,C,R⟩
   ·rcases nu with A|A
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,Q,J,I,K,F,D,E,U,hg,ie,hs,hL,B,C,A]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,J,I,K,F,D,E,S,hg,ie,hs,hL,B,C,A]
   ·rcases nu with A|A
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,Q,J,I,K,F,D,E,U,hg,ie,hs,B,C,P,A]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,J,I,K,F,D,E,S,hg,ie,hs,B,C,P,A]
   ·rcases nu with A|A
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,Q,J,I,K,F,D,E,U,hg,ie,hs,B,C,P,A]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,J,I,K,F,D,E,S,hg,ie,hs,B,C,P,A]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,Q,J,d,I,K,F,D,E,hs,rv,O,B,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,J,f,I,K,F,D,E,V,ie,hs,hL,lmu,O,y,A]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[J,I,K,F,h.oddLimit,D,E,W,V,ie,hs,rv,lmu,O,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,f,um,I,uv,m,uk,ur,ue,yn,ya,ay,cm,rb⟩,N,C,R,E,W,O,j,B0,_,V,K0,d,I0,_,_,_,C0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,a8,a9,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,P,S,J0⟩|⟨B,P,S⟩|⟨B,P,S⟩|⟨B,P⟩|⟨B,P,S,J0⟩|⟨B,P,S⟩|⟨B,P,S,_⟩|⟨B,P⟩
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[W,K0,C0,I0,j,hg,hw,high.eq,B]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[W,K0,C0,I0,j,hg,hw,high.eq,B]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,B0,W,j,C,f,I,hg,ie,la,hw,high.eq,B,P,S]
   ·obtain D|D:=h.byR74 57
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,W,E,C,f,I,m,hg,ie,la,high.eq,B,P,D]
    ·rcases h.ueM high with ⟨A,U⟩|A|⟨A,U,o,s⟩|⟨A,U,o,s⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,V,O,E,j,C,m,ie,high.eq,F,B,P,D,A]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,V,O,E,C,f,I,ie,high.eq,F,B,P,D,A]
     ·obtain J|J:=ubS (ubj a) (by decide) 0
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ay,U,J]
      ·obtain Q|Q:=step53 r 116
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[W,I0,j,hg,ie,high.eq,B,D,U,Q]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,O,E,j,C,d,I,ie,high.eq,F,B,P,U,Q]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[B0,W,K0,I0,j,hg,hw,high.eq,B,o]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,V,O,E,j,C,f,I,m,hg,ie,high.eq,B,P,J0]
   ·obtain D|D:=step53 r 89
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,B0,W,j,C,f,I,m,hg,ie,high.eq,B,S,D]
    ·rcases h.vCases with A|⟨A,U,o,s,A0,t⟩
     ·obtain J|J:=step53 a 0
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,V,O,E,C,f,I,high.eq,F,B,S,D,A,J]
      ·obtain Q|Q:=step53 k 83
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,W,E,j,C,f,I,ie,F,B,S,D,Q]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,V,O,E,C,f,I,high.eq,F,B,S,A,J,Q]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,O,E,j,C,d,hg,ie,high.eq,B,S,A,U,t]
   ·rcases h.ubv high with ⟨D,K⟩|⟨D,K,l,x⟩|⟨D,K,l,x⟩|⟨D,K,l,x,F0⟩|⟨D,K,l,x,F0⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,O,E,C,uv,m,ie,lm,high.eq,high.w2,F,B,P,S,D]
    ·obtain A|A:=h.byR74 42
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,B0,W,C0,E,C,d,I,hg,lm,high.w2,B,P,S,A]
     ·rcases h.vCases with J|⟨J,G0,M0,N0,O0,H0⟩
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,V,O,E,C,d,I,high.eq,F,B,P,S,K,A,J]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,O,E,C,d,ie,high.eq,F,B,P,S,A,J,G0,H0]
    ·rcases h.vCases with A|⟨A,U,o,s,A0,t⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,O,C0,E,C,d,I,lm,high.eq,F,B,P,S,K,A]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[B0,O,high.w2,l,A,U]
    ·rcases h.vCases with A|⟨A,U,o,s,A0,t⟩
     ·obtain J|J:=ubS (ubj a) (by decide) 0
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[W,ay,ie,lm,high.eq,K,J]
      ·obtain Q|Q:=step53 k 106
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,W,E,C,d,I,ya,ie,lm,high.eq,F,B,P,S,J,Q]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,V,O,E,C,d,I,hg,high.eq,B,P,S,K,A,Q]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ie,high.w2,K,A,U]
    ·rcases h.vCases with A|⟨A,U,o,s,A0,t⟩
     ·obtain J|J:=ubS (ubj a) (by decide) 0
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[W,ay,ie,lm,high.eq,K,J]
      ·obtain Q|Q:=step53 k 106
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,W,E,C,d,I,ya,ie,lm,high.eq,F,B,P,S,J,Q]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,V,O,E,C,d,I,hg,high.eq,B,P,S,K,A,Q]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ie,high.w2,K,A,U]
   ·rcases se F B with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,K⟩|⟨D,K,l,x⟩|⟨D,K,l,x⟩|⟨D,K,l,x,F0⟩|⟨D,K,l,x,F0⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,O,E,C,uv,m,ie,lm,high.eq,high.w2,F,B,y7,D]
     ·obtain A|A:=h.byR74 42
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,B0,W,C0,E,C,d,I,hg,lm,high.w2,B,y7,A]
      ·rcases h.vCases with J|⟨J,G0,M0,N0,O0,H0⟩
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,V,O,E,C,d,I,high.eq,F,B,y7,K,A,J]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,O,E,C,d,ie,high.eq,F,B,y7,A,J,G0,H0]
     ·rcases h.vCases with A|⟨A,U,o,s,A0,t⟩
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,O,C0,E,C,d,I,lm,high.eq,F,B,y7,K,A]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[B0,O,high.w2,l,A,U]
     ·rcases h.vCases with A|⟨A,U,o,s,A0,t⟩
      ·obtain J|J:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[W,ay,ie,lm,high.eq,K,J]
       ·obtain Q|Q:=step53 k 138
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,W,E,C,d,I,ya,ie,lm,high.eq,F,B,y7,J,Q]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,V,O,E,C,d,I,hg,high.eq,eq7,y7,K,A,Q]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ie,high.w2,K,A,U]
     ·rcases h.vCases with A|⟨A,U,o,s,A0,t⟩
      ·obtain J|J:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[W,ay,ie,lm,high.eq,K,J]
       ·obtain Q|Q:=step53 k 138
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,W,E,C,d,I,ya,ie,lm,high.eq,F,B,y7,J,Q]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,V,O,E,C,d,I,hg,high.eq,eq7,y7,K,A,Q]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ie,high.w2,K,A,U]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,R,V,O,E,C,f,I,ie,lm,high.eq,high.w2,F,P,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases a8 F with D|⟨D,K⟩|D
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[R,V,O,E,j,C,f,I,m,ie,high.eq,F,n,y,D]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[V,O,E,j,C,f,I,m,ie,high.eq,F,n,y,D,K]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[R,V,O,E,C,f,I,ie,lm,high.eq,high.w2,F,n,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases a9 F with D|⟨D,K,l⟩|D
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[R,V,O,E,j,C,f,I,m,ie,high.eq,F,n,y,D]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[V,O,E,j,C,f,I,m,ie,lm,F,n,y,D,K]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[R,V,O,E,C,f,I,ie,lm,high.eq,high.w2,F,n,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[R,V,O,E,j,C,f,I,ie,la,high.eq,high.w2,F,n,y]
theorem k_E:Rules53 .g 128 ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨U,C,V,D,W,d,f,j,l,m,n,o,s,t⟩,E,F,K,I,N,J,_,S,O,_,_,_,_,_,P,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,Q,R⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,J,N,I,F,C,D,ezr,erz,kz,A,B,Q,R]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,K,O,J,N,P,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,K,O,J,N,P,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,K,O,J,N,P,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,K,O,S,J,I,F,C,D,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,E,um,F,O,d,uk,ur,ue,yn,ya,ay,Q,rb⟩,n,I,K,J,B0,N,S,D,W,_,_,_,_,_,_,_,o,_,_,s⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a7,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,f⟩|⟨A,C,f⟩|⟨A,C⟩
  ·rcases hf with B|B
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,W,D,N,s,J,S,I,E,F,O,Q,hg,C,B]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,W,D,N,s,J,S,I,E,F,O,d,Q,hg,C,B]
  ·rcases hf with B|B
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,W,D,N,J,S,I,E,F,O,Q,hg,A,C,B]
   ·rcases h.far1 hg more A with R|R
    ·obtain j|j:=h.byR74 70
     ·rcases h.vCases with P|⟨P,U,t,l,x,A0⟩
      ·obtain V|V:=step53 k 57
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,D,B0,o,J,S,I,E,F,Q,hg,A,C,B,R,V]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,D,N,o,J,I,E,F,Q,hg,A,C,B,R,P,V]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[D,hg,A,B,j,U,l]
     ·rcases h.bucket hg with P|⟨P,U⟩|⟨P,U⟩|⟨P,U⟩
      ·obtain V|V:=step53 k 59
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[n,K,D,N,J,S,I,E,F,A,C,R,j,P,V]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[n,K,D,N,J,I,E,F,O,A,C,R,j,P,V]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,D,N,J,S,I,E,F,O,d,A,C,B,R,P,U]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,D,N,J,S,I,E,F,O,d,A,C,B,R,P,U]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,D,N,J,S,I,E,F,O,d,A,C,B,R,P,U]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,W,D,N,J,S,I,E,F,O,d,Q,A,C,B,R]
  ·rcases id hp with B|⟨B,m⟩|B
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[A,B]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[W,D,N,J,S,I,E,F,O,Q,gr,a7,A,f,m]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,W,D,N,J,I,E,F,O,Q,gr,a7,hw,f,B]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,W,D,N,J,I,E,F,O,Q,gr,a7,hw,A,f]
  ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[K,W,D,N,J,I,E,F,O,Q,gr,a7,hw,A,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,F,um,I,S,W,uk,ur,ue,yn,ya,ay,j,rb⟩,O,D,_,K,t,N,R,E,_,_,_,x,_,_,A0,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,J,V⟩|⟨B,C,J,V⟩|⟨B,C,J⟩
   ·rcases nu with A|A
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,E,N,K,R,D,F,I,S,W,hg,hs,hL,hX,B,C,A]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,E,N,K,R,D,F,I,S,hg,hs,hL,hX,B,C,A]
   ·rcases nu with A|A
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,E,N,K,R,D,F,I,S,W,hg,hs,B,C,J,V,A]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,E,N,K,R,D,F,I,S,hg,hs,B,C,J,V,A]
   ·rcases nu with A|A
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,E,N,K,R,D,F,I,S,W,hg,hs,B,C,J,V,A]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,E,N,K,R,D,F,I,S,hg,hs,B,C,J,V,A]
   ·rcases h.vCases with A|⟨A,n,o,l,s,m⟩
    ·obtain Q|Q:=step53 w 0
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,N,A0,K,D,f,F,I,hk,P,B,C,J,A,Q]
     ·obtain U|U:=step53 k 0
      ·obtain d|d:=step53 b 0
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,E,t,R,D,F,I,hk,P,B,C,J,Q,U,d]
       ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,E,K,R,D,f,F,I,hk,P,B,C,J,A,d]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,E,N,K,D,F,I,hk,P,B,C,J,A,Q,U]
    ·have vr:=hv A
     obtain Q|Q:=h.byR74 0
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,vr,Q]
     ·obtain U|U:=step53 k 2
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[N,ie,hk,A,l,Q,U]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,E,N,K,D,x,hk,P,B,C,J,A,m,Q,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,N,K,R,D,F,I,S,W,j,hk,hL,hX,lmu,P,y,A]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E,N,K,R,D,F,I,S,j,hs,rv,lmu,xmu,P,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,n,um,N,s,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,Q,D,O,E,L0,F,o,I,J,_,H0,V,O0,_,_,_,t,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,a8,a9,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,R⟩|⟨A,R⟩|⟨A,R⟩
  ·specialize one A
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨K,P,j,M0⟩|⟨K,P,j⟩|⟨K,P,j⟩|⟨K,P⟩|⟨K,P,j,M0⟩|⟨K,P,j⟩|⟨K,P,j,_⟩|⟨K,P⟩
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[L0,H0,t,O0,o,hg,hw,high.eq,K]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[L0,H0,t,O0,o,hg,hw,high.eq,K]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,J,L0,H0,o,D,n,N,hg,ie,la,hw,high.eq,K,P,j]
   ·obtain B|B:=step53 r 116
    ·rcases h.vCases with C|⟨C,W,G0,D0,E0,x⟩
     ·obtain d|d:=h.byR74 57
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,O,J,I,L0,t,E,D,n,N,hg,la,high.eq,K,P,d]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,O,J,F,E,o,D,n,N,A,K,P,B,C,d]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[hg,high.eq,K,B,W,D0]
    ·rcases h.vCases with C|⟨C,W,G0,D0,E0,x⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,O,J,I,F,E,o,D,n,N,A,K,P,B,C]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,O,J,I,F,E,D,V,high.eq,A,K,P,B,C,W,x]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,I,F,E,o,D,n,N,s,av,hg,high.eq,K,P,j,M0]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,O,I,F,E,o,D,n,N,s,av,hg,high.eq,K,P,j]
   ·rcases h.ubv high with ⟨B,S⟩|⟨B,S,U,B0⟩|⟨B,S,U,B0⟩|⟨B,S,U,B0,I0⟩|⟨B,S,U,B0,I0⟩
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,J,I,F,H0,E,D,s,high.w2,high.w5,A,K,P,j,B]
    ·rcases h.vCases with C|⟨C,W,G0,D0,E0,x⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,J,F,t,E,D,V,N,lm,high.eq,A,K,P,j,U,C]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,J,I,F,E,D,V,high.eq,high.w2,A,K,P,j,C,W,x]
    ·rcases h.vCases with C|⟨C,W,G0,D0,E0,x⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,J,I,F,t,E,D,V,N,lm,high.eq,A,K,P,j,C]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[I,F,high.w2,U,C,W]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,J,F,E,D,V,N,ie,lm,high.eq,A,K,P,j,S,U]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,J,F,E,D,V,N,ie,lm,high.eq,A,K,P,j,S,U]
   ·rcases se A K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨B,S⟩|⟨B,S,U,B0⟩|⟨B,S,U,B0⟩|⟨B,S,U,B0,I0⟩|⟨B,S,U,B0,I0⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,O,J,I,F,H0,E,D,s,high.w2,high.w5,A,K,y7,B]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,O,J,I,F,E,D,V,N,s,high.eq,high.w2,A,K,y7,U]
     ·rcases h.vCases with C|⟨C,W,G0,D0,E0,x⟩
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,O,J,I,F,t,E,D,V,N,lm,high.eq,A,K,y7,C]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[I,F,high.w2,U,C,W]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,O,J,F,E,D,V,N,ie,lm,high.eq,A,K,y7,S,U]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,O,J,F,E,D,V,N,ie,lm,high.eq,A,K,y7,S,U]
    ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[Q,O,J,I,F,E,D,n,N,s,high.w2,high.w5,A,P,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases a8 A with B|⟨B,S⟩|B
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,I,F,E,o,D,n,N,s,av,high.eq,A,R,y,B]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[J,I,F,E,o,D,n,N,s,av,high.eq,A,R,y,B,S]
   ·rcases h.vCases with C|⟨C,W,G0,D0,E0,x⟩
    ·rcases h.ubv high with ⟨d,f⟩|⟨d,f,l,A0⟩|⟨d,f,l,A0⟩|⟨d,f,l,A0,J0⟩|⟨d,f,l,A0,J0⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,I,F,t,E,D,av,lm,high.eq,A,R,y,B,C,d]
     ·obtain m|m:=step53 k 181
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,t,E,D,V,N,lm,high.eq,A,R,y,B,C,l,m]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,I,F,t,E,D,V,N,high.eq,A,R,y,C,l,m]
     ·obtain m|m:=step53 k 181
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[I,lm,high.eq,A,B,C,f,m]
      ·obtain N0|N0:=step53 p 192
       ·obtain C0|C0:=step53 w 341
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[I,high.eq,A,B,C,l,A0,m,N0,C0]
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,I,F,E,D,V,N,lm,high.eq,A,R,y,C,m,C0]
       ·obtain C0|C0:=step53 r 170
        ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[I,t,lm,high.eq,high.w2,A,f,C0]
        ·obtain K0|K0:=step53 w 341
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,I,F,E,D,V,N,A,R,y,B,C,C0,K0]
         ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,I,F,E,D,V,N,lm,high.eq,A,R,y,C,m,K0]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,I,E,D,V,N,lm,high.eq,A,R,y,B,C,f,l]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,I,E,D,V,N,lm,high.eq,A,R,y,B,C,f,l]
    ·rcases h.ubv high with ⟨d,f⟩|⟨d,f,l,A0⟩|⟨d,f,l,A0⟩|⟨d,f,l,A0,J0⟩|⟨d,f,l,A0,J0⟩
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[E0,d]
     ·obtain m|m:=h.byR74 85
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[I,H0,high.eq,high.w2,A,C,W,m]
      ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,F,E,D,V,ie,high.eq,A,R,y,B,C,W,x,m]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[I,F,high.w2,C,W,l]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ie,high.w2,C,W,f]
     ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[ie,high.w2,C,W,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases a9 A with B|⟨B,S,U⟩|B
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,I,F,E,o,D,n,N,s,av,high.eq,A,R,y,B]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[I,F,E,o,D,n,N,la,high.eq,high.w2,A,R,y,B,S,U]
   ·linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,I,F,E,D,n,N,s,high.w2,high.w5,A,R,y,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» :=by first|(clear * -;grind only;done)|ring1) only[O,J,I,F,E,o,D,n,N,s,la,high.eq,high.w2,A,R,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsScoreGRange70
