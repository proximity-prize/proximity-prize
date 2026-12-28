import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsJoinPayG128x72
section

namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uA2k {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨m,R,um,U,uv,av,s,ur,ue,yn,ya,ay,cm,rb⟩,C,D,l,E,n,f,S,_,_,B0,o,W,_,_,V,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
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
  ·linarith only[C,l,o,V,E,D,m,R,U,hmin,ezr,erz,B,A]
  ·linarith only[C,l,B0,V,E,D,R,U,hmin,ez,ezr,erz,B,A]
  ·linarith only[C,l,B0,V,E,D,R,U,hmin,ez,ezr,erz,B,A]
  ·linarith only[C,l,f,E,D,U,uv,s,hmin,ez,kz,kwz,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨l,J,m,D,K,V,f,n,o,s,t,x,R,rb⟩,S,E,I,F,_,N,Q,j,_,d,U,_,_,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩;rcases hf with A|A;linarith only[S,I,U,F,Q,E,J,D,K,f,hmin,hg,ie,C,A];linarith only[S,I,d,N,F,Q,E,J,D,V,hmin,hg,ie,B,C,A];rcases hf with A|A;linarith only[S,I,U,F,Q,E,J,D,K,hmin,hg,ie,B,C,A];linarith only[S,I,d,N,F,Q,E,J,D,V,hmin,hg,ie,B,C,A];rcases id hp with A|⟨A,W⟩|A;linarith only[hmin,B,A];linarith only[N,U,F,Q,E,D,K,R,hmin,ie,gr,her,B,O,W];linarith only[I,N,F,E,J,D,K,R,hmin,ie,gr,her,hw,O,A];linarith only[I,j,N,F,E,D,K,R,hmin,ie,gr,her,hw,B,O];linarith only[I,N,F,E,J,D,K,R,hmin,ie,gr,her,hw,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨m,O,n,C,Q,R,o,d,s,t,x,ay,f,rb⟩,J,D,_,E,_,U,F,_,_,j,W,_,l,_,_,_,V,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,I⟩|⟨B,I,S,N⟩|⟨B,I,S,N⟩|⟨B,I,S⟩;rcases nu with A|A;linarith only[J,V,E,F,D,O,C,R,hmin,hg,ie,hk,hs,lmu,B,I,A];linarith only[J,W,l,E,F,D,C,Q,hmin,hg,ie,hs,lmu,B,I,A];rcases nu with A|A;linarith only[J,V,E,F,D,O,C,R,hmin,hg,ie,hk,hs,B,I,N,A];linarith only[J,U,W,E,F,D,C,Q,hmin,hg,ie,hs,B,I,N,A];rcases nu with A|A;linarith only[J,V,E,F,D,O,C,R,hmin,hg,ie,hk,hs,lmu,B,N,A];linarith only[J,U,W,E,F,D,C,Q,hmin,hg,ie,hs,lmu,B,N,A];linarith only[J,j,U,E,F,D,C,d,hmin,ie,hk,rv,K,B,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[V,E,F,D,O,C,R,f,hmin,ie,hk,hs,hL,lmu,K,y,A];linarith only[U,E,F,D,C,Q,d,f,hmin,ie,hs,rv,lmu,K,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,o,um,J,uv,U,uk,ur,ue,yn,ya,ay,cm,rb⟩,O,D,R,E,D0,S,W,E0,_,V,G0,H0,f,_,_,_,A0,_,_,_⟩:=h.udq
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
  rcases h.bucket hg with B|⟨B,j⟩|⟨B,j⟩|⟨B,j⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,K,Q,C0⟩|⟨C,K,Q⟩|⟨C,K,Q⟩|⟨C,K⟩|⟨C,K,Q,C0⟩|⟨C,K,Q⟩|⟨C,K,Q,_⟩|⟨C,K⟩
   ·linarith only[D0,G0,A0,f,W,hmin,hg,hw,high.eq,C]
   ·linarith only[D0,G0,A0,f,W,hmin,hg,hw,high.eq,C]
   ·linarith only[O,E0,D0,W,D,J,U,hmin,hg,ie,la,hw,high.eq,C,K,Q]
   ·linarith only[O,R,V,f,E,W,D,o,J,U,hmin,hg,ie,high.eq,C,K]
   ·linarith only[O,V,f,E,W,D,o,J,U,hmin,hg,ie,high.eq,C,K,C0]
   ·linarith only[O,R,V,f,E,W,D,o,J,U,hmin,hg,ie,high.eq,C,Q]
   ·rcases h.ubv high with ⟨A,F⟩|⟨A,F,N,l⟩|⟨A,F,N,l⟩|⟨A,F,N,l,x⟩|⟨A,F,N,l,x⟩;rcases h.vCases with I|⟨I,d,s,t,m,n⟩;linarith only[O,V,E,D,U,hmin,ie,lm,high.eq,high.w2,B,C,K,Q,A,I];clear * - A m;omega;rcases h.vCases with I|⟨I,d,s,t,m,n⟩;linarith only[O,V,S,E,D,J,hmin,high.eq,high.w2,B,C,K,Q,A,F,I];linarith only[O,S,E,D,H0,hmin,ie,high.eq,high.w2,B,C,K,Q,I,d,n];rcases h.vCases with I|⟨I,d,s,t,m,n⟩;linarith only[O,S,A0,E,D,J,hmin,lm,high.eq,B,C,K,Q,A,F,I];linarith only[E0,S,high.w2,N,I,d];linarith only[O,S,E,D,J,hmin,ie,lm,high.eq,B,C,K,Q,A,F,N];linarith only[O,S,E,D,J,hmin,ie,lm,high.eq,B,C,K,Q,A,F,N]
   ·rcases se B C with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨A,F⟩|⟨A,F,N,l⟩|⟨A,F,N,l⟩|⟨A,F,N,l,x⟩|⟨A,F,N,l,x⟩;rcases h.vCases with I|⟨I,d,s,t,m,n⟩;linarith only[O,R,V,E,D,U,hmin,ie,lm,high.eq,high.w2,B,C,y7,A,I];clear * - A m;omega;linarith only[O,R,S,E,D,J,hmin,ie,high.eq,high.w2,B,C,y7,A,F,N];rcases h.vCases with I|⟨I,d,s,t,m,n⟩;linarith only[O,R,S,A0,E,D,J,hmin,lm,high.eq,B,C,y7,A,F,I];linarith only[E0,S,high.w2,N,I,d];linarith only[O,R,S,E,D,J,hmin,ie,lm,high.eq,B,C,y7,A,F,N];linarith only[O,R,S,E,D,J,hmin,ie,lm,high.eq,B,C,y7,A,F,N]
    ·linarith only[O,R,S,E,D,J,uv,hmin,ie,lm,high.eq,high.w2,high.w5,B,K,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 B with A|⟨A,F⟩|A;linarith only[R,V,f,E,W,D,o,J,U,hmin,ie,high.eq,B,j,y,A];linarith only[V,f,E,W,D,o,J,U,hmin,ie,high.eq,B,j,y,A,F];rcases h.vCases with I|⟨I,d,s,t,m,n⟩;linarith only[R,V,E,D,J,U,hmin,ie,lm,high.eq,high.w2,B,j,y,A,I];linarith only[R,S,E,D,H0,hmin,ie,high.eq,high.w2,B,j,y,A,I,d,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 B with A|⟨A,F,N⟩|A;linarith only[R,V,f,E,W,D,o,J,U,cm,hmin,ie,high.eq,B,y,A];linarith only[V,S,E,W,D,J,U,cm,hmin,ie,lm,high.w2,B,y,A,F];linarith only[R,f,E,D,J,uv,cm,hmin,ie,lm,high.eq,high.w2,high.w5,B,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,V,E,W,D,o,J,U,hmin,ie,lm,high.eq,high.w2,B,j,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end ProofsJoinPayG128x72

section ProofsScoreGRange70
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDBI:Rules53 .g 128 ⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨U,C,V,D,W,d,f,j,l,m,n,o,s,t⟩,E,F,K,I,N,J,_,S,O,_,_,_,_,_,P,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,Q,R⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,J,N,I,F,C,D,ezr,erz,kz,A,B,Q,R]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,O,J,N,P,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,O,J,N,P,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,O,J,N,P,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,O,S,J,I,F,C,D,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,D,um,E,O,d,uk,ur,ue,yn,ya,ay,Q,rb⟩,n,F,J,I,B0,K,S,N,W,_,_,_,_,_,_,_,o,_,_,s⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,f⟩|⟨A,C,f⟩|⟨A,C⟩
  ·rcases hf with B|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,W,N,K,s,I,S,F,D,E,O,Q,hg,C,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,W,N,K,s,I,S,F,D,E,O,d,Q,hg,C,B]
  ·rcases hf with B|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,W,N,K,I,S,F,D,E,O,Q,hg,A,C,B]
   ·rcases h.far1 hg more A with R|R
    ·obtain j|j:=h.byR74 70
     ·rcases h.vCases with P|⟨P,U,t,l,x,A0⟩
      ·obtain V|V:=step53 k 57
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,N,B0,o,I,S,F,D,E,Q,hg,A,C,B,R,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,N,K,o,I,F,D,E,Q,hg,A,C,B,R,P,V]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,hg,A,B,j,U,l]
     ·rcases h.bucket hg with P|⟨P,U⟩|⟨P,U⟩|⟨P,U⟩
      ·obtain V|V:=step53 k 59
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,J,K,I,S,F,D,E,ie,A,C,R,j,P,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,J,K,I,F,D,E,O,ie,A,C,R,j,P,V]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,N,K,I,S,F,D,E,O,d,A,C,B,R,P,U]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,N,K,I,S,F,D,E,O,d,A,C,B,R,P,U]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,N,K,I,S,F,D,E,O,d,A,C,B,R,P,U]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,W,N,K,I,S,F,D,E,O,d,Q,A,C,B,R]
  ·rcases id hp with B|⟨B,m⟩|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[A,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,K,I,S,F,D,E,O,Q,ie,gr,her,A,f,m]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,W,N,K,I,F,D,E,O,Q,gr,her,hw,f,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,W,N,K,I,F,D,E,O,Q,gr,her,hw,A,f]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,W,N,K,I,F,D,E,O,Q,gr,her,hw,A,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨x,I,um,J,P,U,uk,ur,f,yn,ya,ay,W,rb⟩,Q,D,_,E,_,F,N,O,_,_,_,o,_,_,s,_,_,_,t,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,K,S⟩|⟨B,C,K,S⟩|⟨B,C,K⟩
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,F,E,N,D,I,J,P,U,hg,hs,hL,hX,B,C,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,F,E,N,D,I,J,P,hg,hs,hL,hX,B,C,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,F,E,N,D,I,J,P,U,hg,hs,B,C,K,S,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,F,E,N,D,I,J,P,hg,hs,B,C,K,S,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,F,E,N,D,I,J,P,U,hg,hs,B,C,K,S,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,F,E,N,D,I,J,P,hg,hs,B,C,K,S,A]
   ·rcases h.vCases with A|⟨A,j,l,m,n,d⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,F,s,t,E,D,I,J,f,hs,R,B,C,K,A]
    ·have vr:=hv A
     obtain V|V:=h.byR74 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,vr,V]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,F,E,N,D,o,ie,hs,R,B,C,K,A,d,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,F,E,N,D,I,J,P,U,W,hk,hL,hX,lmu,R,y,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,F,E,N,D,I,J,P,W,hs,rv,lmu,xmu,R,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,m,um,K,x,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,W,D,N,F,K0,E,t,O,I,I0,G0,V,P0,_,_,_,C0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,S⟩|⟨B,S⟩|⟨B,S⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,R,j,O0⟩|⟨J,R,j⟩|⟨J,R,j⟩|⟨J,R⟩|⟨J,R,j,O0⟩|⟨J,R,j⟩|⟨J,R,j,_⟩|⟨J,R⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K0,G0,C0,P0,t,hg,hw,high.eq,J]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K0,G0,C0,P0,t,hg,hw,high.eq,J]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,I,K0,G0,t,D,m,K,hg,ie,la,hw,high.eq,J,R,j]
   ·obtain C|C:=step53 r 116
    ·rcases h.vCases with A|⟨A,P,D0,A0,B0,n⟩
     ·obtain U|U:=h.byR74 57
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,N,I,O,K0,C0,F,D,m,K,hg,la,high.eq,J,R,U]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,N,I,I0,E,F,t,D,m,K,B,J,R,A,U]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,J,C,P,A0]
    ·rcases h.vCases with A|⟨A,P,D0,A0,B0,n⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,N,I,O,E,F,t,D,m,K,B,J,R,C,A]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,N,I,O,E,F,D,V,high.eq,B,J,R,C,A,P,n]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,O,E,F,t,D,m,K,x,av,hg,high.eq,J,R,j,O0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,N,O,E,F,t,D,m,K,x,av,hg,high.eq,J,R,j]
   ·rcases h.ubv high with ⟨C,Q⟩|⟨C,Q,f,F0⟩|⟨C,Q,f,F0⟩|⟨C,Q,f,F0,L0⟩|⟨C,Q,f,F0,L0⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,I,O,E,G0,F,D,x,high.w2,high.w5,B,J,R,j,C]
    ·rcases h.vCases with A|⟨A,P,D0,A0,B0,n⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,I,E,C0,F,D,V,K,lm,high.eq,high.w2,B,J,R,j,A]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,I,O,E,F,D,V,high.eq,high.w2,B,J,R,j,A,P,n]
    ·rcases h.vCases with A|⟨A,P,D0,A0,B0,n⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,I,E,C0,F,D,V,K,lm,high.eq,B,J,R,j,Q,A]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,high.w2,f,A,P]
    ·rcases h.vCases with A|⟨A,P,D0,A0,B0,n⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,I,I0,E,F,D,V,K,lm,high.eq,B,J,R,j,Q,A]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,Q,A,P]
    ·rcases h.vCases with A|⟨A,P,D0,A0,B0,n⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,I,I0,E,F,D,V,K,lm,high.eq,B,J,R,j,Q,A]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,Q,A,P]
   ·rcases se B J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨C,Q⟩|⟨C,Q,f,F0⟩|⟨C,Q,f,F0⟩|⟨C,Q,f,F0,L0⟩|⟨C,Q,f,F0,L0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,N,I,O,E,G0,F,D,x,high.w2,high.w5,B,J,y7,C]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,N,I,E,F,D,V,K,x,ie,high.eq,high.w2,B,J,y7,f]
     ·rcases h.vCases with A|⟨A,P,D0,A0,B0,n⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,N,I,E,C0,F,D,V,K,lm,high.eq,B,J,y7,Q,A]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,high.w2,f,A,P]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,N,I,E,F,D,V,K,ie,lm,high.eq,B,J,y7,Q,f]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,N,I,E,F,D,V,K,ie,lm,high.eq,B,J,y7,Q,f]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,N,I,O,E,F,D,m,K,x,high.w2,high.w5,B,R,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 B with C|⟨C,Q⟩|C
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,O,E,F,t,D,m,K,x,av,high.eq,B,S,y,C]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,O,E,F,t,D,m,K,x,av,high.eq,B,S,y,C,Q]
   ·rcases h.vCases with A|⟨A,P,D0,A0,B0,n⟩
    ·rcases h.ubv high with ⟨U,d⟩|⟨U,d,o,E0⟩|⟨U,d,o,E0⟩|⟨U,d,o,E0,M0⟩|⟨U,d,o,E0,M0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,I0,E,F,D,av,lm,high.eq,high.w2,B,S,y,C,A,U]
     ·obtain l|l:=h.byR74 85
      ·obtain H0|H0:=step53 k 181
       ·obtain s|s:=step53 r 170
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K0,G0,C0,lm,high.eq,B,d,s]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,F,D,V,K,high.eq,B,S,y,C,A,o,l,H0,s]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,E,C0,F,D,V,K,high.eq,B,S,y,A,o,l,H0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,I0,E,F,D,V,K,high.eq,B,S,y,C,A,d,l]
     ·obtain l|l:=step53 k 181
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,lm,high.eq,B,C,A,d,l]
      ·obtain H0|H0:=step53 p 192
       ·obtain s|s:=step53 w 341
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,high.eq,B,C,A,o,E0,l,H0,s]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,O,E,F,D,V,K,lm,high.eq,B,S,y,A,l,s]
       ·obtain s|s:=step53 r 170
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,C0,lm,high.eq,high.w2,B,d,s]
        ·obtain N0|N0:=step53 w 341
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,O,E,F,D,V,K,B,S,y,C,A,s,N0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,O,E,F,D,V,K,lm,high.eq,B,S,y,A,l,N0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,I0,E,F,D,V,K,lm,high.eq,B,S,y,C,A,d]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,I0,E,F,D,V,K,lm,high.eq,B,S,y,C,A,d]
    ·rcases h.ubv high with ⟨U,d⟩|⟨U,d,o,E0⟩|⟨U,d,o,E0⟩|⟨U,d,o,E0,M0⟩|⟨U,d,o,E0,M0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[B0,U]
     ·obtain l|l:=h.byR74 85
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,G0,high.eq,high.w2,B,A,P,l]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,E,F,D,V,ie,high.eq,B,S,y,C,A,P,n,l]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,high.w2,A,P,o]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,A,P,d]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,A,P,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 B with C|⟨C,Q,f⟩|C
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,O,E,F,t,D,m,K,x,av,high.eq,B,S,y,C]
   ·rcases h.vCases with A|⟨A,P,D0,A0,B0,n⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,C0,F,t,D,m,K,lm,la,B,S,y,C,Q,f,A]
    ·obtain U|U:=h.byR74 128
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,G0,high.eq,high.w2,B,A,P,U]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,F,D,V,ie,high.eq,B,S,y,C,Q,f,A,P,n,U]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,O,E,F,D,m,K,x,high.w2,high.w5,B,S,y,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,I,O,E,F,t,D,m,K,x,la,high.eq,high.w2,B,S,y]

theorem uDBJ:Rules53 .g 128 ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨U,C,V,D,W,d,f,j,l,m,n,o,s,t⟩,E,F,K,I,N,J,_,S,O,_,_,_,_,_,P,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,Q,R⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,J,N,I,F,C,D,ezr,erz,kz,A,B,Q,R]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,O,J,N,P,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,O,J,N,P,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,O,J,N,P,I,F,C,D,ezr,erz,A,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,O,S,J,I,F,C,D,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,E,um,F,O,d,uk,ur,ue,yn,ya,ay,Q,rb⟩,n,I,K,J,B0,N,S,D,W,_,_,_,_,_,_,_,o,_,_,s⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,f⟩|⟨A,C,f⟩|⟨A,C⟩
  ·rcases hf with B|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,W,D,N,s,J,S,I,E,F,O,Q,hg,C,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,W,D,N,s,J,S,I,E,F,O,d,Q,hg,C,B]
  ·rcases hf with B|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,W,D,N,J,S,I,E,F,O,Q,hg,A,C,B]
   ·rcases h.far1 hg more A with R|R
    ·obtain j|j:=h.byR74 70
     ·rcases h.vCases with P|⟨P,U,t,l,x,A0⟩
      ·obtain V|V:=step53 k 57
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,B0,o,J,S,I,E,F,Q,hg,A,C,B,R,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,N,o,J,I,E,F,Q,hg,A,C,B,R,P,V]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[D,hg,A,B,j,U,l]
     ·rcases h.bucket hg with P|⟨P,U⟩|⟨P,U⟩|⟨P,U⟩
      ·obtain V|V:=step53 k 59
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,K,D,N,J,S,I,E,F,A,C,R,j,P,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,K,D,N,J,I,E,F,O,A,C,R,j,P,V]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,N,J,S,I,E,F,O,d,A,C,B,R,P,U]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,N,J,S,I,E,F,O,d,A,C,B,R,P,U]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,D,N,J,S,I,E,F,O,d,A,C,B,R,P,U]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,W,D,N,J,S,I,E,F,O,d,Q,A,C,B,R]
  ·rcases id hp with B|⟨B,m⟩|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[A,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[W,D,N,J,S,I,E,F,O,Q,gr,her,A,f,m]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,W,D,N,J,I,E,F,O,Q,gr,her,hw,f,B]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,W,D,N,J,I,E,F,O,Q,gr,her,hw,A,f]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,W,D,N,J,I,E,F,O,Q,gr,her,hw,A,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,F,um,I,S,W,uk,ur,ue,yn,ya,ay,j,rb⟩,O,D,_,K,t,N,R,E,_,_,_,x,_,_,A0,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,J,V⟩|⟨B,C,J,V⟩|⟨B,C,J⟩
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,N,K,R,D,F,I,S,W,hg,hs,hL,hX,B,C,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,N,K,R,D,F,I,S,hg,hs,hL,hX,B,C,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,N,K,R,D,F,I,S,W,hg,hs,B,C,J,V,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,N,K,R,D,F,I,S,hg,hs,B,C,J,V,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,N,K,R,D,F,I,S,W,hg,hs,B,C,J,V,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,N,K,R,D,F,I,S,hg,hs,B,C,J,V,A]
   ·rcases h.vCases with A|⟨A,n,o,l,s,m⟩
    ·obtain Q|Q:=step53 w 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,N,A0,K,D,f,F,I,hk,P,B,C,J,A,Q]
     ·obtain U|U:=step53 k 0
      ·obtain d|d:=step53 b 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,t,R,D,F,I,hk,P,B,C,J,Q,U,d]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,K,R,D,f,F,I,hk,P,B,C,J,A,d]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,N,K,D,F,I,hk,P,B,C,J,A,Q,U]
    ·have vr:=hv A
     obtain Q|Q:=h.byR74 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,vr,Q]
     ·obtain U|U:=step53 k 2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[N,ie,hk,A,l,Q,U]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,E,N,K,D,x,hk,P,B,C,J,A,m,Q,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,N,K,R,D,F,I,S,W,j,hk,hL,hX,lmu,P,y,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,N,K,R,D,F,I,S,j,hs,rv,lmu,xmu,P,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,n,um,N,s,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,Q,D,O,E,L0,F,o,I,J,_,H0,V,O0,_,_,_,t,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,R⟩|⟨A,R⟩|⟨A,R⟩
  ·specialize one A
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨K,P,j,M0⟩|⟨K,P,j⟩|⟨K,P,j⟩|⟨K,P⟩|⟨K,P,j,M0⟩|⟨K,P,j⟩|⟨K,P,j,_⟩|⟨K,P⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[L0,H0,t,O0,o,hg,hw,high.eq,K]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[L0,H0,t,O0,o,hg,hw,high.eq,K]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,J,L0,H0,o,D,n,N,hg,ie,la,hw,high.eq,K,P,j]
   ·obtain B|B:=step53 r 116
    ·rcases h.vCases with C|⟨C,W,G0,D0,E0,x⟩
     ·obtain d|d:=h.byR74 57
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,J,I,L0,t,E,D,n,N,hg,la,high.eq,K,P,d]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,J,F,E,o,D,n,N,A,K,P,B,C,d]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,K,B,W,D0]
    ·rcases h.vCases with C|⟨C,W,G0,D0,E0,x⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,J,I,F,E,o,D,n,N,A,K,P,B,C]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,J,I,F,E,D,V,high.eq,A,K,P,B,C,W,x]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,I,F,E,o,D,n,N,s,av,hg,high.eq,K,P,j,M0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,I,F,E,o,D,n,N,s,av,hg,high.eq,K,P,j]
   ·rcases h.ubv high with ⟨B,S⟩|⟨B,S,U,B0⟩|⟨B,S,U,B0⟩|⟨B,S,U,B0,I0⟩|⟨B,S,U,B0,I0⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,J,I,F,H0,E,D,s,high.w2,high.w5,A,K,P,j,B]
    ·rcases h.vCases with C|⟨C,W,G0,D0,E0,x⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,J,F,t,E,D,V,N,lm,high.eq,A,K,P,j,U,C]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,J,I,F,E,D,V,high.eq,high.w2,A,K,P,j,C,W,x]
    ·rcases h.vCases with C|⟨C,W,G0,D0,E0,x⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,J,I,F,t,E,D,V,N,lm,high.eq,A,K,P,j,C]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,F,high.w2,U,C,W]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,J,F,E,D,V,N,ie,lm,high.eq,A,K,P,j,S,U]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,J,F,E,D,V,N,ie,lm,high.eq,A,K,P,j,S,U]
   ·rcases se A K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨B,S⟩|⟨B,S,U,B0⟩|⟨B,S,U,B0⟩|⟨B,S,U,B0,I0⟩|⟨B,S,U,B0,I0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,J,I,F,H0,E,D,s,high.w2,high.w5,A,K,y7,B]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,J,I,F,E,D,V,N,s,high.eq,high.w2,A,K,y7,U]
     ·rcases h.vCases with C|⟨C,W,G0,D0,E0,x⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,J,I,F,t,E,D,V,N,lm,high.eq,A,K,y7,C]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,F,high.w2,U,C,W]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,J,F,E,D,V,N,ie,lm,high.eq,A,K,y7,S,U]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,J,F,E,D,V,N,ie,lm,high.eq,A,K,y7,S,U]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,J,I,F,E,D,n,N,s,high.w2,high.w5,A,P,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 A with B|⟨B,S⟩|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,I,F,E,o,D,n,N,s,av,high.eq,A,R,y,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[J,I,F,E,o,D,n,N,s,av,high.eq,A,R,y,B,S]
   ·rcases h.vCases with C|⟨C,W,G0,D0,E0,x⟩
    ·rcases h.ubv high with ⟨d,f⟩|⟨d,f,l,A0⟩|⟨d,f,l,A0⟩|⟨d,f,l,A0,J0⟩|⟨d,f,l,A0,J0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,I,F,t,E,D,av,lm,high.eq,A,R,y,B,C,d]
     ·obtain m|m:=step53 k 181
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,t,E,D,V,N,lm,high.eq,A,R,y,B,C,l,m]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,I,F,t,E,D,V,N,high.eq,A,R,y,C,l,m]
     ·obtain m|m:=step53 k 181
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,lm,high.eq,A,B,C,f,m]
      ·obtain N0|N0:=step53 p 192
       ·obtain C0|C0:=step53 w 341
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,high.eq,A,B,C,l,A0,m,N0,C0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,I,F,E,D,V,N,lm,high.eq,A,R,y,C,m,C0]
       ·obtain C0|C0:=step53 r 170
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,t,lm,high.eq,high.w2,A,f,C0]
        ·obtain K0|K0:=step53 w 341
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,I,F,E,D,V,N,A,R,y,B,C,C0,K0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,I,F,E,D,V,N,lm,high.eq,A,R,y,C,m,K0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,I,E,D,V,N,lm,high.eq,A,R,y,B,C,f,l]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,I,E,D,V,N,lm,high.eq,A,R,y,B,C,f,l]
    ·rcases h.ubv high with ⟨d,f⟩|⟨d,f,l,A0⟩|⟨d,f,l,A0⟩|⟨d,f,l,A0,J0⟩|⟨d,f,l,A0,J0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E0,d]
     ·obtain m|m:=h.byR74 85
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,H0,high.eq,high.w2,A,C,W,m]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,F,E,D,V,ie,high.eq,A,R,y,B,C,W,x,m]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,F,high.w2,C,W,l]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,C,W,f]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,C,W,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 A with B|⟨B,S,U⟩|B
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,I,F,E,o,D,n,N,s,av,high.eq,A,R,y,B]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[I,F,E,o,D,n,N,la,high.eq,high.w2,A,R,y,B,S,U]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,I,F,E,D,n,N,s,high.w2,high.w5,A,R,y,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,J,I,F,E,o,D,n,N,s,la,high.eq,high.w2,A,R,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsScoreGRange70
