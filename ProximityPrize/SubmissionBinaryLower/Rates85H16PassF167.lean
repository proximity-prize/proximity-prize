import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsH16PassP267
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChc:Rules53 .p 16 ⟨576214657,288103274,-272386279,100000200,123622022,-223621622,-65989593,3424552,6050555,50,0,100000000,-58930621,20,5977962,3025253,4323844⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,D,j,E,l,m,n,o,s,K,t,g,x,rb⟩,F,P,N,I,O,J,Q,W,R,_,_,_,_,_,d,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,S⟩|⟨A,B,C,S,f⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩;linarith only[F,J,O,I,Q,P,D,E,K,ezr,erz,A,B,C,S];linarith only[F,J,O,I,Q,D,E,K,ezr,erz,A,B,C,S,f];linarith only[F,N,R,J,O,d,I,P,V,D,E,K,erz,A,B];linarith only[F,N,R,J,O,d,I,V,D,E,K,erz,A,B,C];linarith only[F,N,R,J,O,d,I,P,V,D,E,K,erz,A,B];obtain U|U:=h.byR74 1;linarith only[O,ez,kwz,A,U];linarith only[F,N,W,J,I,Q,P,D,E,g,ez,az,A,B,C,U];linarith only[F,N,R,W,J,I,Q,D,E,K,ez,kwz,A,B,C];linarith only[F,N,R,W,J,I,Q,P,D,E,K,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,D,g,E,U,j,l,m,n,F,o,s,I,t⟩,_,J,R,K,V,N,S,O,P,_,_,_,_,_,_,_,W,_,_,d⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,A⟩|⟨C,A,Q⟩|⟨C,A,Q⟩|⟨C,A⟩;rcases hf with B|B;linarith only[R,P,O,N,d,K,S,J,D,E,U,F,I,hg,A,B];linarith only[R,P,O,N,V,W,K,S,J,D,E,F,I,hg,C,A,B];rcases hf with B|B;linarith only[R,P,O,N,K,S,J,D,E,U,F,I,hg,A,Q,B];linarith only[R,P,O,N,V,W,K,S,J,D,E,F,I,hg,A,Q,B];linarith only[P,O,N,K,S,J,D,E,U,F,I,gr,her,C,A,Q];linarith only[R,P,O,N,K,J,D,E,U,F,I,gr,her,hw,C,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,O,um,P,o,av,uk,ur,ue,C,ya,ay,cm,rb⟩,R,F,_,J,f,K,N,I,_,_,_,n,_,_,B0,_,l,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain S|S:=h.step hg
  ·specialize eqn S
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,E⟩|⟨D,E,Q,U⟩|⟨D,E,Q,U⟩|⟨D,E,Q⟩
   ·rcases nu with A|A;linarith only[R,I,K,f,l,J,N,F,O,P,C,hg,hk,hL,hX,D,E,A];linarith only[R,I,K,J,N,F,O,P,o,C,hg,hk,hL,hX,D,E,A]
   ·rcases nu with A|A;linarith only[R,I,K,f,l,J,N,F,O,P,C,hg,hk,D,E,Q,U,A];linarith only[R,I,K,J,N,F,O,P,o,C,hg,hk,D,E,Q,U,A]
   ·rcases h.vCases with A|⟨A,m,s,t,x,d⟩
    ·rcases nu with B|B;linarith only[R,I,K,f,l,J,N,F,O,P,C,hg,hk,D,E,Q,U,B];linarith only[R,I,K,J,N,F,O,P,C,hg,hk,D,E,Q,U,A,B]
    ·have vr:=hv A
     rcases nu with B|B;linarith only[R,I,K,J,N,F,n,C,hg,hk,D,E,Q,U,A,m,d,B];linarith only[R,I,K,J,N,F,n,C,hg,hk,D,E,Q,U,A,d,B]
   ·rcases h.vCases with A|⟨A,m,s,t,x,d⟩
    ·obtain B|B:=step53 w 0;linarith only[R,K,B0,J,F,W,O,P,C,hk,S,D,E,Q,A,B];obtain g|g:=step53 k 0;obtain j|j:=step53 b 0;linarith only[R,I,f,N,F,O,P,C,hs,S,D,E,Q,B,g,j];linarith only[R,I,J,N,F,W,O,P,C,hk,S,D,E,Q,A,j];linarith only[R,I,K,J,F,O,P,C,hk,S,D,E,Q,A,B,g]
    ·have vr:=hv A
     obtain B|B:=h.byR74 0;linarith only[I,vr,B];linarith only[R,I,K,J,N,F,n,C,hk,S,D,E,Q,A,d,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[I,K,f,l,J,N,F,O,P,C,cm,hk,hX,lmu,xmu,S,y,A];rcases h.bucket hg with B|⟨B,V⟩|⟨B,V⟩|⟨B,V⟩;clear * - S B;omega;linarith only[I,K,J,N,F,W,O,P,C,hk,rv,lmu,xmu,S,y,A,V];linarith only[I,K,J,N,F,W,O,P,C,hk,rv,lmu,xmu,y,A,B,V];linarith only[I,K,J,N,F,W,O,P,C,hk,rv,lmu,xmu,y,A,B,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,U,um,Q,uv,av,uk,ur,ue,N,ya,s,cm,rb⟩,W,E,P,F,j,K,d,D,O,_,t,g,H0,_,_,_,o,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,S⟩|⟨A,S⟩|⟨A,S⟩
  ·specialize one A
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,J,f,A0⟩|⟨I,J,f⟩|⟨I,J,f⟩|⟨I,J⟩|⟨I,J,f,A0⟩|⟨I,J,f⟩|⟨I,J,f,_⟩|⟨I,J⟩
   ·linarith only[j,t,o,H0,d,hg,hw,high.eq,I]
   ·linarith only[j,t,o,H0,d,hg,hw,high.eq,I]
   ·linarith only[W,O,D,j,t,d,E,U,Q,N,hg,la,hw,high.eq,I,J,f]
   ·linarith only[W,P,O,D,K,j,F,d,E,U,Q,N,hg,la,high.eq,I,J]
   ·obtain C|C:=step53 r 13;linarith only[W,D,K,j,F,E,U,Q,N,hg,la,high.eq,I,J,f,A0,C];linarith only[W,D,K,F,d,E,U,Q,N,hg,la,high.eq,I,J,f,A0,C]
   ·obtain C|C:=h.byR74 5;linarith only[W,P,D,j,o,F,E,U,Q,N,hg,la,high.eq,I,J,f,C];rcases h.vCases with B|⟨B,R,l,x,C0,G0⟩;linarith only[W,P,D,K,F,d,E,U,Q,s,high.eq,A,I,J,f,C,B];linarith only[W,P,K,F,E,g,N,ie,high.eq,A,I,J,f,C,B,R,G0]
   ·linarith only[W,O,D,K,F,E,U,Q,s,lm,high.eq,high.w2,high.w5,A,I,J,f]
   ·rcases se A I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with C|⟨C,m,D0,E0,F0,n⟩;rcases h.ubv high with ⟨B,R⟩|⟨B,R,l,x⟩|⟨B,R,l,x⟩|⟨B,R,l,x,C0⟩|⟨B,R,l,x,C0⟩;linarith only[W,P,O,D,K,o,F,E,av,N,lm,high.eq,A,I,J,C,B];obtain V|V:=step53 k 17;linarith only[W,P,O,o,F,E,g,Q,N,lm,high.eq,A,I,J,C,l,V];linarith only[W,P,O,D,K,o,F,E,g,Q,N,high.eq,A,J,eq7,C,V];obtain V|V:=step53 k 17;linarith only[D,lm,high.eq,A,I,C,R,V];linarith only[W,P,O,D,K,o,F,E,g,Q,N,high.eq,A,J,eq7,C,V];linarith only[W,P,O,D,t,F,E,g,Q,s,lm,high.eq,A,I,J,C,R];linarith only[W,P,O,D,t,F,E,g,Q,s,lm,high.eq,A,I,J,C,R];linarith only[W,P,O,D,K,F,E,g,N,high.eq,high.w2,A,I,J,C,m,n]
    ·linarith only[W,P,O,D,K,F,E,U,Q,s,lm,high.eq,high.w2,high.w5,A,J,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with C|⟨C,m,D0,E0,F0,n⟩;rcases hb2 A with B|⟨B,R⟩|B;linarith only[P,O,D,K,j,F,d,E,U,Q,N,la,high.eq,A,S,y,B];linarith only[O,D,K,j,F,d,E,U,Q,N,la,high.eq,A,S,y,B,R];obtain V|V:=step53 r 21;linarith only[P,O,D,j,o,F,E,U,Q,N,lm,high.w2,A,S,y,B,V];obtain B0|B0:=h.byR74 10;linarith only[D,V,B0];linarith only[P,O,D,K,F,E,U,Q,s,high.eq,high.w5,A,S,y,C,B,B0];rcases hb2 A with B|⟨B,R⟩|B;linarith only[P,O,D,K,F,d,E,g,N,high.eq,A,S,y,C,m,n,B];linarith only[O,D,K,F,d,E,g,N,high.eq,A,S,y,C,m,n,B,R];linarith only[P,O,D,K,F,E,g,N,high.eq,high.w2,A,S,y,C,m,n,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with C|⟨C,m,D0,E0,F0,n⟩;rcases hb3 A with B|⟨B,R,l⟩|B;linarith only[P,O,D,K,j,F,d,E,U,Q,N,la,high.eq,A,S,y,B];obtain V|V:=h.byR74 15;linarith only[D,j,t,o,lm,A,V];linarith only[D,K,F,d,E,U,Q,s,high.eq,A,S,y,C,B,R,l,V];linarith only[P,O,D,K,o,F,E,U,Q,N,lm,high.eq,A,S,y,C,B];rcases hb3 A with B|⟨B,R,l⟩|B;linarith only[P,O,D,K,F,d,E,g,N,high.eq,A,S,y,C,m,n,B];linarith only[D,K,F,E,g,N,high.eq,high.w2,A,S,y,C,m,n,B,R,l];linarith only[P,O,D,K,F,E,g,N,high.eq,high.w2,A,S,y,C,m,n,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,O,D,K,F,d,E,U,Q,N,lm,la,high.eq,high.w2,A,S,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end EarlierProof

end ProofsH16PassP267


section ProofsH16PassF167
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChW:Rules53 .f 16 ⟨446484530,163111762,-409856911,100000200,119849754,-182572903,-45846919,0,39805591,239311066,0,100000000,-86731436,20,5097229,0,2211419⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,W,um,J,n,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,B,C,D,E,j,I,R,S,_,l,K0,O,_,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[B,I,j,E,C,W,J,ezr,erz,kz,t0,l0,y0]
  ·linarith only[B,D,l,I,j,E,C,W,J,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   obtain d|d:=h.byR74 1
   ·linarith only[j,ez,kwz,tf,d]
   ·obtain P|P:=ubV hb0 (by decide) (-2)
    ·obtain Q|Q:=h.byR74 3
     ·linarith only[j,ez,kwz,P,Q]
     ·obtain A|A:=ubV hb0 (by decide) (-3)
      ·linarith only[B,D,S,I,E,C,W,J,ez,kz,kwz,y0,A]
      ·rcases h.neg hz with F|⟨F,K⟩
       ·rcases h.vCases with U|⟨U,C0,D0,o,E0,s⟩
        ·linarith only[B,D,S,I,E,R,C,W,J,y0,Q,A,U]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
         linarith only[B,D,I,E,C,O,y0,P,F,U,o,s,ve]
       ·linarith only[B,D,I,E,C,W,J,n,ez,y0,P,F,K]
    ·rcases h.neg hz with Q|⟨Q,m⟩
     ·rcases h.vCases with A|⟨A,F0,G0,t,H0,x⟩
      ·rcases h.ucJ with ⟨F,K⟩|⟨F,K⟩|⟨F,K,N,g⟩|⟨F,K,N,g⟩|⟨F,K,N,g⟩|⟨F,K,N,g⟩|⟨F,K,N,g⟩;linarith only[B,D,S,I,E,R,C,uk,y0,d,P,A,F];obtain U|U:=ubS (ubj a) (by decide) 0;obtain V|V:=step53 w 0;linarith only[B,D,l,I,E,C,O,J,y0,d,P,A,V];linarith only[B,D,j,K0,R,C,O,J,ay,ez,tf,y0,K,U,V];obtain V|V:=step53 w 0;linarith only[B,D,l,I,E,C,O,J,y0,d,P,A,V];linarith only[B,D,S,j,E,R,C,O,J,ez,tf,y0,V];linarith only[B,D,S,I,E,R,C,O,J,tf,y0,A,K,N];linarith only[B,D,S,I,E,R,C,O,J,tf,y0,A,K,N];linarith only[B,D,S,I,E,R,C,O,J,tf,y0,A,K,N];linarith only[B,D,S,I,E,R,C,O,J,tf,y0,A,K,N];linarith only[B,D,S,I,E,R,C,O,J,tf,y0,A,K,N]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv A
       linarith only[B,D,I,E,C,O,tf,y0,Q,A,t,x,ve]
     ·obtain A|A:=h.byR74 2
      ·rcases h.vCases with F|⟨F,K,N,g,I0,J0⟩
       ·linarith only[B,D,I,E,C,W,J,y0,d,P,Q,m,F]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
        linarith only[tf,m,A,F,ve]
      ·linarith only[B,D,l,I,E,C,W,J,n,y0,P,Q,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨g,C,j,D,R,P,l,m,n,V,W,o,E,s⟩,_,I,N,J,_,Q,O,_,_,d,U,_,_,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨K,B⟩|⟨K,B⟩;rcases more (by omega) with A|A;linarith only[N,Q,J,O,I,C,D,P,V,W,E,hg,ie,K,B,A];linarith only[N,U,J,O,I,C,D,R,E,hg,ie,K,B,A];rcases hf with A|A;linarith only[N,U,J,O,I,C,D,R,E,hg,ie,K,B,A];rcases hp with F|⟨F,S⟩|F;linarith only[N,d,Q,J,O,I,C,D,P,E,hg,ie,B,A,F];linarith only[Q,J,O,I,C,D,P,E,hg,ie,ef,B,A,F,S];linarith only[N,Q,J,I,C,D,R,P,E,ie,her,hw,B,A,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,C,um,D,g,j,uk,ur,ue,yn,ya,ay,o,rb⟩,P,B,_,E,A0,d,K,m,_,U,n,F0,V,_,_,_,G0,_,B0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,F⟩|⟨O,F,l,Q⟩|⟨O,F,l,Q⟩|⟨O,F,l⟩
   ·rcases nu with A|A;linarith only[P,U,V,E,K,B,C,D,j,hg,ie,hk,hL,O,F,A];linarith only[P,n,E,K,B,C,D,g,hg,ie,hk,hL,O,F,A]
   ·rcases nu with A|A;linarith only[P,U,V,E,K,B,C,D,j,hg,ie,hk,O,F,Q,A];linarith only[P,n,E,K,B,C,D,g,hg,ie,hk,O,F,Q,A]
   ·rcases nu with A|A
    ·linarith only[P,U,V,E,K,B,C,D,j,hg,ie,hk,O,F,Q,A]
    ·obtain I|I:=h.byR74 3
     ·obtain J|J:=step53 w 5;linarith only[P,m,E,B,C,D,hg,ie,hk,O,F,Q,A,I,J];linarith only[m,A0,n,hs,I,J]
     ·obtain J|J:=step53 w 4
      ·linarith only[P,d,E,B,C,D,g,ie,hk,N,F,Q,I,J]
      ·rcases h.vCases with W|⟨W,C0,D0,s,E0,t⟩
       ·obtain R|R:=step53 k 2;linarith only[P,A0,K,B,C,D,ie,hk,hs,N,F,Q,I,R];linarith only[P,U,d,E,B,C,D,hk,N,F,Q,I,W,R]
       ·have vr:=hv W
        obtain R|R:=step53 k 4;linarith only[J,s,R];linarith only[P,d,E,B,F0,ie,hk,N,F,Q,J,W,t,R]
   ·linarith only[P,d,B0,E,K,B,C,D,ie,hk,rv,N,O,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[G0,V,E,K,B,C,D,j,o,ie,hs,rv,lmu,N,y,A];rcases h.bucket hg with I|⟨I,S⟩|⟨I,S⟩|⟨I,S⟩;clear * - N I;omega;linarith only[U,V,E,K,B,C,D,ie,hk,rv,lmu,N,y,A,S];rcases uca nuq with J|⟨J,x⟩;linarith only[m,E,K,B,C,D,g,ie,hk,lmu,y,A,I,S,J];linarith only[d,B0,E,K,B,C,D,ie,hk,rv,y,I,S,J,x];linarith only[U,V,E,K,B,C,D,o,ie,hk,rv,lmu,y,A,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,d,um,I,uv,t,uk,ur,ue,yn,ya,ay,cm,rb⟩,N,F,m,O,W,U,o,F0,_,j,s,l,C0,_,_,_,D0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,x⟩|⟨C,x⟩|⟨C,x⟩
  ·specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,E,J,G0⟩|⟨A,E,J⟩|⟨A,E,J⟩|⟨A,E⟩|⟨A,E,J,G0⟩|⟨A,E,J⟩|⟨A,E,J,_⟩|⟨A,E⟩
   ·linarith only[W,s,D0,C0,o,hg,hw,high.eq,A]
   ·linarith only[W,s,D0,C0,o,hg,hw,high.eq,A]
   ·linarith only[N,W,D0,o,F,d,I,hg,ie,la,hw,high.eq,A,E,J]
   ·obtain D|D:=step53 r 14;linarith only[N,m,W,o,F,d,I,t,hg,ie,la,high.eq,A,E,D];rcases h.vCases with P|⟨P,K,V,g,A0,H0⟩;obtain B|B:=h.byR74 7;linarith only[N,m,U,O,F,d,I,hg,la,high.eq,A,E,D,P,B];linarith only[N,m,j,U,O,o,F,d,I,C,A,E,P,B];obtain B|B:=h.byR74 7;linarith only[F0,hg,high.eq,A,K,g,B];linarith only[U,ie,hw,high.eq,C,P,K,B]
   ·linarith only[N,j,C0,O,o,F,d,I,t,hg,ie,high.eq,A,E,G0]
   ·obtain D|D:=h.byR74 5;linarith only[N,m,W,O,F,d,I,t,hg,ie,la,high.eq,A,J,D];rcases h.vCases with P|⟨P,K,V,g,A0,H0⟩;obtain B|B:=step53 k 10;linarith only[N,m,W,C0,o,F,d,I,ie,C,A,J,D,B];linarith only[N,m,j,U,O,F,d,I,C,A,J,D,P,B];linarith only[N,m,U,O,F,l,ie,high.eq,C,A,J,D,P,K,H0]
   ·rcases h.vCases with D|⟨D,B0,M0,N0,J0,K0⟩;rcases h.ubv high with ⟨P,K⟩|⟨P,K,V,g⟩|⟨P,K,V,g⟩|⟨P,K,V,g,A0⟩|⟨P,K,V,g,A0⟩;linarith only[N,j,O,F,t,ie,lm,high.eq,high.w2,C,A,E,J,D,P];obtain B|B:=h.byR74 5;obtain n|n:=step53 r 10;linarith only[W,s,D0,hg,lm,high.eq,K,n];linarith only[N,D0,O,F,l,I,high.eq,C,A,E,J,D,V,B,n];linarith only[N,j,U,O,F,l,I,high.eq,C,A,E,J,D,K,B];obtain B|B:=step53 k 13;linarith only[F0,lm,high.eq,C,A,D,K,B];linarith only[N,U,D0,O,F,l,I,hg,high.eq,A,E,J,D,V,B];obtain B|B:=ubS (ubj a) (by decide) 0;linarith only[W,ay,ie,lm,high.eq,K,B];obtain n|n:=step53 p 71;obtain Q|Q:=step53 r 11;linarith only[W,s,ya,hg,ie,lm,B,Q];obtain R|R:=step53 k 13;obtain S|S:=step53 e 0;linarith only[W,ie,lm,high.eq,C,A,R,S];linarith only[N,O,F,l,I,lm,high.eq,C,A,E,J,D,V,Q,S];linarith only[N,j,U,O,F,l,I,high.eq,C,A,E,J,D,g,n,R];obtain Q|Q:=step53 w 22;linarith only[j,ya,hg,high.eq,K,B,Q];obtain R|R:=step53 r 12;obtain S|S:=step53 e 0;linarith only[W,ie,lm,high.eq,C,Q,R,S];linarith only[N,s,O,F,l,I,lm,high.eq,C,A,E,J,D,Q,S];linarith only[N,j,U,O,F,l,I,high.w5,C,A,E,J,D,R];obtain B|B:=ubS (ubj a) (by decide) 0;linarith only[W,ay,ie,lm,high.eq,K,B];obtain n|n:=step53 p 71;obtain Q|Q:=step53 r 11;linarith only[W,s,ya,hg,ie,lm,B,Q];obtain R|R:=step53 k 13;obtain S|S:=step53 e 0;linarith only[W,ie,lm,high.eq,C,A,R,S];linarith only[N,O,F,l,I,lm,high.eq,C,A,E,J,D,V,Q,S];linarith only[N,j,U,O,F,l,I,high.eq,C,A,E,J,D,g,n,R];obtain Q|Q:=step53 w 22;linarith only[j,ya,hg,high.eq,K,B,Q];obtain R|R:=step53 r 12;obtain S|S:=step53 e 0;linarith only[W,ie,lm,high.eq,C,Q,R,S];linarith only[N,s,O,F,l,I,lm,high.eq,C,A,E,J,D,Q,S];linarith only[N,j,U,O,F,l,I,high.w5,C,A,E,J,D,R];rcases h.ubv high with ⟨P,K⟩|⟨P,K,V,g⟩|⟨P,K,V,g⟩|⟨P,K,V,g,A0⟩|⟨P,K,V,g,A0⟩;clear * - J0 P;omega;obtain B|B:=h.byR74 5;linarith only[F0,s,hg,high.eq,high.w2,D,B0,B];linarith only[N,U,O,F,l,ie,high.eq,C,A,E,J,D,B0,K0,B];linarith only[F0,U,high.w2,D,B0,V];linarith only[ie,high.w2,D,B0,K];linarith only[ie,high.w2,D,B0,K]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[N,m,U,O,F,d,I,ie,lm,high.eq,high.w2,high.w5,C,A,y7]
    ·linarith only[N,m,U,O,F,d,I,ie,lm,high.eq,high.w2,high.w5,C,E,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[m,j,C0,O,o,F,d,I,t,ie,high.eq,high.w2,C,x,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[m,j,C0,O,o,F,d,I,t,ie,high.eq,high.w2,C,x,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[m,U,O,F,d,I,t,cm,ie,lm,la,high.eq,high.w2,x,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end EarlierProof

end ProofsH16PassF167
