import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.LiftJetPrice73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500
theorem uDbN:SoloRules70 16 ⟨7115904,3557952,-3368640,1495120,1288880,-2784000,-463920,0,145859,0,0,412480,-1092444,571187,111186,103096,28201⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨U,un,l,Q,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,I,F,E,d,O,f,P,g,_,S,j,_,_,_,_,_,_,_,x⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,m⟩|⟨A,B,C,m,o⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·clear*-D O d E I U Q erz A B C m;lia
  ·clear*-D P O S x E f j U l B C m o;lia
  ·clear*-D F g O d E I U Q erz A B;lia
  ·clear*-D F g P O S E f j U l A B C;lia
  ·clear*-D F g O d E I j U l erz A B;lia
  ·obtain K|K:=h.byR74 1
   ·clear*-d ez kwz A K;lia
   ·rcases h.vCases with N|⟨N,B0,C0,D0,E0,s⟩
    ·rcases h.ucJ with ⟨R,J⟩|⟨R,J⟩|⟨R,J,V,W⟩|⟨R,J,V,W⟩|⟨R,J,V,W⟩|⟨R,J,V,W⟩|⟨R,J,V,W⟩
     ·clear*-D F P O E f I uk A B C K N R;lia
     ·obtain n|n:=step53 w 0
      ·clear*-D F O E I Q A B C K N n;lia
      ·clear*-D F P O d E f I Q A B C n;lia
     ·clear*-D F P S E I Q az A B C K N J;lia
     ·clear*-D F P S E I Q az A B C K N J;lia
     ·clear*-D F P S E I Q az A B C K N J;lia
     ·clear*-D F P S E I Q az A B C K N J;lia
     ·clear*-D F P S E I Q az A B C K N J;lia
    ·obtain⟨ve,vr,vw,_⟩:=hz.hv N
     clear*-D F O E I j kz A B C K N s ve;lia
  ·clear*-D F g P O S x E j l kwz A B C;lia
  ·clear*-D F g P O E f I Q ez kwz A B;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨re,o,U,V,uv,s,uk,ur,ue,yn,ya,ay,j,rb⟩,R,C,O,K,n,N,D,E,F,_,P,S,_,_,_,_,g,_,_,C0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,I⟩|⟨B,I,J⟩|⟨B,I,J⟩|⟨B,I⟩
  ·rcases hf with A|A
   ·clear*-R O F E N P C0 K D C S U hg I A;lia
   ·clear*-R O F E N n K D C S o s hg B I A;lia
  ·rcases hf with A|A
   ·clear*-R O F E N P K D C S U hg B J A;lia
   ·obtain d|d:=step53 r 17
    ·clear*-R O F E n P g D C V hg I J A d;lia
    ·rcases h.bucket hg with Q|⟨Q,W⟩|⟨Q,W⟩|⟨Q,W⟩
     ·rcases h.vCases with f|⟨f,l,x,A0,B0,m⟩
      ·clear*-R O F E N g K D C V J A d Q f;lia
      ·clear*-R O F E N K D C S hg I J A f l m;lia
     ·clear*-O F E N P K D C S U gr B J Q W;lia
     ·clear*-O F E N P K D C S U j gr B J Q;lia
     ·clear*-O F E N P K D C S U gr B J Q W;lia
  ·rcases hf with A|A
   ·clear*-R F E N P K D C V her B I J A;lia
   ·clear*-R F E N P g K D C V her B I J A;lia
  ·clear*-O F E N P K D C V j gr hw B I;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨s,un,n,S,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,W,B,_,C,A0,F,E,I,_,_,d,f,L0,_,V0,W0,D0,_,E0,o⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=V0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨Q,P⟩|⟨Q,P,U,j⟩|⟨Q,P,U,j⟩|⟨Q,P,U⟩
   ·rcases nu with A|A
    ·clear*-W I F A0 D0 C E B f n hg hk hL hX Q P A;lia
    ·clear*-W I F d o C E B f n hg hL hX Q P A;lia
   ·rcases nu with A|A
    ·clear*-W I F A0 D0 C E B f n hg hk Q P U j A;lia
    ·clear*-W I F d o C E B f n hg Q P U j A;lia
   ·rcases nu with A|A
    ·clear*-W I F A0 D0 C E B f n hg hk Q P U j A;lia
    ·obtain R|R:=step53 e 0
     ·clear*-W F d C E B S hg hk Q P U j A R;lia
     ·obtain D|D:=step53 k 1
      ·clear*-A0 d L0 E hg hk Q A D;lia
      ·obtain J|J:=h.byR74 3
       ·clear*-W I d C B S hg hk Q P U j A D J;lia
       ·rcases h.vCases with V|⟨V,N0,O0,P0,Q0,F0⟩
        ·clear*-W I F C E B S hk O P U j J V;lia
        ·have vr:=hv V
         obtain N|N:=step53 k 4
         ·clear*-d L0 E hk R J V N;lia
         ·clear*-W I F C B f hk O P U j J V F0 N;lia
   ·rcases nu with A|A
    ·clear*-W I F d C E B f s av hk xmu O Q P U A;lia
    ·rcases uca nuq with R|⟨R,g⟩
     ·clear*-W I F d C E B W0 f av hk O Q P U A R;lia
     ·obtain D|D:=step53 r 0
      ·clear*-W F o C E B s S ie O Q P U D;lia
      ·obtain J|J:=step53 e 0
       ·clear*-W F d C E B S hk O Q P U D J;lia
       ·obtain V|V:=step53 k 0
        ·obtain N|N:=step53 i 0
         ·clear*-E0 hk D V N;lia
         ·clear*-W I d C E B f n hk O Q P U D N;lia
        ·rcases h.vCases with N|⟨N,R0,S0,T0,U0,G0⟩
         ·clear*-W I F C B S hk O Q P U D V N;lia
         ·have vr:=hv N
          obtain K|K:=h.byR74 0
          ·clear*-I vr K;lia
          ·clear*-W I F C E B f hk O Q P U N G0 K;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·clear*-I F A0 C E B f un av l hk hL lmu xmu O y A;lia
   ·rcases h.bucket hg with R|⟨R,g⟩|⟨R,g⟩|⟨R,g⟩
    ·clear*-O R;omega
    ·rcases uca nuq with D|⟨D,x⟩
     ·clear*-I F d o C E B S lmu xmu O y A g D;lia
     ·obtain J|J:=step53 r 0
      ·clear*-F o C E B s S ie xmu O y A g D J;lia
      ·obtain V|V:=step53 e 0
       ·clear*-F d C E B S hk xmu O y A g D J V;lia
       ·obtain N|N:=step53 k 0
        ·obtain K|K:=step53 i 0
         ·clear*-E0 hk J N K;lia
         ·clear*-I d C E B S hk xmu O y A g D J K;lia
        ·rcases h.vCases with K|⟨K,H0,I0,J0,K0,B0⟩
         ·clear*-I F C B S hk xmu O y g D x J N K;lia
         ·have vr:=hv K
          obtain m|m:=h.byR74 0
          ·clear*-I vr m;lia
          ·clear*-I F C E B f hk xmu O y A g D K B0 m;lia
    ·rcases uca nuq with D|⟨D,x⟩
     ·clear*-I F d C E B S l hk lmu xmu y A R D;lia
     ·obtain J|J:=step53 r 0
      ·clear*-F o C E B s S l ie xmu y A R D J;lia
      ·obtain V|V:=step53 e 0
       ·clear*-F d C E B S l hk xmu y A R D J V;lia
       ·obtain N|N:=step53 k 0
        ·obtain K|K:=step53 i 0
         ·clear*-E0 hk J N K;lia
         ·clear*-I d C E B S l hk xmu y A R D J K;lia
        ·rcases h.vCases with K|⟨K,H0,I0,J0,K0,B0⟩
         ·clear*-I F C B S l hk xmu y R D x J N K;lia
         ·have vr:=hv K
          obtain m|m:=h.byR74 0
          ·clear*-I vr m;lia
          ·clear*-I F C E B f l hk xmu y R D x K B0 m;lia
    ·clear*-I F C E B s S l hk rv lmu xmu y A g;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have Aa:=high.eq
  have Ab:=high.w2
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨re,un,j,Q,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,J,E,V,I,g,P,W,F,N,_,S,f,C0,_,_,_,O,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain⟨lm,la,lb⟩:=h.peak high
  obtain⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,l⟩|⟨C,l⟩|⟨C,l⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,o⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,o⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·clear*-g S O C0 W hg hw Aa A;lia
   ·clear*-g S O C0 W hg hw Aa A;lia
   ·clear*-J N F g S O W E f j hg hw Aa A B D;lia
   ·clear*-J V N F P g I W E Q hg la Aa A B;lia
   ·clear*-J F P g O I W E f j hg Aa A B D o;lia
   ·obtain K|K:=h.byR74 5
    ·clear*-J V F g O E Q hg la Aa A B D K;lia
    ·rcases h.vCases with R|⟨R,U,m,n,s,x⟩
     ·clear*-J V F P I W E Q C A B D K R;lia
     ·clear*-J V P I E f ie Aa C A B D K R U x;lia
   ·rcases h.vCases with K|⟨K,A0,F0,G0,H0,B0⟩
    ·rcases h.ubv high with ⟨R,U⟩|⟨R,U,m,n⟩|⟨R,U,m,n⟩|⟨R,U,m,n,s⟩|⟨R,U,m,n,s⟩
     ·clear*-J N F P O I E av lm Aa C A B D K R;lia
     ·obtain d|d:=step53 k 13
      ·clear*-J N F O I E Q lm Aa C A B D K d;lia
      ·clear*-J N F P O I E Q Aa C A B D K d;lia
     ·obtain d|d:=step53 k 13
      ·clear*-J N F O I E Q lm Aa C A B D K d;lia
      ·clear*-J N F P O I E Q Aa C A B D K d;lia
     ·clear*-J N F S I E Q lm Aa C A B D K U;lia
     ·clear*-J N F S I E Q lm Aa C A B D K U;lia
    ·clear*-J N F P I E f Aa Ab C A B D K A0 B0;lia
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     clear*-J V N F P S O I E Q lm Aa C A B;lia
    ·clear*-J V N F P S O I E f j lm Aa C B ge8;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-V N F P S O I W E Q lm Aa C l y;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-V N F P S O I W E f j cm lm Aa C y;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-V N F P S O I W E f j lm Aa C l y;lia
theorem uDbO:SoloRules70 16 ⟨1484949120,774731456,-733509312,261316896,344888736,-606205632,-20892960,0,147444129,469936704,0,161997888,-345570684,84253788,23202330,0,21063447⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·clear*-J s D N E F P ezr erz A B Q;lia
  ·clear*-J s D E F P ezr erz A B Q V;lia
  ·clear*-g s D N I E F P ezr erz A B;lia
  ·clear*-l s x ya D I E F U P ez erz ar A B C;lia
  ·clear*-m s x ya D N I E F W P ezr erz ar A B;lia
  ·obtain R|R:=h.byR74 1
   ·clear*-K l D N I E U W P ez kwz A C R;lia
   ·clear*-K D N I E F W ez kz kwz A C R;lia
  ·clear*-l m D I E F U W P ez kwz ar A B C;lia
  ·clear*-l D N I E F U W P ez erz kwz A B;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·clear*-ie hg U V D K E F N P l her A C;lia
   ·clear*-ie hg W d V D K E F N P R l her A C;lia
  ·rcases hf with C|C
   ·clear*-ie n V D K E F N P R l her B J C;lia
   ·clear*-ie U n d V Q D K E F N R her B J C;lia
  ·clear*-ie n s V D E F N g R gr her B A J;lia
  ·clear*-ie U n V D K E F N g R gr her B A;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=A0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·clear*-hk hg av ue N C D J E U V B0 rv lmu K B A;lia
    ·clear*-hk hg uv ue N C D J E U V rv lmu K B A;lia
   ·rcases nu with A|A
    ·clear*-hk hg av ue N C D J E U V B0 lmu K B O A;lia
    ·clear*-hk hg uv ue l C D J E U V rv lmu K O A;lia
   ·rcases nu with A|A
    ·clear*-hk hg av ue l C D J E U V B0 rv lmu K O A;lia
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·clear*-hk hg W d N C D E U Q V lmu K O A S;lia
       ·clear*-hk hg d l C D E U Q lmu K O A I S;lia
      ·clear*-hk hg d l C D x E U lmu K O A P I;lia
     ·obtain I|I:=step53 e 0
      ·clear*-ie hk hg d N C D J lmu K O A P I;lia
      ·obtain S|S:=h.byR74 3
       ·clear*-hk hg d N C D E U Q lmu K O A P S;lia
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·clear*-hk d ue l C D J E V lmu R O A I S f;lia
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·clear*-hk N C D J E V R B O I S f o m;lia
          ·clear*-hk l C D J V lmu R B O A I S f o m;lia
         ·clear*-hk ue N D J E V lmu R O A I S f o s;lia
   ·clear*-hk ur ue N C D J E V A0 rv R K F;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·clear*-hk hL av ue N C D J E U V B0 rv lmu R y A;lia
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear*-R P;omega
    ·clear*-hk hL uv ur ue C D J E V rv lmu R y A g;lia
    ·rcases uca nuq with I|⟨I,C0⟩
     ·clear*-hk uv ue C D J E U V rv lmu y A P g I;lia
     ·clear*-hk ur ue C D J E V rv y A P g I C0;lia
    ·clear*-hk uv ur ue l N C D J E V rv lmu y A g;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have Aa:=high.eq
  have Ab:=high.w2
  have Ac:=high.w5
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain⟨lm,la,lb⟩:=h.peak high
  obtain⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·clear*-d n ur cm E K N P0 P hg hw la A B x Aa;lia
   ·clear*-d n ur cm E V K N P0 P Q hg la A D Aa;lia
   ·clear*-d uv ur F E K N g P Q hg la A B D Aa;lia
   ·clear*-W n ur cm E V K N P0 P hg hw la A B Aa;lia
   ·clear*-uv ur F E K N g P hw la C A B x Aa Ab;lia
   ·obtain R|R:=h.byR74 5
    ·clear*-d cm E V l I A0 Q hg la A D R Aa;lia
    ·obtain O|O:=step53 k 10
     ·clear*-d cm E V K N g P0 la C A D R O Aa;lia
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·clear*-d cm E V K N P0 C A D R O f;lia
      ·clear*-cm E V K N g P ie C A D R f C0 D0 Aa;lia
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·clear*-uv n ue F E K N I C A B D R Aa Ab Ac;lia
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·clear*-un n F E K N P lm C A B D O S Aa Ab;lia
       ·clear*-un n F E K N P hg A B D o O S Aa;lia
      ·obtain S|S:=step53 k 13
       ·clear*-un n F E K N P lm C A B D O S Aa Ab;lia
       ·clear*-un n F E K N P hg A B D o O S Aa;lia
     ·clear*-d n F E K N P C A B D j O Aa Ab Ac;lia
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·clear*-d n F E N P lm C A B D j O f Aa Ab;lia
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·clear*-d F E N I Q C A B D O f S Aa;lia
       ·clear*-F E N I P C A B D O S F0 G0 Aa Ab Ac;lia
     ·clear*-d n F E K N I P C A B D O Aa Ab Ac;lia
    ·clear*-d F E K N P0 ie lm C A B D j Aa Ab;lia
    ·clear*-d F E K N P0 ie lm C A B D j Aa Ab;lia
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     clear*-d cm E V K N I Q la C A B Aa Ab Ac;lia
    ·clear*-uv n cm E V K N I P hg la B ge8 Aa Ab Ac;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-d ur E V K N P0 P hw la C m y Aa Ab Ac;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-uv ur cm E V K N I P Q hw la C y Aa Ab;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-d ur cm E V K N g P hw la m y Aa Ab Ac;lia
theorem uTiny76:SoloRules70 16 ⟨11042778240,9240748160,-8749038912,3007137696,4223508000,-4374519456,-304092576,0,1884740445,6486560800,0,1959707712,-4084132236,1076994540,213287154,0,269248635⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·clear*-K D N E F P ezr erz kwz A B Q;lia
  ·clear*-s D E F U P ezr erz kwz A B Q V;lia
  ·clear*-g o D N I E F P ezr erz A B;lia
  ·clear*-m s x ya D I E F U P ez erz ar A B C;lia
  ·clear*-l m x ya D N I E F W P ezr erz ar A B;lia
  ·obtain R|R:=h.byR74 1
   ·clear*-K l D N I E U W P ez kwz A C R;lia
   ·clear*-K l x ya D N I E F W P kz ar A C R;lia
  ·clear*-l s x ya D I E F W P kz kwz ar A B C;lia
  ·clear*-l x ya D N I E F U W P ez kwz ar A B;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·clear*-ie hg n o V D K E F N R l her A C;lia
   ·clear*-ie n d s V Q D K E F N g R her A C;lia
  ·rcases hf with C|C
   ·clear*-ie n o V Q D K E F N R her B J C;lia
   ·clear*-ie d s V Q D K E F N g R her A J C;lia
  ·clear*-ie n s Q D E F N g R gr her B A J;lia
  ·clear*-ie n s V D K E F N g R gr her B A;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=A0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·clear*-ie hk hg av ur N C D J E V B0 n lmu K B A;lia
    ·clear*-ie hk hg uv ur N C D J E V rv lmu K B A;lia
   ·rcases nu with A|A
    ·clear*-ie hk hg W uk ur l C D J E V B0 lmu K O A;lia
    ·clear*-ie hk hg uv ur l C D J E V rv lmu K O A;lia
   ·rcases nu with A|A
    ·clear*-ie hk hg av ur l C D J E V B0 n lmu K O A;lia
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·clear*-ie hk hg d ur N C D J E V lmu K O A S;lia
       ·clear*-ie hk hg d uk l C D J E V lmu K O A P;lia
      ·clear*-ie hk hg d uv N C D J E V lmu K O A P;lia
     ·obtain I|I:=step53 e 0
      ·clear*-ie hk hg d N C D J lmu K O A P I;lia
      ·obtain S|S:=h.byR74 3
       ·clear*-hk hg d uv l C D E U Q V lmu K O A S;lia
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·clear*-hk d ue l C D J E V lmu R O A I S f;lia
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·clear*-hk N C D J E V lmu R K O A I S f o;lia
          ·clear*-hk ue N C D J E V lmu R O A I S f o;lia
         ·clear*-hk ue N C D J E V lmu R O A I S f o;lia
   ·clear*-ie hk ur N C D J E V n rv R K F;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·clear*-ie hk hL av N C D J E V B0 n rv lmu R y A;lia
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear*-R P;omega
    ·clear*-ie hk hL uv uk C D J E V rv lmu R y A g;lia
    ·rcases uca nuq with I|⟨I,C0⟩
     ·clear*-ie hk hL d uv C D J E V lmu y A P g I;lia
     ·clear*-ie hk ur C D J E V A0 rv y A P g I;lia
    ·clear*-ie hk ur l N C D J E V A0 rv lmu y A g;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have Aa:=high.eq
  have Ab:=high.w2
  have Ac:=high.w5
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain⟨lm,la,lb⟩:=h.peak high
  obtain⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·clear*-n uk cm E N g P0 P Q hg la A B x Aa Ab;lia
   ·clear*-d cm E V N g P0 A0 Q hg A D Aa Ab Ac;lia
   ·clear*-n uk cm E N g P0 P A0 Q hg A B D Aa Ab;lia
   ·clear*-d cm E V N g P0 Q hg la A B Aa Ab Ac;lia
   ·clear*-n ur F E N g P0 P Q la C A B x Aa Ab;lia
   ·obtain R|R:=h.byR74 5
    ·clear*-n cm E V l g P A0 Q hg la A D R Aa;lia
    ·obtain O|O:=step53 k 10
     ·clear*-d cm E V N g P0 ie la C A D R O Aa;lia
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·clear*-d cm E V K N P0 C A D R O f;lia
      ·clear*-cm E V N g P hg ie A D R f C0 K0 D0 Aa;lia
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·clear*-n F E K N P0 ie lm C A B D R Aa Ab;lia
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·clear*-un n F E K P lm C A B D O S Aa Ab;lia
       ·clear*-un n F E K N P hg A B D j O S Aa Ab;lia
      ·obtain S|S:=step53 k 13
       ·clear*-un n F E K P lm C A B D O S Aa Ab;lia
       ·clear*-un n F E K N P hg lm A B D O S Aa Ab;lia
     ·clear*-d F E K N P0 ie C A B D j O Aa Ab;lia
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·clear*-d n F E N P lm C A B D j O f Aa Ab;lia
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·clear*-d F E N Q lm C A B D j O f S Aa;lia
       ·clear*-F E N P la C A B D j O S F0 G0 Aa Ab;lia
     ·clear*-d n F E K P0 P C A B D j O Aa Ab Ac;lia
    ·clear*-d F E K N P0 ie lm C A B D j Aa;lia
    ·clear*-d F E K N P0 ie lm C A B D j Aa;lia
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     clear*-d cm E V K N P0 Q la C A B Aa Ab Ac;lia
    ·clear*-d n cm E V K N P0 P hg la B ge8 Aa Ab Ac;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-uk ur E V N P0 P Q ie hw la C m y Aa Ab;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-d uk cm E V N P0 P Q hw la C y Aa Ab Ac;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-n uk ur cm E V N P0 P Q hw la m y Aa Ab;lia
theorem uBack76:SoloRules70 16 ⟨256817720062030930692864,256817720062030930692864,-268876989800139719330376,85551769481862637968756,134438494900069859665188,-44812831633356619888396,-12221681354551805424108,0,64163827111396978476567,7985375953258186829476,4544121977874756780000,61108406772759027120540,-122216813545518054241080,36665044063655416272324,3055420338637951356027,0,9166261015913854068081⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have Aa:=h.pay.pos
  have Ab:=h.pay.floor
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,hE,d,P,hB,_,hR,_,hA,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·clear*-Aa g n hE hR U P Q F D B ezr N hB;lia
  ·clear*-Aa g V n hE hR U P Q F D B ezr hB;lia
  ·clear*-Aa K hE hR P I A F D B erz ezr N;lia
  ·clear*-Aa Ab j hE hA hR P I A F D B erz C;lia
  ·clear*-Aa j rb hE hR P S I A D B erz N;lia
  ·obtain R|R:=h.byR74 1
   ·clear*-R S A ez kwz;lia
   ·clear*-Aa Ab g C l K m R hE U I D N hB kz;lia
  ·clear*-Aa g C l n W P I A F D B kwz;lia
  ·clear*-Aa g l n W P I A F D B N kwz;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have Ac:=h.pay.pos
  have Ad:=h.pay.floor
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,hB,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·clear*-hg C Q K ie o Ac W U hw A O F D;lia
   ·clear*-hg C Q j K R ie Ac S A O F D B N hB;lia
  ·rcases hf with C|C
   ·clear*-hg C Q K R ie J Ac S O F D B N hB;lia
   ·clear*-hg C j K ie J Ac U V O F D N her hB;lia
  ·clear*-ie J Ac U V A O F D gr B N her hB;lia
  ·clear*-K R ie Ac V S hw A O F D gr B her;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have Ae:=h.pay.pos
  have Af:=h.pay.floor
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=A0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·clear*-hg K ie Ae hL B0 W U V A J B C hk N hs;lia
    ·clear*-hg K ie Ae hL W U V A J B C hk N hs;lia
   ·rcases nu with A|A
    ·clear*-O hg K ie Ae B0 W U V A J B C hk N hs;lia
    ·clear*-O hg K ie Ae W U V A J B C hk N hs;lia
   ·rcases nu with A|A
    ·clear*-O hg K ie Ae B0 W U V A J B C hk N hs;lia
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·clear*-hg K ie S x U A hk hs;lia
       ·clear*-O hg K ie S Ae d U I A B C hk N;lia
      ·clear*-O R Ae x P d U I B C hk N hs;lia
     ·obtain I|I:=step53 e 0
      ·clear*-O hg K ie Ae P d I A J B C hk N;lia
      ·obtain S|S:=h.byR74 3
       ·clear*-O hg S K ie Ae P d U A B C hk N;lia
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·clear*-O f S R Ae P d I J B C hk N;lia
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·clear*-f m S ie U hk hs;lia
          ·clear*-O f m S R Ae o V I J B C hk N;lia
         ·clear*-O f s S R Ae o V I J B hk N hs;lia
   ·clear*-rv j K R ie Ae d J C hk N F hs;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·clear*-j l R ie y Ae B0 W U V J A C hk lmu hs;lia
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear*-R P;omega
    ·clear*-j R ie y Ae W U V J A C hk g lmu hs;lia
    ·rcases uca nuq with I|⟨I,C0⟩
     ·clear*-I P l ie y Ae W U V J A C hk lmu hs;lia
     ·clear*-I P rv j l ie y Ae d J A C hk hs;lia
    ·clear*-j l ie y Ae W U V J A C hk g lmu hs;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have Ag:=high.eq
  have Ah:=h.pay.pos
  have Ai:=h.pay.floor
  have Aj:=high.w2
  have Ak:=high.w5
  have Al:=h.limit
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain⟨lm,la,lb⟩:=h.peak high
  obtain⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·clear*-hg Q l U A0 hw A g Ag;lia
   ·clear*-hg Q l U A0 hw A g Ag;lia
   ·clear*-hg Q F l B d E A0 hw A D Ah g I Ag;lia
   ·clear*-hg Q P F Ai B W V E A0 A N Ah g I Ag;lia
   ·clear*-hg Q P F Ai B W E A0 A N Ah g I x Ag;lia
   ·obtain R|R:=h.byR74 5
    ·clear*-Q F l d U V E A0 A C R D Ah g I Ag;lia
    ·obtain O|O:=step53 k 10
     ·clear*-P F l ie W O V E A0 A C R D Ah g;lia
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·clear*-f F d O V E A C N P0 R D Ah;lia
      ·clear*-D0 f P F ie V E A C N R D Ah C0 Ag;lia
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·clear*-F Aj n B lm U E j A C N P0 D Ah Ag;lia
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·clear*-Q F l ie B d E A C D S Ah o O Ag;lia
       ·clear*-hg P un F n B E A f D S s I O Ag;lia
      ·obtain S|S:=step53 k 13
       ·clear*-F l Aj B lm d E A C f D S O Ag;lia
       ·clear*-hg P un F n B E A f N D S I O Ag;lia
     ·clear*-F ie B d E j A C N D o s O Ag;lia
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·clear*-lm U j A C f I Ag;lia
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·clear*-Q S F B d E A C N D f s I Ag;lia
       ·clear*-F0 S Aj N o I;lia
     ·clear*-K U j I O;lia
    ·clear*-F l Aj ie B lm d E A C P0 D s Ag;lia
    ·clear*-Q F ie B lm d E A C N D Ah s Ag;lia
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     clear*-F l Ai Aj B d V E A C N Ah I Ag;lia
    ·clear*-P F l Ai Aj B ge8 W V E C N Ah I Ag;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-Q P l Aj m W V E A0 y C N Ah g I Ag;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-Q P l Aj W V E A0 y cm C N Ah g I Ag;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-Q P l Aj m W V E A0 y C N Ah g I Ag;lia
theorem uFit76:SoloRules70 16 ⟨144064,50304,-212352,53088,53088,-68928,-15840,0,21777,124800,0,18624,-46908,12444,2394,0,3111⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·clear*-g D N E U P ezr erz A B Q;lia
  ·clear*-g D E U P ezr erz A B Q V;lia
  ·clear*-g m D N I E F d P erz ar A B;lia
  ·clear*-l x ya ay D I E d P erz ar A B C;lia
  ·clear*-l x ya D N I E d P ez erz kz ar A B;lia
  ·obtain R|R:=h.byR74 1
   ·clear*-l n D N I E U W P ez kwz A C R;lia
   ·clear*-K D N I E F d ez kz A C R;lia
  ·clear*-l m D I E F W P ez kz kwz ar A B C;lia
  ·clear*-l x ya D N I E U W P ez kz kwz ar A B;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have Aa:=h.limit
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·clear*-W n Q D K E N g P R j l her A C Aa;lia
   ·clear*-ie n Q D K E F N g R j her B A C Aa;lia
  ·rcases hf with C|C
   ·clear*-ie W n Q D K E F N R j her B J C Aa;lia
   ·clear*-ie n Q D K E F N g R j her A J C Aa;lia
  ·clear*-ie n Q D E F N g P R gr her B A J;lia
  ·clear*-ie n V D K E F N g R j gr her B A Aa;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have Ab:=h.limit
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=A0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·clear*-ie hk hg av ur N C D J E V B0 rv lmu K B A;lia
    ·clear*-ie hk hg uv av N C D J E V rv lmu K B A Ab;lia
   ·rcases nu with A|A
    ·clear*-ie hk hg uv ur N C D J E V B0 rv lmu K O A;lia
    ·clear*-ie hk hg un uv N C D J E V rv lmu K O A;lia
   ·rcases nu with A|A
    ·clear*-ie hk hg uv ur N C D J E V B0 rv lmu K O A;lia
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·clear*-ie hk hg d uv N C D E Q V lmu K O A S;lia
       ·clear*-ie hk hg d N C D E Q lmu K O A P I;lia
      ·clear*-ie hk hg d uv N C D E V lmu K O A P I;lia
     ·obtain I|I:=step53 e 0
      ·clear*-ie hk hg d uv N C D J E V lmu K O A I;lia
      ·obtain S|S:=h.byR74 3
       ·clear*-hk hg d uv N C D E U Q V lmu K O A S;lia
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·clear*-hk W av N C D E Q V lmu R O A I S f Ab;lia
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·clear*-hk N C D J E V lmu R B O A I S f o;lia
          ·clear*-hk N C D J E V lmu R O A I S f o m;lia
         ·clear*-hk N D E Q V lmu R O A I S f G0 o s;lia
   ·clear*-ie hk ur N C D J E V n rv R K F;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·clear*-ie hk hL av ur N C D J E V B0 rv lmu R y A;lia
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear*-R P;omega
    ·clear*-ie hk hL uv av C D J E V rv lmu R y A g Ab;lia
    ·rcases uca nuq with I|⟨I,C0⟩
     ·clear*-ie hk uv av C D J E V rv lmu y A P g I Ab;lia
     ·clear*-ie hk ur C D J E V rv y A P g I C0;lia
    ·clear*-ie hk uv av l N C D J E V rv lmu y A g Ab;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have Ac:=high.eq
  have Ad:=h.limit
  have Ae:=high.w2
  have Af:=high.w5
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain⟨lm,la,lb⟩:=h.peak high
  obtain⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·clear*-uv F E K P0 P Q hg ie hw la A B x Ac Ad;lia
   ·clear*-uv cm E V K P0 P Q hg ie hw la A D Ac Ad;lia
   ·clear*-d F E K N P0 Q hg ie la A B D Ac Ae;lia
   ·clear*-uv n cm E V K P0 P hg ie hw la A B Ac Ad;lia
   ·clear*-uv n F E K P0 U P hg hw la A B x Ac Ad;lia
   ·obtain R|R:=h.byR74 5
    ·clear*-d cm E V l Q hg ie la A D R Ac;lia
    ·obtain O|O:=step53 k 10
     ·clear*-d cm E V K g P0 ie la C A D R O Ac;lia
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·clear*-d cm E V K N P0 C A D R O f;lia
      ·clear*-cm E V K N g P ie C A D R f C0 D0 Ac;lia
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·clear*-uv n F E K N ie lm C A B D R Ac Ae;lia
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·clear*-d F E K l N ie C A B D j O Ac Ae;lia
       ·clear*-d n F E K N P ie C A B D j S Ac Ae;lia
      ·obtain S|S:=step53 k 13
       ·clear*-d n F E K P0 P ie C A B D j O Ac Ae;lia
       ·clear*-d n F E K P0 P ie C A B D j O Ac Ae;lia
     ·clear*-d F E K N P0 ie C A B D j O Ac Ae;lia
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·clear*-d F E N ie C A B D j O f Ae Af;lia
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·clear*-d F E N Q C A B D j o O S Ac Af;lia
       ·clear*-F E N g P C A B D j O S F0 G0 Ac Ae;lia
     ·clear*-d F E K N g ie C A B D j O Ae;lia
    ·clear*-d F E K N ie lm C A B D j o Ac Ae;lia
    ·clear*-d F E K N ie lm C A B D j o Ac Ae;lia
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     clear*-uv n cm E V K P0 P ie la C A B Ac Ae Af;lia
    ·clear*-uv n cm E V K P0 P ie la C B ge8 Ac Ae Af;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-uv n E V K N P0 P ie la C m y Ac Af Ad;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-uv E V K N P0 P ie hw la C m y Ac Ae Ad;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-uv cm E V K g P0 P ie hw la m y Ac Ae Ad;lia
theorem nearF80:SoloRules70 16 ⟨2854167552,1196550144,-1401638400,440810496,585154304,-1025964800,-36085952,0,251207271,924741952,0,7007717376,-584357508,143547012,38429118,0,35886753⟩:=by
 constructor
 .intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have Aa:=h.pay.pos
  have Ab:=h.pay.floor
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,hE,d,P,hB,_,hR,_,hA,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  .linarith only[A,B,D,E,F,J,N,P,Q,erz,ezr,s]
  .linarith only[A,B,D,E,F,J,P,Q,V,erz,ezr,s]
  .linarith only[A,B,D,E,F,I,N,P,erz,ezr,g,s]
  .linarith only[A,B,C,D,E,F,I,N,P,W,erz,ezr,kwz,s]
  .linarith only[A,B,D,E,F,I,N,P,erz,ez,ezr,g,kwz,s]
  .obtain R|R:=h.byR74 1
   .linarith only[A,C,D,E,F,I,K,N,P,R,U,W,ez,kwz]
   .linarith only[A,C,D,E,F,I,K,N,P,R,U,ez,ezr,kz]
  .linarith only[A,B,C,D,E,F,I,K,P,U,W,ez,ezr,kwz]
  .linarith only[A,B,D,E,F,I,K,N,P,W,ez,ezr,kwz,kz]
 .intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have Ac:=h.pay.pos
  have Ad:=h.pay.floor
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,hB,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  .rcases hf with C|C
   .linarith only[A,C,D,E,F,K,N,P,Q,R,her,ie,l,m,n]
   .linarith only[A,B,C,D,E,F,K,N,Q,R,d,her,hg,j,n,x]
  .rcases hf with C|C
   .linarith only[B,C,D,E,F,J,K,N,Q,R,her,ie,m,n,x]
   .linarith only[A,C,D,E,F,J,K,N,Q,R,d,her,hg,j,n,x]
  .linarith only[A,B,D,E,F,J,N,P,Q,R,V,gr,her,ie,n]
  .linarith only[A,B,D,E,F,K,N,Q,R,V,ef,gr,her,ie,n]
 .intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have Ae:=h.pay.pos
  have Af:=h.pay.floor
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=A0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  .specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   .rcases nu with A|A
    .linarith only[A,B,B0,C,D,E,J,K,N,U,V,av,hg,hs,lmu,rv,ue]
    .linarith only[A,B,C,D,E,J,K,N,U,V,d,hg,hk,lmu,rv,uv]
   .rcases nu with A|A
    .linarith only[A,B,B0,C,D,E,J,K,N,O,U,V,av,hg,hs,rv,ue]
    .linarith only[A,B,C,D,E,J,K,N,O,U,V,d,hg,hk,rv,uv]
   .rcases nu with A|A
    .linarith only[A,B0,C,D,E,J,K,N,O,V,av,hs,l,lmu,rv,ue,ur]
    .obtain P|P:=step53 k 2
     .obtain I|I:=step53 r 7
      .obtain S|S:=step53 k 1
       .linarith only[A,C,D,E,K,N,O,Q,S,U,V,d,hg,hk,lmu,rv]
       .linarith only[A,C,D,E,I,K,N,O,Q,S,U,V,d,hg,hk,lmu]
      .linarith only[A,C,D,E,I,J,K,N,O,P,U,V,d,hk,lmu,ue]
     .obtain I|I:=step53 e 0
      .linarith only[A,C,D,I,J,K,N,O,P,V,d,hg,hk,ie,lmu]
      .obtain S|S:=h.byR74 3
       .linarith only[A,C,D,E,K,N,O,P,Q,S,U,V,d,hg,hk,lmu]
       .rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        .linarith only[A,C,D,E,I,J,K,N,O,S,V,d,f,hk,lmu,rv]
        .have vr:=hv f
         obtain s|s:=step53 z 2
         .obtain m|m:=step53 k 4
          .linarith only[B,C,D,E,H0,I,J,O,R,S,V,d,hk,l,m]
          .linarith only[B,C,D,I,J,O,R,S,V,f,hk,l,m,uv]
         .linarith only[A,D,E,I,J,K,O,R,S,V,f,hk,l,lmu,s,uv]
   .linarith only[C,D,E,F,J,K,R,V,hk,l,rv,ue,ur]
  .have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   .linarith only[A,B0,C,D,E,J,N,R,U,V,av,hL,hs,lmu,rv,ue,y]
   .rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    .clear*-R P;omega
    .linarith only[A,C,D,E,J,N,R,V,d,g,hk,lmu,rv,ue,ur,y]
    .rcases uca nuq with I|⟨I,C0⟩
     .linarith only[A,C,D,E,I,J,P,U,V,d,g,hk,lmu,rv,ue,y]
     .linarith only[A,C,D,E,I,J,P,V,d,g,hk,rv,ue,ur,y]
    .linarith only[A,C,D,E,J,N,V,d,g,hk,l,lmu,rv,ue,ur,y]
 .intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have Ag:=high.eq
  have Ah:=h.pay.pos
  have Ai:=h.pay.floor
  have Aj:=high.w2
  have Ak:=high.w5
  have Al:=h.limit
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain⟨lm,la,lb⟩:=h.peak high
  obtain⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  .specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   .linarith only[A,Ag,B,E,F,K,N,P,P0,d,hg,hw,la,lm,n,x]
   .linarith only[A,Ag,D,E,F,K,N,P,P0,V,d,hg,hw,la,lm,n]
   .linarith only[A,Ag,Aj,B,D,E,F,K,N,P,P0,d,hg,hw,la,n]
   .linarith only[Ag,Aj,B,E,F,K,N,P,P0,V,cm,d,hw,la,lm,n]
   .linarith only[Aj,B,E,F,K,N,P,P0,cm,d,hw,la,lm,n,ur,x]
   .obtain R|R:=h.byR74 5
    .linarith only[A,Ag,D,E,F,I,K,N,P,Q,R,V,d,hg,l,la]
    .obtain O|O:=step53 k 10
     .linarith only[A,Ag,C,D,E,K,N,O,P,P0,R,V,cm,d,g,la]
     .rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      .linarith only[A,C,D,E,K,N,O,P,R,V,cm,d,f,ie]
      .linarith only[A,Ag,C,C0,D,E,K,N,P,R,V,cm,d,ie]
   .rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    .linarith only[A,Aj,B,D,E,K,N,P,P0,R,cm,d,hw,la,lm,ur]
    .obtain O|O:=h.byR74 5
     .obtain f|f:=step53 p 34
      .obtain S|S:=step53 k 13
       .linarith only[A,Ag,Aj,B,C,D,E,K,O,P,Q,S,cm,lm,n]
       .linarith only[A,Ag,Aj,B,D,E,K,O,P,Q,S,cm,f,n,o,s,un]
      .obtain S|S:=step53 k 13
       .linarith only[A,Ag,Aj,B,C,D,E,K,O,P,Q,S,cm,lm,n]
       .linarith only[A,Ag,Aj,B,D,E,F,K,N,O,P,S,hg,n,o,un]
     .linarith only[A,Ag,Aj,Ak,B,C,D,E,K,N,O,P,P0,cm,d,j]
    .obtain O|O:=step53 b 0
     .obtain f|f:=step53 k 13
      .linarith only[A,Ag,Aj,B,C,D,E,K,N,P,cm,d,f,j,lm,n]
      .rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       .linarith only[A,Aj,B,D,E,F,I,K,N,P,Q,S,cm,f,lm,n]
       .linarith only[A,Aj,Ak,B,C,D,E,F0,I,K,N,P,S,cm,d,lm]
     .linarith only[A,Aj,B,C,D,E,K,O,P,Q,cm,d,j,la,lm,n]
    .linarith only[A,Ag,Aj,B,C,D,E,K,N,P,P0,cm,d,ie,j,lm]
    .linarith only[A,Ag,Aj,B,C,D,E,K,N,P,P0,cm,d,ie,j,lm]
   .rcases se C A with ⟨eq7,y7⟩|ge8
    .skip
     linarith only[A,Aj,B,C,E,K,N,P,P0,Q,V,cm,d,la,lm,n]
    .linarith only[Ag,Aj,B,E,K,N,P,P0,V,cm,d,ge8,hw,la,lm,n]
  .have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[Aj,C,E,K,N,P,P0,V,d,hw,la,lm,m,n,ur,y]
  .have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[Ag,Aj,C,E,K,N,P,P0,V,d,hw,la,lm,m,n,y]
  .have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[Aj,E,K,N,P,P0,V,cm,d,hw,la,lm,m,n,ur,y]
theorem nearW80:SoloRules70 16 ⟨18799972096,9399985920,-9102820352,3216600576,4303707392,-7520307968,-271776704,0,1858037643,5640630016,37104624,6963207168,-4278336372,1061735796,273282246,0,265433949⟩:=by
 constructor
 .intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have Aa:=h.pay.pos
  have Ab:=h.pay.floor
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,hE,d,P,hB,_,hR,_,hA,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  .linarith only[A,Aa,B,D,E,F,J,N,P,Q,erz,ezr,s]
  .linarith only[A,Aa,B,D,E,F,J,P,Q,V,erz,ezr,s]
  .linarith only[A,Aa,B,D,E,F,I,N,P,erz,ezr,g,s]
  .linarith only[A,B,C,D,E,F,I,K,N,P,erz,ezr,rb,s]
  .linarith only[A,B,D,E,F,I,K,N,P,cm,erz,ezr,rb,s]
  .obtain R|R:=h.byR74 1
   .linarith only[A,Aa,C,D,E,F,I,K,N,P,R,U,W,ez,kwz]
   .linarith only[A,Ab,C,D,E,F,I,K,N,P,R,U,ez,ezr,kz,m]
  .linarith only[A,Ab,B,C,D,E,F,I,K,P,U,W,ez,ezr,kwz,m]
  .linarith only[A,Ab,B,D,E,F,I,K,N,P,U,W,ez,kwz,m,rb]
 .intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have Ac:=h.pay.pos
  have Ad:=h.pay.floor
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,hB,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  .rcases hf with C|C
   .linarith only[A,C,D,E,F,K,N,O,P,Q,R,her,hg,l,lf,n]
   .linarith only[A,Ad,B,C,D,E,F,K,N,Q,R,V,d,ef,her,j,lf]
  .rcases hf with C|C
   .linarith only[B,C,D,E,F,J,K,N,Q,R,her,hg,ie,lf,n,x]
   .linarith only[A,Ad,C,D,E,F,J,K,N,Q,R,V,d,ef,her,j,lf]
  .linarith only[A,Ad,B,D,E,F,J,N,Q,R,U,V,d,gr,her,ie,n]
  .linarith only[A,Ad,B,D,E,F,K,N,Q,R,V,d,ef,gr,her,ie,n]
 .intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have Ae:=h.pay.pos
  have Af:=h.pay.floor
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=A0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  .specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   .rcases nu with A|A
    .linarith only[A,B,B0,C,D,E,J,K,N,U,V,av,d,hg,hs,lmu,rb,ue]
    .linarith only[A,B,C,D,E,J,K,N,U,V,d,hg,hk,lmu,rb,rv,uv]
   .rcases nu with A|A
    .linarith only[A,B,B0,C,D,E,J,K,N,O,U,V,d,hg,hs,rb,ue,uk]
    .linarith only[A,B,C,D,E,J,K,N,O,U,V,d,hg,hk,rb,rv,uv]
   .rcases nu with A|A
    .linarith only[A,B0,C,D,E,J,K,N,O,U,V,av,d,hg,hs,lmu,rb,ue]
    .obtain P|P:=step53 k 2
     .obtain I|I:=step53 r 7
      .obtain S|S:=step53 k 1
       .linarith only[A,Ae,C,D,E,K,N,O,Q,S,U,V,d,hg,hk,lmu,rv]
       .linarith only[A,Ae,C,D,I,K,N,O,Q,S,U,V,d,hg,hk,lmu]
      .linarith only[A,Ae,C,D,E,I,J,K,N,O,P,U,V,d,hk,lmu,x]
     .obtain I|I:=step53 e 0
      .linarith only[A,Ae,C,D,I,J,K,N,O,P,V,d,hg,hk,ie,lmu]
      .obtain S|S:=h.byR74 3
       .linarith only[A,Ae,C,D,E,K,N,O,P,Q,S,U,V,d,hg,hk,lmu]
       .rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        .linarith only[A,Ae,Af,C,D,E,I,J,K,N,O,S,V,av,d,f,hk,lmu]
        .have vr:=hv f
         obtain s|s:=step53 z 2
         .obtain m|m:=step53 k 4
          .linarith only[Ae,B,C,D,E,H0,I,J,O,R,S,V,d,hk,l,m]
          .linarith only[Ae,B,C,D,I,J,O,R,S,V,d,f,hk,hs,l,m]
         .linarith only[A,Ae,D,E,I,J,K,O,R,S,V,d,f,hk,l,lmu,s]
   .linarith only[Ae,C,D,E,F,J,K,R,V,hk,l,n,rv,ue,ur]
  .have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   .linarith only[A,B0,C,D,E,J,N,R,U,V,av,d,hL,hs,l,rb,ue,y]
   .rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    .clear*-R P;omega
    .linarith only[A,C,D,E,J,R,U,V,d,g,hL,hk,lmu,rb,rv,ue,y]
    .rcases uca nuq with I|⟨I,C0⟩
     .linarith only[A,C,D,E,I,J,P,U,V,d,g,hk,lmu,rb,rv,ue,y]
     .linarith only[A,Ae,C,D,E,I,J,P,V,d,g,hk,rv,ue,ur,y]
    .linarith only[A,C,D,E,J,U,V,d,g,hL,hk,l,lmu,rb,rv,ue,y]
 .intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have Ag:=high.eq
  have Ah:=h.pay.pos
  have Ai:=h.pay.floor
  have Aj:=high.w2
  have Ak:=high.w5
  have Al:=h.limit
  norm_num[ubJ] at lev
  subst H
  obtain⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain⟨lm,la,lb⟩:=h.peak high
  obtain⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  .specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   .linarith only[A,Ag,B,E,F,K,N,P,P0,Q,d,hg,la,lb,lm,n,x]
   .linarith only[A,Ag,Ai,D,E,F,K,N,P,P0,Q,V,d,hg,l,la,lb]
   .linarith only[A,Ag,Ai,B,D,E,F,K,N,P,P0,Q,d,hg,la,lb,lm]
   .linarith only[Ag,Aj,B,E,F,K,N,P,P0,V,cm,d,hw,la,lb,lm,n]
   .linarith only[Aj,B,E,F,K,N,P,P0,cm,d,hw,la,lb,lm,n,ur,x]
   .obtain R|R:=h.byR74 5
    .linarith only[A,Ag,Ah,D,E,F,I,K,P,Q,R,V,d,hg,l,la]
    .obtain O|O:=step53 k 10
     .linarith only[A,Ag,Ah,C,D,E,K,N,O,P,P0,R,V,cm,d,g,la]
     .rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      .linarith only[A,Ah,C,D,E,K,N,O,P,R,V,cm,d,f,ie]
      .linarith only[A,Ag,Ah,C,C0,D,E,K,K0,N,P,R,V,cm,d,g,ie]
   .rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    .linarith only[A,Aj,B,D,E,F,K,N,P0,R,cm,d,hw,j,la,lm,n]
    .obtain O|O:=h.byR74 5
     .obtain f|f:=step53 p 34
      .obtain S|S:=step53 k 13
       .linarith only[A,Ag,Aj,B,C,D,E,K,O,P,S,cm,d,lm,n,s]
       .linarith only[A,Ag,Aj,B,D,E,K,O,P,Q,S,cm,f,n,o,s,un]
      .obtain S|S:=step53 k 13
       .linarith only[A,Ag,Aj,B,C,D,E,K,O,P,Q,S,cm,f,lm,n,o]
       .linarith only[A,Ag,Aj,B,D,E,F,K,N,O,P,Q,S,n,o,s,un]
     .linarith only[A,Ag,Aj,Ak,B,C,D,E,K,N,O,P,P0,Q,cm,d,s]
    .obtain O|O:=step53 b 0
     .obtain f|f:=step53 k 13
      .linarith only[A,Ag,Aj,Ak,B,C,D,E,I,K,P,cm,d,f,lm,n,s]
      .rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       .linarith only[A,Aj,B,D,E,F,I,K,N,P,Q,S,cm,f,lm,n,s]
       .linarith only[A,Ai,Aj,Ak,B,C,D,E,F0,I,K,N,P,S,cm,d,lm]
     .linarith only[A,Ah,Aj,Ak,B,C,D,E,I,K,O,P,cm,d,la,lm,n]
    .linarith only[A,Ag,Aj,Ak,B,C,D,E,K,P,P0,Q,cm,d,j,lm,s]
    .linarith only[A,Ag,Aj,Ak,B,C,D,E,E0,K,P,P0,cm,d,j,lm,s]
   .rcases se C A with ⟨eq7,y7⟩|ge8
    .skip
     linarith only[A,Ai,Aj,Ak,B,C,E,I,K,N,P,V,cm,d,la,lm,n]
    .linarith only[Ai,Aj,Ak,B,E,I,K,N,P,V,cm,d,ge8,la,lb,lm,n]
  .have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[Aj,C,E,K,N,P,P0,V,d,hw,la,lb,lm,m,n,ur,y]
  .have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[Ag,Aj,C,E,K,N,P,P0,V,d,hw,la,lb,lm,m,n,y]
  .have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[Aj,E,K,N,P,P0,V,cm,d,hw,la,lb,lm,m,n,ur,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
