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
  obtain ⟨⟨U,un,l,Q,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,I,F,E,d,O,f,P,g,_,S,j,_,_,_,_,_,_,_,x⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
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
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv N
     clear*-D F O E I j kz A B C K N s ve;lia
  ·clear*-D F g P O S x E j l kwz A B C;lia
  ·clear*-D F g P O E f I Q ez kwz A B;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,o,U,V,uv,s,uk,ur,ue,yn,ya,ay,j,rb⟩,R,C,O,K,n,N,D,E,F,_,P,S,_,_,_,_,g,_,_,C0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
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
  obtain ⟨⟨s,un,n,S,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,W,B,_,C,A0,F,E,I,_,_,d,f,L0,_,V0,W0,D0,_,E0,o⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=V0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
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
    ·clear * - O R;omega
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
  obtain ⟨⟨re,un,j,Q,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,J,E,V,I,g,P,W,F,N,_,S,f,C0,_,_,_,O,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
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
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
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
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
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
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=A0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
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
    ·clear * - R P;omega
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
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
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
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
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
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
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
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=A0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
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
    ·clear * - R P;omega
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
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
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

theorem uBack76:SoloRules70 16 ⟨325755738880,235527952000,-242941477504,79245342480,120315074000,-121470738752,-10267432880,0,56323390725,158153285792,6356124160,55023820560,-111430137180,32184794700,3718938270,0,8046198675⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have Aa:=h.pay.pos
  have Ab:=h.pay.floor
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·clear*-s D N E F U P ezr erz kwz A B Q Aa;lia
  ·clear*-s D E F P ezr erz kz kwz A B Q V Aa;lia
  ·clear*-g o D N I E F P ezr erz A B Aa;lia
  ·clear*-o s x ya rb D I E U d P erz ar A B C Aa;lia
  ·clear*-m s x ya rb D N I E U P erz az ar A B Aa;lia
  ·obtain R|R:=h.byR74 1
   ·clear*-K m D N I E W P ez kz kwz A C R Aa Ab;lia
   ·clear*-K l x ya rb D N I E U ez kz A C R Aa Ab;lia
  ·clear*-K l s rb D I E U W ez kwz A B C Aa;lia
  ·clear*-l m rb D N I E P f ez kz kwz A B Aa Ab;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have Ac:=h.pay.pos
  have Ad:=h.pay.floor
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·clear*-ie hg U n o V D K E N P her lf A C Ac;lia
   ·clear*-S U Q D K E N g R j l her B A C Ac Ad;lia
  ·rcases hf with C|C
   ·clear*-ie S U s Q D K E N g her lf B J C Ac;lia
   ·clear*-U V Q D K E F N g j her A J C Ac Ad;lia
  ·clear*-ie U n d Q D E F R ef gr her B A J Ac Ad;lia
  ·clear*-ie hw n V D K E N g R j gr her B A Ac Ad;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have Ae:=h.pay.pos
  have Af:=h.pay.floor
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=A0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·clear*-ie hk hg av uk ur N C D E V B0 lmu K B A Ae Af;lia
    ·clear*-ie hk hg uv ur rb N C D E Q V lmu K B A Ae;lia
   ·rcases nu with A|A
    ·clear*-ie hk hg av uk N C D J E V B0 lmu K O A Ae Af;lia
    ·clear*-ie hk hg uv uk rb N C D E V B0 lmu K O A Ae Af;lia
   ·rcases nu with A|A
    ·clear*-ie hk hg av uk ur N C D E V B0 lmu K O A Ae Af;lia
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·clear*-ie hk hg d av N C D E Q V lmu K O A S Ae Af;lia
       ·clear*-ie hk hg d av N C D E Q V lmu K O A P Ae Af;lia
      ·clear*-ie hk hg d N C D E B0 lmu K O A P I Ae Af;lia
     ·obtain I|I:=step53 e 0
      ·clear*-ie hk hg d N C D J lmu K O A P I Ae;lia
      ·obtain S|S:=h.byR74 3
       ·clear*-hk hg d uv N C D E U Q V lmu K O A S Ae;lia
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·clear*-hk d N C D J E B0 lmu R O A I S f Ae Af;lia
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·clear*-hk l C D J E V lmu R O A I S f F0 o Ae Af;lia
          ·clear*-hk l C D J E V lmu R O A I S f F0 o m Af;lia
         ·clear*-hk hg N D E V lmu K O A I S f F0 o s Ae Af;lia
   ·clear*-ie hk ur N C D J E V A0 rv R K F Ae;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·clear*-ie hk hL hg av uk rb N C D E V B0 R y A Ae Af;lia
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear * - R P;omega
    ·clear*-ie hk hL d uv ur rb C D E A0 lmu R y A g Ae;lia
    ·rcases uca nuq with I|⟨I,C0⟩
     ·clear*-ie hk uv ur rb C D E V A0 lmu y A P g I Ae;lia
     ·clear*-ie hk ur C D J E V A0 rv y A P g I Ae;lia
    ·clear*-ie hk hL uv ur l rb C D E V A0 lmu y A g Ae;lia
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have Ag:=high.eq
  have Ah:=h.pay.pos
  have Ai:=h.pay.floor
  have Aj:=high.w2
  have Ak:=high.w5
  have Al:=h.limit
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·clear*-n uk F E K N g P Q hg ie A B x Ag Ah Ai;lia
   ·clear*-d uk cm E V K l g P0 Q hg lb A D Ag Ah Ai;lia
   ·clear*-n uk F E K l N g P0 P Q hg A B D Ag Ah;lia
   ·clear*-d uk cm E V g P0 Q hg la lb A B Ag Aj Ah Ai;lia
   ·clear*-n uk F E K g P Q hg ie lb A B x Ag Ah Ai;lia
   ·obtain R|R:=h.byR74 5
    ·clear*-d cm E V l A0 Q hg la A D R Ag Ah;lia
    ·obtain O|O:=step53 k 10
     ·clear*-d cm E V K N g P0 la C A D R O Ag Ah;lia
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·clear*-d cm E V K N P0 C A D R O f Ah;lia
      ·clear*-cm E V K N g P hg ie A D R f C0 D0 Ag Ah;lia
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·clear*-n F E K P0 Q C A B D R j Ag Aj Ak Ah Ai;lia
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·clear*-d F E K l lm C A B D j s Ag Aj;lia
       ·clear*-d n F E K P lm C A B D j s Ag Aj;lia
      ·obtain S|S:=step53 k 13
       ·clear*-un n F E K N P C A B D j f Ag Aj Ak Ai;lia
       ·clear*-un n F E K l N P C A B D j f Ag Aj Ai;lia
     ·clear*-d n F E K P lm C A B D j s Ag Aj;lia
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·clear*-d F E lm C A B D j s O f Ag Aj Ak Ah;lia
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·clear*-d F E N lm C A B D j s O S Ag Aj Ak;lia
       ·clear*-F E N P C A B D s O S F0 G0 Ag Aj Ak Ai;lia
     ·clear*-d F E K lm C A B D j s O Ag Aj Ak Ah;lia
    ·clear*-d n F E K P ie lm C A B D E0 Ag Aj;lia
    ·clear*-d F E K ie lm C A B D s E0 Ag Aj Ak Ah;lia
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     clear*-W d cm E V K P0 Q lb C A B Ag Aj Ak Ah Ai;lia
    ·clear*-d cm E V K P0 Q la C B ge8 Ag Aj Ak Ah Ai;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-W d uv uk E V P0 Q la lb C m y Ag Aj Ah Al;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-W d uk E V g P0 Q ie la lb C m y Ag Ak Ah;lia
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   clear*-d uk ur cm E V P0 P ie la lb m y Ag Aj Ak Ah;lia

theorem uFit76:SoloRules70 16 ⟨144064,50304,-212352,53088,53088,-68928,-15840,0,21777,124800,0,18624,-46908,12444,2394,0,3111⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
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
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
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
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=A0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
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
    ·clear * - R P;omega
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
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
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

end ProximityPrize.SubmissionBinaryLower.ube.ubf
