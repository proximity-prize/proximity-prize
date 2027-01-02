import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bzg:tK:=⟨6042284,3540920,393693,886468,107903,728414,426875⟩
lemma iwT(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 U y ρ τ φ:ℤ)(hh:ccv H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 U y ρ τ φ):
 0<=1688432*H+2311568*a+107903*i+426875*m-886468*x1+2410542*U-77637*y+5778920*ρ-4200000*τ+6042284:=by
 obtain⟨_,_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,d,⟨Fk,f18_1⟩,f19,c,_,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨f27,f27_1⟩,_,_,_,_,_,_,_,_,⟨g2,_⟩,_,⟨g4,g4_1⟩,_,_,_,_,_,⟨_,g10_1⟩⟩:=hh
 by_contra! S
 have b:0 <=-1688432*H-2311568*a-107903*i-426875*m+886468*x1-2410542*U+77637*y-5778920*ρ+4200000*τ-6042285:=by clear*-S;omega
 obtain c|c|c|c:=c
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[b,f10,f13,oK,jW,f19_1,c,f4_1,f9]
  ·linarith only[f19,c]
 ·obtain j|j:=lt_or_ge x3 1
  ·obtain z|z:=lt_or_ge x7 (-1)
   ·linarith only[f12_1,oK,Fk,c,f27_1,f6,j,z]
   ·obtain J|J:=lt_or_ge a 2
    ·obtain V|V:=lt_or_ge t 1
     ·obtain W|W:=lt_or_ge ρ 1
      ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
       ·linarith only[b,f10,f13,oK,jW,f19,f19_1,c,f5,f9]
       ·obtain h6|h6:=lt_or_ge x7 0
        ·linarith only[oK,f19_1,c,f27_1,f6,W,h6]
        ·linarith only[f13,f19,f27,f6,V,W,h6]
      ·obtain h7|h7:=lt_or_ge x2 2
       ·linarith only[b,f10,f11_1,f13,jW,f18_1,f5,f7,f9,W,h7]
       ·linarith only[f11,f12_1,f13,f27,f6,j,z,V,h7]
     ·obtain T|T:=lt_or_ge x5 (-2)
      ·obtain F|F:=lt_or_ge U 1
       ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[oK,Fk,f19,f25_1,f7,T]
        ·linarith only[b,f10,oK,kI,f19_1,f25_1,f27,f5,f6_1,f9,z,T,F]
       ·obtain r|r:=lt_or_ge τ 5
        ·linarith only[b,f10,oK,f25_1,f27,f5,f6_1,f9,r,z,J,T,F]
        ·linarith only[b,f10,oK,f18_1,f27,f6_1,f9,g10_1,g2,r,z,J,F]
      ·obtain k|k:=lt_or_ge x6 1
       ·linarith only[f26_1,k,V]
       ·obtain s|s:=lt_or_ge x7 0
        ·linarith only[f25,f26,f27_1,k,s,T]
        ·linarith only[b,f10,oK,jW,f18_1,f26,f27,f5,f6_1,f9,k,s,J]
    ·obtain l|l:=lt_or_ge x6 1
     ·linarith only[f13,Fk,f26_1,f6,l,J]
     ·obtain u|u:=lt_or_ge x9 1
      ·linarith only[g10_1,u,J]
      ·obtain f|f:=lt_or_ge x7 0
       ·obtain v|v:=lt_or_ge ρ 1
        ·linarith only[oK,Fk,c,f27_1,f6,f,v]
        ·obtain w|w:=lt_or_ge x4 2
         ·linarith only[Fk,f24_1,f26,f27_1,l,f,v,w,J]
         ·linarith only[b,f10,f12_1,kI,f18_1,c,f24,f27,f4_1,f6_1,f9,j,w,z]
       ·obtain e|e:=lt_or_ge x3 0
        ·linarith only[b,f10,f12_1,oK,jW,kI,f18_1,c,f4_1,f9,e]
        ·obtain x|x:=lt_or_ge a 5
         ·obtain n|n:=lt_or_ge x9 2
          ·obtain A|A:=lt_or_ge x2 2
           ·linarith only[b,f10,f11_1,jW,f18_1,f26,f6_1,f9,g10_1,g2,g4,l,u,e,A]
           ·linarith only[b,f10,f11,kI,f18_1,f27,f6_1,f9,g10_1,g2,g4,f,e,n,A]
          ·obtain B|B:=lt_or_ge τ 4
           ·linarith only[b,f10,f13,jW,f18_1,f4,f9,g2,g4,e,n,B]
           ·linarith only[b,f10,kI,f18_1,f27,f6_1,f9,g2,g4,f,e,x,n,B]
         ·obtain C|C:=lt_or_ge t 3
          ·linarith only[b,f10,f13,jW,f27,f6,f9,g10_1,g2,g4,f,e,x,C]
          ·obtain D|D:=lt_or_ge x5 (-1)
           ·linarith only[b,f10,kI,f18_1,c,f25_1,f27,f4_1,f6_1,f9,g4,f,e,D]
           ·obtain E|E:=lt_or_ge x6 2
            ·linarith only[f26_1,C,E]
            ·linarith only[b,f10,f13,kI,f18_1,f25,f26,f4_1,f6_1,f9,g4,e,D,E]
  ·obtain g|g:=lt_or_ge x7 (-2)
   ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[f13,Fk,f19,c,f27_1,f6,f7,g]
    ·obtain d|d|d:=d
     ·linarith only[f13,oK,d,f19_1,f27_1,f6,f7,g]
     ·obtain G|G:=lt_or_ge x2 5
      ·linarith only[f11_1,d,G]
      ·obtain o|o:=lt_or_ge x4 3
       ·linarith only[f11,f24_1,G,o]
       ·obtain I|I:=lt_or_ge x3 2
        ·linarith only[b,f10,oK,kI,f18_1,c,f24,f4_1,f9,g4_1,o,I]
        ·obtain h|h:=lt_or_ge x5 (-9)
         ·obtain K|K:=lt_or_ge ρ 5
          ·linarith only[b,f10,oK,kI,f19_1,c,f25_1,f4_1,f9,h,K]
          ·obtain L|L:=lt_or_ge x3 3
           ·obtain M|M:=lt_or_ge x4 4
            ·linarith only[f19_1,f24_1,f25_1,f7,h,K,M]
            ·linarith only[b,f10,oK,kI,f18_1,c,f24,f4_1,f9,g4_1,L,M]
           ·obtain N|N:=lt_or_ge x7 (-6)
            ·linarith only[b,f10,f13,oK,kI,f19_1,c,f27_1,f5,f6,f9,N]
            ·linarith only[b,f10,f12,f13,kI,f18_1,f27,f5,f6_1,f7,f9,L,N]
         ·obtain O|O:=lt_or_ge t 1
          ·linarith only[b,f10,f13,kI,f18_1,f24,f25,f5,f6,f9,o,h,O]
          ·obtain P|P:=lt_or_ge x6 1
           ·linarith only[f26_1,O,P]
           ·linarith only[b,f10,f12,kI,f18_1,c,f25,f26,f4_1,f6_1,f9,I,h,P]
     ·linarith only[b,f10,f13,oK,d,f19_1,c,f27_1,f5,f6,f9,g]
   ·obtain Q|Q:=lt_or_ge U 2
    ·obtain R|R:=lt_or_ge x2 3
     ·obtain p|p:=lt_or_ge x5 (-2)
      ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
       ·linarith only[f12,Fk,f19,f25_1,f7,j,p]
       ·linarith only[f11_1,f12,f19_1,f25_1,f7,j,R,p]
      ·linarith only[b,f10,f12,f13,jW,f18_1,f25,f4_1,f5,f9,j,p]
     ·linarith only[f11,kI,Q,R]
    ·obtain q|q:=lt_or_ge x4 2
     ·linarith only[b,f10,f12,f13,f18_1,f24_1,f5,f7,f9,j,Q,q]
     ·obtain d|d|d:=d
      ·linarith only[d,f24,q]
      ·linarith only[b,f10,f13,kI,d,f18_1,c,f27,f4_1,f6_1,f9,g]
      ·linarith only[b,f10,f12,f13,d,f18_1,f24,f27,f4_1,f6_1,f9,j,g,q]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[b,f10,f13,oK,jW,f19,f19_1,f4_1,f9]
  ·linarith only[b,f10,f13,jW,f18_1,f19,c,f4_1,f5,f9]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[b,f10,f13,oK,jW,f19,f19_1,f4_1,f9]
  ·linarith only[b,f10,f13,jW,f18_1,f19,c,f4_1,f5,f9]
lemma iw3{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=288946*((8*a+20*ρ-8*τ))+1688432*(H)-77637*(y)-1888432*(τ)+2410542*(Ce 4 τ)+107903*(i)+426875*(m)-886468*((a%2))+6042284:=by
 have d:=iwT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRm s c b)
 linarith only[d]
lemma iwU(H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ)(hh:ccw H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ):
 0<=1688432*H+2311568*a+107903*i+426875*m-886468*x1+2410542*xC-77637*y+5778920*ρ-4200000*τ+3540920:=by
 obtain⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,g,⟨Fk,f18_1⟩,f19,f,n,b,d,⟨f30,f30_1⟩,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,s,e,_,_,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,⟨g5,g5_1⟩,_,⟨g7,_⟩,_,_,_,⟨g11,g11_1⟩,_⟩:=hh
 by_contra! xc
 have c:0 <=-1688432*H-2311568*a-107903*i-426875*m+886468*x1-2410542*xC+77637*y-5778920*ρ+4200000*τ-3540921:=by clear*-xc;omega
 obtain d|⟨d,h⟩:=d
 ·obtain f|f|f|f:=f
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h1|h1:=lt_or_ge x4 0
    ·obtain n|n:=n
     ·linarith only[f,n]
     ·obtain h2|h2:=lt_or_ge x9 1
      ·linarith only[f12_1,f13,Fk,f,d,f34,f6,h1,h2]
      ·obtain h3|h3:=lt_or_ge x2 2
       ·obtain h4|h4:=lt_or_ge x7 1
        ·linarith only[f12_1,f13,f32_1,f34_1,f6,f8,h1,h2,h4]
        ·linarith only[c,f10,jW,f19_1,f,d,f3,f32,f4_1,f6_1,f9,h3,h4]
       ·obtain h5|h5:=lt_or_ge x4 (-1)
        ·obtain h6|h6:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,Fk,n,f32_1,f6,f8,h5,h6]
         ·linarith only[c,f10,f13,jW,f19_1,f,n,f32,f4_1,f6_1,f9,h6]
        ·obtain h7|h7:=lt_or_ge t 2
         ·linarith only[f13,Fk,f6,g3,h3,h7]
         ·linarith only[c,f10,jW,f19_1,f,f3_1,f4_1,f6_1,f9,g5,h3,h5,h7]
    ·linarith only[c,f10,f12,f13,jW,f19_1,f,f5,f7,f9,h1]
   ·linarith only[f19,f]
  ·obtain C|C:=lt_or_ge x4 1
   ·obtain x|x:=lt_or_ge x6 (-2)
    ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·linarith only[Fk,f19,d,f31_1,f7,x]
     ·obtain wa|wa:=lt_or_ge x7 1
      ·linarith only[f12_1,f19_1,f,d,f31_1,f32_1,f6,wa,C,x]
      ·obtain b|b|b|b:=b
       ·linarith only[f12_1,f19_1,b,d,f31_1,C,x]
       ·obtain xd|xd:=lt_or_ge xC 2
        ·linarith only[kI,f19_1,f,b,f31_1,f32,f6_1,wa,xd,x]
        ·obtain wm|wm:=lt_or_ge τ 6
         ·linarith only[f19_1,f,b,f31_1,f32,f6_1,wa,wm,x]
         ·obtain wn|wn:=lt_or_ge x5 2
          ·linarith only[f30_1,wm,wn]
          ·linarith only[c,f10,f12_1,kI,f18_1,f,b,f30,f4_1,f9,wn,C]
       ·linarith only[f19_1,b,d,f31_1,f7,x]
       ·obtain wo|wo:=lt_or_ge x3 3
        ·linarith only[f11_1,f12_1,f19_1,d,f31_1,wo,C,x]
        ·obtain wp|wp:=lt_or_ge x5 2
         ·linarith only[f11,f30_1,wo,wp]
         ·linarith only[c,f10,f12_1,kI,f18_1,f,b,d,f30,f4_1,wp,C]
    ·obtain P|P:=lt_or_ge t 1
     ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·obtain wq|wq:=lt_or_ge ρ 0
       ·linarith only[Fk,f,f6,f8,P,wq]
       ·linarith only[c,f10,f13,jW,f19,f19_1,f5,f7,f9,wq]
      ·obtain wr|wr:=lt_or_ge x3 2
       ·obtain ws|ws:=lt_or_ge x5 1
        ·linarith only[f19,f30_1,ws]
        ·linarith only[f11_1,f30,wr,ws]
       ·linarith only[f11,f12_1,f13,f31,f6,P,wr,C,x]
     ·obtain z|z:=lt_or_ge x2 1
      ·obtain Q|Q:=lt_or_ge x7 1
       ·linarith only[f32_1,P,Q]
       ·obtain xe|xe:=lt_or_ge x10 0
        ·linarith only[f31,f32,f34,g11_1,Q,xe,x]
        ·obtain wt|wt:=lt_or_ge x8 0
         ·linarith only[f31,f32,f33_1,Q,wt,x]
         ·linarith only[c,f10,jW,f18_1,d,f3,f32,f33,f4_1,f6_1,f9,z,Q,wt]
      ·obtain q|q:=lt_or_ge x7 1
       ·linarith only[f32_1,P,q]
       ·obtain xf|xf:=lt_or_ge x10 0
        ·linarith only[f31,f32,f34,g11_1,q,xf,x]
        ·obtain R|R:=lt_or_ge x8 0
         ·linarith only[f31,f32,f33_1,q,R,x]
         ·obtain l|l:=lt_or_ge a 5
          ·obtain j|j:=lt_or_ge x10 1
           ·obtain A|A:=lt_or_ge x2 2
            ·obtain wu|wu:=lt_or_ge x3 2
             ·obtain wv|wv:=lt_or_ge x5 1
              ·linarith only[Fk,d,f30_1,f32,f34,g11_1,g3,z,q,j,wv]
              ·linarith only[f11_1,f30,wu,wv]
             ·linarith only[c,f10,f11,kI,f18_1,f33,f34,f3_1,f6_1,f9,g11_1,g3_1,R,j,A,wu]
            ·obtain ww|ww:=lt_or_ge x4 0
             ·linarith only[f12_1,Fk,f,f32,f34,f6,g11_1,g3,q,j,A,ww]
             ·obtain S|S:=lt_or_ge τ 4
              ·obtain wx|wx:=lt_or_ge x3 2
               ·linarith only[c,f10,f11_1,jW,f32,f34,f3_1,f4,f6_1,f9,g11_1,g5,q,j,A,ww,wx]
               ·linarith only[f11,S,wx]
              ·obtain b|b|b|b:=b
               ·linarith only[b,g3,A]
               ·obtain wy|wy:=lt_or_ge t 3
                ·linarith only[c,f10,f13,jW,f18_1,f33,f3_1,f9,R,l,A,S,wy]
                ·linarith only[f18_1,b,f6_1,l,wy]
               ·linarith only[b,S]
               ·obtain wz|wz:=lt_or_ge x6 (-1)
                ·linarith only[f31_1,f33,f34,g11_1,R,j,wz]
                ·linarith only[c,f10,f13,jW,f18_1,b,f3_1,g7,l,A,S,wz]
           ·obtain b|b|b|b:=b
            ·linarith only[b,g3,z]
            ·linarith only[c,f10,jW,f18_1,f,b,f34_1,f4_1,f6_1,f9,g11,l,j]
            ·obtain wA|wA:=lt_or_ge x3 2
             ·obtain wB|wB:=lt_or_ge x5 1
              ·linarith only[c,f10,jW,f18_1,f,f32,f3_1,f4_1,f6_1,f9,gdv,z,q,wB]
              ·linarith only[f11_1,f30,wA,wB]
             ·linarith only[f11,b,wA]
            ·obtain o|o:=lt_or_ge x2 2
             ·obtain e|e|e|e|e|e|e|e|e:=e
              ·linarith only[f12_1,f18_1,f31,e,g3_1,o,C,x]
              ·obtain wC|wC:=lt_or_ge x3 2
               ·obtain wD|wD:=lt_or_ge x5 1
                ·linarith only[c,f10,jW,f18_1,f,b,f32,f3_1,f6_1,g3_1,gdv,z,q,wD]
                ·linarith only[f11_1,f30,wC,wD]
               ·linarith only[f11,e,wC]
              ·linarith only[e,g3_1,o]
              ·linarith only[c,f10,jW,f18_1,b,d,f31,f34_1,e,f6_1,g11,g2,z,j,x]
              ·linarith only[c,f10,jW,kI,f18_1,b,f34_1,e,f3_1,f6_1,g11,g3_1,j,o]
              ·linarith only[c,f10,jW,f18_1,f,b,d,e,f3_1,g3_1,o]
              ·linarith only[c,f10,jW,kI,f18_1,b,d,e,f3_1,g3_1]
              ·obtain wE|wE:=lt_or_ge x9 1
               ·linarith only[f18_1,e,f6_1,g11,g3_1,j,o,wE]
               ·obtain wF|wF:=lt_or_ge x6 0
                ·linarith only[f18_1,f31_1,f34_1,e,f6_1,g3_1,o,wE,wF]
                ·linarith only[c,f10,jW,f18_1,f,b,f31,f34_1,f3_1,f6_1,g11,g3_1,j,o,wF]
              ·linarith only[c,jW,kI,f18_1,b,d,f34_1,e,f3_1,f6_1,g11,g3_1,j,o]
             ·obtain wb|wb:=lt_or_ge H 3
              ·obtain wG|wG:=lt_or_ge x9 1
               ·linarith only[f18_1,f6_1,g11,l,j,wb,wG]
               ·linarith only[c,f10,jW,f18_1,f,b,f34_1,f3_1,f6_1,g11,l,j,o,wG]
              ·obtain wH|wH:=lt_or_ge ρ 0
               ·linarith only[c,f10,jW,f18_1,b,d,f3_1,l,o,wb,wH]
               ·linarith only[c,f10,kI,f18_1,b,f31,f3_1,f4,o,wb,wH,x]
          ·obtain wI|wI:=lt_or_ge t 3
           ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
            ·linarith only[c,f10,f13,jW,f19,f19_1,f,f3_1,f9,g3_1,l]
            ·linarith only[f13,f19_1,f6,l,wI]
           ·obtain T|T:=lt_or_ge x4 0
            ·linarith only[c,f10,f12_1,jW,kI,f18_1,f,d,f4_1,f9,T]
            ·obtain D|D:=lt_or_ge x7 2
             ·linarith only[f32_1,wI,D]
             ·obtain b|b|b|b:=b
              ·linarith only[b,l]
              ·linarith only[c,f10,kI,f18_1,f,b,f32,f4_1,f6_1,f9,g5,T,D]
              ·linarith only[c,f10,jW,f18_1,b,f32,f4_1,f6_1,f9,g5,l,T,D]
              ·obtain wJ|wJ:=lt_or_ge x3 3
               ·linarith only[c,f10,f11_1,jW,f18_1,b,f32,f4_1,f6_1,g5,l,T,D,wJ]
               ·linarith only[c,f10,f11,kI,f18_1,f,b,f31,f32,f4_1,f6_1,D,wJ,x]
   ·obtain U|U:=lt_or_ge x6 (-4)
    ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·linarith only[Fk,f19,d,f31_1,f7,U]
     ·obtain V|V:=lt_or_ge x8 (-2)
      ·obtain g|g|g:=g
       ·linarith only[f13,g,f19_1,d,f33_1,f6,f7,V]
       ·obtain wK|wK:=lt_or_ge x3 5
        ·linarith only[f11_1,g,wK]
        ·obtain wc|wc:=lt_or_ge x5 3
         ·linarith only[f11,f30_1,wK,wc]
         ·obtain W|W:=lt_or_ge x8 (-4)
          ·obtain wL|wL:=lt_or_ge x3 7
           ·linarith only[f11_1,f13,f19_1,d,f33_1,f6,f7,W,wL]
           ·obtain wM|wM:=lt_or_ge x5 4
            ·linarith only[f11,f30_1,wL,wM]
            ·obtain wN|wN:=lt_or_ge x11 2
             ·linarith only[kI,f30,gC,wM,wN]
             ·linarith only[c,f10,f13,kI,f18_1,f,d,f5,f9,gC_1,wN]
          ·obtain xg|xg:=lt_or_ge x10 (-2)
           ·linarith only[f13,f19_1,f33,f34,f6,f7,g11_1,W,xg]
           ·obtain wO|wO:=lt_or_ge x4 2
            ·linarith only[c,f10,kI,f18_1,f,d,f30,f4_1,f9,g5_1,wc,wO]
            ·obtain wd|wd:=lt_or_ge x6 (-8)
             ·obtain wP|wP:=lt_or_ge x3 7
              ·linarith only[c,f10,f11_1,kI,f19_1,d,f31_1,f33,f5,f6_1,f9,W,wd,wP]
              ·linarith only[c,f10,f11,f13,kI,f18_1,f,f33,f4_1,f6_1,f9,W,wP]
             ·obtain wQ|wQ:=lt_or_ge t 2
              ·linarith only[c,f10,f13,kI,f18_1,f30,f31,f4_1,f6,f9,wc,wd,wQ]
              ·linarith only[c,f10,f12,f13,kI,f18_1,f31,f4_1,f6_1,f9,wO,wd,wQ]
       ·linarith only[c,f10,f13,g,f19_1,f,d,f33_1,f5,f6,f9,V]
      ·obtain g|g|g:=g
       ·obtain wR|wR:=lt_or_ge x3 4
        ·linarith only[f11_1,f19_1,d,f31_1,f7,U,wR]
        ·linarith only[f11,g,wR]
       ·obtain wS|wS:=lt_or_ge x3 5
        ·linarith only[f11_1,g,wS]
        ·linarith only[c,f10,f11,f13,kI,f18_1,f,f33,f4_1,f6_1,f9,V,wS]
       ·linarith only[c,f10,f12,g,f18_1,f,f31_1,f33,f4_1,f6_1,f9,U,V,C]
    ·obtain wT|wT:=lt_or_ge xC 2
     ·obtain we|we:=lt_or_ge x3 3
      ·obtain F|F:=lt_or_ge x6 (-2)
       ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[Fk,f19,d,f31_1,f7,F]
        ·linarith only[f11_1,f12,f19_1,f31_1,f7,we,F,C]
       ·obtain wU|wU:=lt_or_ge t 1
        ·obtain wV|wV:=lt_or_ge τ 4
         ·linarith only[c,f10,f12,f13,jW,f18_1,f5,f7,f9,wV,C]
         ·linarith only[c,f10,f13,jW,f18_1,f31,f5,f6,f9,F,wU,wV]
        ·obtain wW|wW:=lt_or_ge x7 1
         ·linarith only[f32_1,wU,wW]
         ·linarith only[c,f10,f11_1,f12,jW,f18_1,f31,f32,f4_1,f6_1,f9,we,F,wW,C]
      ·linarith only[f11,kI,wT,we]
     ·obtain wX|wX:=lt_or_ge x5 2
      ·linarith only[c,f10,f12,f13,f18_1,f30_1,f5,f7,f9,wT,wX,C]
      ·linarith only[c,f10,f12,f13,kI,f18_1,f30,f31,f4_1,f9,U,wX,C]
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain wY|wY:=lt_or_ge x4 0
    ·obtain wZ|wZ:=lt_or_ge x9 1
     ·linarith only[f12_1,f13,Fk,f19,d,f34,f6,wY,wZ]
     ·obtain n|n:=n
      ·linarith only[f19,n]
      ·obtain wf|wf:=lt_or_ge x8 1
       ·linarith only[f33_1,f34_1,wZ,wf]
       ·obtain w0|w0:=lt_or_ge x4 (-1)
        ·obtain w1|w1:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,Fk,n,f32_1,f6,f8,w0,w1]
         ·linarith only[c,f10,f13,jW,f19,f19_1,n,f32,f4_1,f6_1,f9,w1]
        ·obtain w2|w2:=lt_or_ge x2 2
         ·linarith only[c,f10,jW,f19_1,f,f3,f33,f4_1,f6_1,f8,f9,wf,w2]
         ·linarith only[c,f10,f13,jW,f19,f19_1,f33,f3_1,f6_1,f9,g5,wf,w0,w2]
    ·linarith only[c,f10,f12,f13,jW,f19,f19_1,f5,f7,f9,wY]
   ·obtain w3|w3:=lt_or_ge x3 1
    ·linarith only[f11_1,f19,w3]
    ·linarith only[c,f10,f11,f13,jW,f18_1,f,f4_1,f5,f9,w3]
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain w4|w4:=lt_or_ge x4 0
    ·obtain w5|w5:=lt_or_ge x8 1
     ·linarith only[f12_1,f13,Fk,f19,d,f33_1,f6,w4,w5]
     ·linarith only[c,f10,f13,jW,f19_1,f,f33,f4_1,f6_1,f8,f9,w5]
    ·linarith only[c,f10,f12,f13,jW,f19,f19_1,f5,f7,f9,w4]
   ·linarith only[c,f10,f13,jW,f18_1,f19,f,f4_1,f5,f9]
 ·obtain w|w:=lt_or_ge x7 1
  ·linarith only[Fk,d,f32_1,f6,f7,w]
  ·obtain p|p:=lt_or_ge x4 1
   ·obtain k|k:=lt_or_ge x6 (-2)
    ·obtain xh|xh:=lt_or_ge xC 1
     ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[oK,Fk,f19,f31_1,f7,k]
      ·linarith only[f12_1,oK,kI,f19_1,f31_1,p,k,xh]
     ·obtain b|b|b|b:=b
      ·obtain w6|w6:=lt_or_ge τ 5
       ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[oK,Fk,f19,f31_1,f7,k]
        ·linarith only[f12_1,oK,f19_1,f31_1,p,k,w6]
       ·linarith only[f12_1,oK,b,p,w6]
      ·linarith only[b,d,f7]
      ·linarith only[oK,Fk,b,f31_1,f7,k]
      ·obtain w7|w7:=lt_or_ge x3 3
       ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[oK,Fk,f19,f31_1,f7,k]
        ·linarith only[f11_1,f12_1,oK,f19_1,f31_1,p,k,w7]
       ·obtain w8|w8:=lt_or_ge x5 2
        ·linarith only[f11,f30_1,w7,w8]
        ·linarith only[c,f10,f12_1,oK,kI,f18_1,b,d,f30,f4_1,p,w8]
    ·obtain xi|xi:=lt_or_ge x10 0
     ·linarith only[f31,f32,f34,g11_1,w,k,xi]
     ·obtain r|r:=lt_or_ge x8 0
      ·linarith only[f31,f32,f33_1,w,k,r]
      ·obtain b|b|b|b:=b
       ·obtain w9|w9:=lt_or_ge x10 1
        ·obtain xj|xj:=lt_or_ge x4 0
         ·linarith only[f12_1,oK,b,h,xj]
         ·obtain xa|xa:=lt_or_ge x5 1
          ·linarith only[h,f30_1,xa]
          ·linarith only[f12_1,f18_1,b,f30,f33,f34,g11_1,p,r,w9,xa]
        ·linarith only[c,f10,oK,jW,f18_1,b,f31,f34_1,f5,f6_1,f9,g11,k,w9]
       ·linarith only[b,d,f7]
       ·obtain wg|wg:=lt_or_ge x2 1
        ·obtain xk|xk:=lt_or_ge x4 0
         ·linarith only[f12_1,oK,h,g3_1,wg,xk]
         ·obtain xl|xl:=lt_or_ge x10 1
          ·obtain xb|xb:=lt_or_ge x5 1
           ·linarith only[h,f30_1,xb]
           ·linarith only[b,f30,xb]
          ·linarith only[c,f10,oK,jW,f18_1,b,f34_1,f4_1,f6_1,f9,g11,g3_1,wg,xl]
        ·linarith only[c,f10,oK,jW,f18_1,b,d,f3_1,f4,f9,wg]
       ·obtain e|e|e|e|e|e|e|e|e:=e
        ·linarith only[c,f10,oK,kI,f18_1,b,d,f31,e,f4_1,k]
        ·obtain wh|wh:=lt_or_ge x2 1
         ·obtain xm|xm:=lt_or_ge x4 0
          ·linarith only[f12_1,oK,h,g3_1,wh,xm]
          ·obtain wi|wi:=lt_or_ge x10 1
           ·obtain E|E:=lt_or_ge x5 1
            ·linarith only[h,f30_1,E]
            ·linarith only[f30,e,E]
           ·linarith only[c,f10,oK,jW,f18_1,b,f34_1,e,f4_1,f6_1,g11,g3_1,wi,wh]
         ·linarith only[c,f10,oK,jW,f18_1,b,d,e,f3_1,f4,wh]
        ·linarith only[c,f10,oK,jW,kI,f18_1,b,d,e,f4_1]
        ·obtain u|u:=lt_or_ge x2 1
         ·obtain G|G:=lt_or_ge x10 1
          ·obtain wj|wj:=lt_or_ge x4 0
           ·linarith only[f12_1,oK,h,g3_1,u,wj]
           ·obtain I|I:=lt_or_ge x5 1
            ·linarith only[h,f30_1,I]
            ·linarith only[f12_1,f18_1,f30,f33,f34,g11_1,g3_1,u,G,I,p,r]
          ·linarith only[c,f10,oK,jW,f18_1,b,f31,f34_1,f4_1,f6_1,g11,g3_1,u,G,k]
         ·linarith only[c,f10,oK,jW,f18_1,b,d,f33,e,f3_1,f6_1,u,r]
        ·linarith only[c,f10,jW,kI,f18_1,b,d,f33,e,f4_1,f6_1,r]
        ·linarith only[c,f10,oK,jW,kI,f18_1,b,d,e,f4_1]
        ·linarith only[c,f10,oK,jW,kI,f18_1,b,e,f4_1]
        ·obtain v|v:=lt_or_ge x2 1
         ·obtain wk|wk:=lt_or_ge x10 1
          ·obtain wl|wl:=lt_or_ge x4 0
           ·linarith only[f12_1,oK,h,g3_1,v,wl]
           ·obtain J|J:=lt_or_ge x5 1
            ·linarith only[h,f30_1,J]
            ·linarith only[f12_1,f18_1,f30,f33,e,f6_1,g3_1,v,J,p,r]
          ·linarith only[c,f10,jW,f18_1,b,h,f34_1,e,f4_1,f6_1,g11,g3_1,v,wk]
         ·linarith only[c,f10,oK,jW,f18_1,b,d,f33,e,f6_1,g2,v,r]
        ·linarith only[c,oK,jW,f18_1,b,d,f31,f33,e,f4_1,f6_1,k,r]
   ·obtain B|B:=lt_or_ge x3 4
    ·obtain K|K:=lt_or_ge x5 2
     ·linarith only[c,f10,f12,jW,f18_1,d,f30_1,f32,f5,f6_1,f9,K,w,p]
     ·linarith only[f11_1,f30,B,K]
    ·obtain g|g|g:=g
     ·linarith only[f11,g,B]
     ·obtain s|s|s|⟨s,xn⟩:=s
      ·obtain L|L:=lt_or_ge x3 5
       ·linarith only[f11_1,g,L]
       ·obtain M|M:=lt_or_ge x5 3
        ·linarith only[f11,f30_1,L,M]
        ·linarith only[c,f10,kI,f18_1,d,f30,f32,s,f5,f6_1,f9,M,w]
      ·linarith only[g,s]
      ·linarith only[c,f10,oK,kI,g,f18_1,d,f34_1,s,f4_1,f6_1,f9]
      ·obtain N|N:=lt_or_ge x3 5
       ·linarith only[f11_1,g,N]
       ·obtain O|O:=lt_or_ge x5 3
        ·linarith only[f11,f30_1,N,O]
        ·linarith only[c,f10,oK,kI,f18_1,d,f30,f32,f5,f6_1,f9,O,w]
     ·linarith only[c,f10,f11,oK,g,f18_1,d,f32,f5,f6_1,f9,B,w]
lemma iw4{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=288946*((8*a+20*ρ-8*τ))+1688432*(H)-77637*(y)-1888432*(τ)+2410542*(Ce 4 τ)+107903*(i)+426875*(m)-886468*((a%2))+3540920:=by
 have d:=iwU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRn s c b)
 linarith only[d]
lemma iwV(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ)(hh:ccx H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ):
 0<=1688432*H+2311568*a+107903*i+426875*m-886468*x1-728414*xA+2410542*xC-77637*y+5778920*ρ-4200000*τ:=by
 obtain⟨_,_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,e,⟨Fk,f18_1⟩,f19,c,d,f25,f26,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f36,f36_1⟩,⟨f37,f37_1⟩,_,_,f112,_,_,_,_,_,_,⟨g2,g2_1⟩,_,⟨_,g4_1⟩,_,_,_,_,_,⟨_,g10_1⟩⟩:=hh
 by_contra! R
 have b:0 <=-1688432*H-2311568*a-107903*i-426875*m+886468*x1+728414*xA-2410542*xC+77637*y-5778920*ρ+4200000*τ-1:=by clear*-R;omega
 obtain c|c|c|c:=c
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|d:=d
   ·linarith only[c,d]
   ·obtain U|U:=lt_or_ge t 1
    ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[b,f10,f13,jW,f19_1,c,d,f25,f25_1,f5,f9]
     ·linarith only[f13,Fk,f25,f6,U]
    ·obtain V|V:=lt_or_ge x6 1
     ·linarith only[f36_1,U,V]
     ·obtain W|W:=lt_or_ge x9 2
      ·linarith only[b,f10,jW,f19_1,c,d,f26,f36,f4_1,f6_1,f9,g2_1,V,W]
      ·obtain F|F:=lt_or_ge t 3
       ·linarith only[b,f10,f13,jW,Fk,c,d,f26,f6,f9,g2,W,F]
       ·linarith only[b,f10,f13,jW,f19_1,c,d,f26,f4_1,f6_1,f9,F]
  ·linarith only[f19,c]
 ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
  ·obtain h5|h5:=lt_or_ge t 1
   ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[b,f10,f13,jW,f19,f19_1,c,f25_1,f5,f7,f9]
    ·linarith only[f13,f19_1,f6,f7,h5]
   ·obtain Q|Q:=lt_or_ge x6 1
    ·linarith only[f36_1,h5,Q]
    ·obtain T|T:=lt_or_ge ρ 2
     ·linarith only[b,f10,oK,jW,f18_1,f25,f25_1,f36,f5,f6_1,f9,Q,T]
     ·obtain h8|h8:=lt_or_ge x2 3
      ·obtain h9|h9:=lt_or_ge x5 (-2)
       ·linarith only[b,f10,f11_1,jW,f25_1,f35_1,f36,f5,f6_1,f7,f9,Q,T,h8,h9]
       ·linarith only[b,f10,jW,f18_1,f25,f25_1,f35,f36,f5,f6_1,f9,Q,T,h9]
      ·obtain n|n:=lt_or_ge x4 2
       ·linarith only[f11,f34_1,n,h8]
       ·obtain e|e|e:=e
        ·linarith only[e,f34,n]
        ·linarith only[b,f10,oK,kI,e,f18_1,f25,f25_1,f36,f5,f6_1,f9,Q]
        ·linarith only[b,f10,oK,e,f18_1,f25,f25_1,f34,f36,f5,f6_1,f9,n,Q]
  ·obtain f|f:=lt_or_ge x6 1
   ·linarith only[f13,Fk,f25,f36_1,f6,f]
   ·obtain h|h:=lt_or_ge x3 1
    ·obtain o|o:=lt_or_ge x7 0
     ·linarith only[f12_1,oK,Fk,c,f37_1,f6,h,o]
     ·obtain g|g:=lt_or_ge a 4
      ·obtain p|p:=lt_or_ge τ 4
       ·obtain r|r:=lt_or_ge x2 2
        ·obtain s|s:=lt_or_ge x4 1
         ·linarith only[b,f10,jW,f18_1,c,f25,f26,f34_1,f36,f4_1,f6_1,f9,f,s]
         ·linarith only[f11_1,f34,r,s]
        ·linarith only[f11,p,r]
       ·obtain u|u:=lt_or_ge x5 (-1)
        ·obtain v|v:=lt_or_ge ρ 1
         ·linarith only[oK,g,p,v]
         ·linarith only[b,f10,kI,f18_1,f26,f35_1,f37,f4_1,f6_1,f9,o,g,u,v]
        ·linarith only[f12_1,f18_1,f35,h,g,p,u]
      ·obtain w|w:=lt_or_ge x9 2
       ·linarith only[g10_1,g,w]
       ·obtain x|x:=lt_or_ge t 3
        ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
         ·linarith only[b,f10,f13,jW,f19,f19_1,c,f26,f9,g2,g,w]
         ·linarith only[f13,f19_1,f6,g,x]
        ·obtain j|j:=lt_or_ge x6 2
         ·linarith only[f36_1,x,j]
         ·obtain z|z:=lt_or_ge x7 1
          ·obtain A|A:=lt_or_ge x2 3
           ·linarith only[f11_1,Fk,c,f36,f37_1,f6,g,j,z,A]
           ·linarith only[b,f10,f11,f12_1,kI,f18_1,c,f26,f37,f4_1,f6_1,f9,h,o,A]
          ·obtain B|B:=lt_or_ge H 1
           ·linarith only[b,f10,jW,kI,f18_1,c,f26,f36,f4_1,f6_1,f9,j,B]
           ·obtain C|C:=lt_or_ge a 7
            ·linarith only[b,f10,jW,f18_1,c,f26,f36,f37,f4_1,f6_1,f9,j,z,C]
            ·linarith only[b,f10,jW,kI,f18_1,c,f26,f4_1,f9,B,C]
    ·obtain k|k:=lt_or_ge x4 2
     ·obtain D|D:=lt_or_ge x7 0
      ·linarith only[f12,Fk,f25,f34_1,f36,f37_1,f,h,k,D]
      ·linarith only[b,f10,f12,jW,f18_1,f26,f34_1,f36,f37,f4_1,f6_1,f9,f,h,k,D]
     ·obtain e|e|e:=e
      ·linarith only[e,f34,k]
      ·obtain E|E:=lt_or_ge x2 5
       ·linarith only[f11_1,e,E]
       ·obtain l|l:=lt_or_ge x4 3
        ·linarith only[f11,f34_1,E,l]
        ·obtain q|q:=lt_or_ge ρ 5
         ·obtain S|S:=lt_or_ge x3 2
          ·linarith only[b,f10,oK,kI,f18_1,c,f26,f34,f4_1,f9,g4_1,l,S]
          ·obtain G|G:=lt_or_ge x5 (-8)
           ·linarith only[b,f10,oK,kI,c,f26,f34,f35_1,f4_1,f9,l,q,G]
           ·linarith only[b,f10,kI,f18_1,c,f26,f34,f35,f4_1,f9,l,q,G]
         ·obtain I|I:=lt_or_ge x3 3
          ·obtain J|J:=lt_or_ge x7 (-4)
           ·linarith only[f12_1,oK,Fk,c,f37_1,f6,I,J]
           ·linarith only[b,f10,f13,kI,f18_1,f26,f36,f37,f4_1,f6_1,f9,f,q,J]
          ·linarith only[b,f10,f12,kI,f18_1,c,f25,f26,f36,f4_1,f6_1,f9,f,I]
      ·linarith only[b,f10,e,f18_1,c,f25,f26,f34,f36,f4_1,f6_1,f9,f,k]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|d:=d
   ·linarith only[f19,d]
   ·obtain K|K:=lt_or_ge t 1
    ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[b,f10,f13,jW,f19,f19_1,d,f25,f25_1,f5,f9]
     ·linarith only[f13,Fk,f25,f6,K]
    ·obtain L|L:=lt_or_ge x6 1
     ·linarith only[f36_1,K,L]
     ·obtain M|M:=lt_or_ge x9 2
      ·linarith only[b,f10,jW,f19,f19_1,d,f26,f36,f4_1,f6_1,f9,g2_1,L,M]
      ·obtain N|N:=lt_or_ge t 3
       ·linarith only[b,f10,f13,jW,Fk,f19,d,f26,f6,f9,g2,M,N]
       ·linarith only[b,f10,f13,jW,f19,f19_1,d,f26,f4_1,f6_1,f9,N]
  ·linarith only[b,f10,f13,jW,f18_1,f19,c,f26,f4_1,f5,f9]
 ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain d|d:=d
   ·linarith only[f19,d]
   ·obtain O|O:=lt_or_ge t 1
    ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[b,f10,f13,jW,f19,f19_1,d,f25,f25_1,f5,f9]
     ·linarith only[f13,Fk,f25,f6,O]
    ·obtain P|P:=lt_or_ge x6 1
     ·linarith only[f36_1,O,P]
     ·linarith only[b,f10,f112,f13,jW,f19_1,c,f26,f36,f4_1,f6_1,f9,P]
  ·linarith only[b,f10,f13,jW,f18_1,f19,c,f26,f4_1,f5,f9]
lemma iw5{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=288946*((8*a+20*ρ-8*τ))+1688432*(H)-77637*(y)-1888432*(τ)+2410542*(Ce 4 τ)+107903*(i)+426875*(m)-886468*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have d:=iwV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRo s c b)
 linarith only[d]
lemma iwW(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 g y ρ τ φ:ℤ)(h:ccy H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 g y ρ τ φ):
 0<=1688432*H+2311568*a+107903*i+426875*m-886468*x1+2410542*g-77637*y+5778920*ρ-4200000*τ-393693:=by
 obtain⟨_,_,_,_,_,⟨f6,f6_1⟩,_,f9,f10,_,f13,oK,jW,kI,_,⟨Fk,f18_1⟩,_,⟨f21,f21_1⟩,_,_,⟨f25,f25_1⟩,⟨f26,f26_1⟩,_,_,_,_,_,_,_,_,⟨g2,_⟩,_,_,_,_,_,_,⟨_,g9_1⟩⟩:=h
 by_contra! c
 have b:0 <=-1688432*H-2311568*a-107903*i-426875*m+886468*x1-2410542*g+77637*y-5778920*ρ+4200000*τ+393692:=by clear*-c;omega
 obtain d|d:=lt_or_ge x5 1
 ·linarith only[f13,Fk,f21,f25_1,f6,d]
 ·obtain e|e:=lt_or_ge x6 0
  ·obtain f|f:=lt_or_ge ρ 3
   ·linarith only[oK,Fk,f21_1,f25,f26_1,d,e,f]
   ·linarith only[b,f10,oK,kI,f18_1,f21_1,f25,f6_1,f9,g2,g9_1,d,f]
  ·linarith only[b,f10,oK,jW,f18_1,f21_1,f25,f26,f6_1,f9,g2,g9_1,d,e]
lemma iw6{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
 0<=288946*((8*a+20*ρ-8*τ))+1688432*(H)-77637*(y)-1888432*(τ)+2410542*(Ce 4 τ)+107903*(i)+426875*(m)-886468*((a%2))-393693:=by
 have d:=iwW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRp s c b)
 linarith only[d]
lemma iwX(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 v y ρ τ φ:ℤ)(hh:ccz H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 v y ρ τ φ)(b:((0 <= -τ+3)\/(0<=τ-5)\/(0 <=-a+3)\/(0<=a-5)\/(0 <= -ρ-1)\/(0<=ρ-1)\/(0 <=-H+3)\/(0<=H-5))):
 0<=1688432*H+2311568*a+107903*i+426875*m-886468*x1+2410542*v-77637*y+5778920*ρ-4200000*τ:=by
 obtain⟨_,_,_,_,⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,k,⟨Fk,f18_1⟩,c,_,_,e,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f111,_⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,_,⟨g3,g3_1⟩,_,_,_,_,_,_,⟨g10,_⟩⟩:=hh
 by_contra! wf
 have d:0 <=-1688432*H-2311568*a-107903*i-426875*m+886468*x1-2410542*v+77637*y-5778920*ρ+4200000*τ-1:=by clear*-wf;omega
 obtain e|e|e:=e
 ·obtain w|w:=lt_or_ge x8 (-1)
  ·obtain h2|h2:=lt_or_ge x3 3
   ·linarith only[f11_1,f13,oK,Fk,f35_1,f6,f7,w,h2]
   ·obtain h3|h3:=lt_or_ge x5 2
    ·linarith only[f11,f32_1,h2,h3]
    ·obtain k|k|k:=k
     ·linarith only[k,f32,h3]
     ·obtain h4|h4:=lt_or_ge x3 5
      ·linarith only[f11_1,k,h4]
      ·obtain h5|h5:=lt_or_ge x5 3
       ·linarith only[f11,f32_1,h4,h5]
       ·obtain h6|h6:=lt_or_ge x4 3
        ·obtain h7|h7:=lt_or_ge x6 (-9)
         ·obtain h8|h8:=lt_or_ge v 9
          ·linarith only[oK,kI,Fk,f33_1,f7,h7,h8]
          ·obtain h9|h9:=lt_or_ge x3 7
           ·linarith only[f11_1,oK,Fk,f33_1,f7,h7,h9]
           ·obtain x|x:=lt_or_ge x5 4
            ·linarith only[f11,f32_1,x,h9]
            ·linarith only[d,f10,f12_1,oK,kI,Fk,e,f32,f4_1,f9,x,h6]
         ·obtain c|c:=c
          ·linarith only[k,c]
          ·obtain o|o:=lt_or_ge a 2
           ·obtain z|z:=lt_or_ge t 1
            ·linarith only[f12_1,f13,f32,f33,f6,z,h5,h6,h7]
            ·linarith only[d,f10,kI,c,f32,f33,f5,f6_1,f9,o,z,h5,h7]
           ·obtain A|A:=lt_or_ge x2 1
            ·linarith only[g3_1,o,A]
            ·obtain B|B:=lt_or_ge x7 1
             ·linarith only[f13,Fk,f34_1,f6,o,B]
             ·obtain C|C:=lt_or_ge x6 (-8)
              ·linarith only[d,f10,kI,Fk,e,f33_1,f34,f3_1,f4,f6_1,f9,A,B,C]
              ·linarith only[d,f10,f13,kI,c,e,f32,f33,f4_1,f9,C,h5]
        ·obtain D|D:=lt_or_ge x3 8
         ·obtain c|c:=c
          ·linarith only[k,c]
          ·obtain E|E:=lt_or_ge x5 4
           ·linarith only[d,f10,f12,f13,kI,c,f4,f5,f9,gdv,E,h6]
           ·linarith only[f11_1,f32,D,E]
         ·obtain G|G:=lt_or_ge x9 2
          ·linarith only[f11,kI,gC,D,G]
          ·linarith only[d,f10,f13,kI,Fk,e,f5,f7,f9,gC_1,G]
     ·linarith only[d,f10,f13,k,Fk,e,f32,f5,f7,f9,h3]
  ·obtain c|c:=c
   ·linarith only[d,f10,f13,jW,Fk,c,e,f5,f7,f9]
   ·obtain g|g:=lt_or_ge x6 (-2)
    ·obtain l|l:=lt_or_ge x2 1
     ·obtain I|I:=lt_or_ge x4 1
      ·linarith only[f12_1,oK,Fk,f33_1,g3_1,g,l,I]
      ·linarith only[d,f10,f12,kI,c,f33_1,f35,f4_1,f6_1,f9,g3_1,w,g,l,I]
     ·obtain n|n:=lt_or_ge x4 1
      ·obtain wg|wg:=lt_or_ge v 1
       ·linarith only[oK,kI,Fk,f33_1,g3,g,l,wg]
       ·obtain J|J:=lt_or_ge x3 3
        ·linarith only[f11_1,oK,Fk,f33_1,g3,g,l,J]
        ·obtain K|K:=lt_or_ge x5 2
         ·linarith only[f11,f32_1,J,K]
         ·linarith only[d,f10,f12_1,kI,Fk,e,f32,f35,f4_1,f6_1,f9,w,n,K]
      ·obtain L|L:=lt_or_ge x2 2
       ·obtain M|M:=lt_or_ge v 2
        ·linarith only[d,f10,f12,kI,c,f33_1,f35,f3_1,f6_1,f9,w,g,l,n,M]
        ·linarith only[d,f10,f12,c,f33_1,f35,f3_1,f6_1,f9,g3_1,w,g,n,L,M]
       ·linarith only[d,f10,f12,f13,kI,c,f35,f3_1,f4,f6_1,f9,w,n,L]
    ·obtain h|h:=lt_or_ge x3 2
     ·obtain N|N:=lt_or_ge x5 1
      ·linarith only[d,f10,f13,oK,jW,Fk,e,f5,f9,gdv,N]
      ·linarith only[f11_1,f32,h,N]
     ·obtain p|p:=lt_or_ge x4 1
      ·obtain O|O:=lt_or_ge t 2
       ·linarith only[f11,f12_1,f13,f33,f6,g,h,p,O]
       ·obtain j|j:=lt_or_ge x8 0
        ·linarith only[f33,f35_1,g,O,j]
        ·obtain P|P:=lt_or_ge t 3
         ·linarith only[f11,f12_1,f13,f35,f6,h,p,j,P]
         ·obtain f|f:=lt_or_ge x6 (-1)
          ·obtain b|b|b|b|b|b|b|b:=b
           ·linarith only[f11,b,h]
           ·obtain Q|Q:=lt_or_ge x3 3
            ·linarith only[f11_1,b,Q]
            ·linarith only[d,f10,f11,kI,c,e,f33_1,f35,f4_1,f6_1,f9,j,f,Q]
           ·linarith only[d,f10,f11,kI,c,f33,f35,f4_1,f6_1,f9,b,g,h,j]
           ·obtain q|q:=lt_or_ge x4 0
            ·linarith only[d,f10,f12_1,oK,kI,Fk,e,f33_1,f4_1,f9,f,q]
            ·obtain wh|wh:=lt_or_ge v 1
             ·linarith only[f12,kI,Fk,f33_1,b,f,q,wh]
             ·obtain R|R:=lt_or_ge x3 3
              ·linarith only[f11_1,f12,Fk,f33_1,b,f,q,R]
              ·linarith only[d,f10,f11,kI,c,e,f33_1,f35,f4_1,f6_1,f9,j,f,R]
           ·linarith only[d,f10,oK,kI,Fk,e,f33_1,f4_1,f9,b,f]
           ·linarith only[d,f10,f13,kI,c,f33_1,f35,f4_1,f6_1,f9,b,j,f]
           ·obtain wi|wi:=lt_or_ge x4 0
            ·linarith only[f12_1,Fk,e,f33_1,b,f,wi]
            ·obtain wj|wj:=lt_or_ge v 1
             ·linarith only[kI,Fk,e,f33_1,f35,f6_1,b,j,f,wj]
             ·obtain S|S:=lt_or_ge x3 3
              ·linarith only[f11_1,Fk,e,f33_1,f35,f6_1,b,j,f,S]
              ·linarith only[d,f10,f11,kI,c,e,f33_1,f35,f4_1,f6_1,f9,j,f,S]
           ·linarith only[d,f10,f11,oK,kI,c,f4_1,f9,b,h]
          ·obtain r|r:=lt_or_ge x7 2
           ·linarith only[f34_1,P,r]
           ·obtain T|T:=lt_or_ge x2 3
            ·linarith only[d,f10,f11,kI,c,f33,f34,f4_1,f6_1,f9,g3_1,h,f,r,T]
            ·linarith only[d,f10,f11,kI,Fk,e,f34,f3_1,f4_1,f6_1,f9,h,r,T]
      ·obtain U|U:=lt_or_ge x2 1
       ·linarith only[d,f10,f11,f13,kI,c,f33,f4_1,f9,g3_1,g,h,U]
       ·obtain V|V:=lt_or_ge x7 1
        ·linarith only[f13,Fk,f34_1,f6,g3,U,V]
        ·linarith only[d,f10,f12,f13,kI,c,f33,f34,f4_1,f6_1,f9,g,p,V]
 ·obtain c|c:=c
  ·obtain s|s:=lt_or_ge x7 1
   ·linarith only[d,f10,f111,f13,oK,jW,Fk,c,f34_1,f5,f9,s]
   ·obtain u|u:=lt_or_ge x4 0
    ·obtain W|W:=lt_or_ge x6 2
     ·linarith only[f12_1,Fk,e,f33_1,f34,f6_1,f8,s,u,W]
     ·obtain F|F:=lt_or_ge x7 2
      ·linarith only[f12_1,f13,f33,f34_1,f6,f8,u,W,F]
      ·linarith only[d,f10,f13,jW,f18_1,e,f34,f4_1,f6_1,f8,f9,F]
    ·linarith only[d,f10,f12,jW,f18_1,c,f34,f4_1,f5,f6_1,f9,s,u]
  ·obtain wa|wa:=lt_or_ge t 1
   ·linarith only[d,f10,f13,oK,jW,Fk,e,f5,f6,f9,wa]
   ·obtain wb|wb:=lt_or_ge x2 1
    ·linarith only[d,f10,jW,c,e,f4_1,f6_1,f8,f9,g3_1,wa,wb]
    ·obtain wc|wc:=lt_or_ge t 2
     ·linarith only[d,f10,f13,jW,c,e,f3_1,f6,f9,g10,gC,wb,wc]
     ·linarith only[d,f10,f13,jW,c,e,f4_1,f6_1,f8,f9,wc]
 ·obtain c|c:=c
  ·obtain wd|wd:=lt_or_ge x7 1
   ·linarith only[d,f10,f111,f13,oK,jW,Fk,c,f34_1,f5,f9,wd]
   ·linarith only[d,f10,f13,jW,f18_1,e,f34,f4_1,f6_1,f8,f9,wd]
  ·obtain we|we:=lt_or_ge t 1
   ·linarith only[d,f10,f13,oK,jW,e,f5,f6,f9,g10,gC,we]
   ·linarith only[d,f10,f13,jW,c,e,f4_1,f6_1,f9,g10,gC,we]
lemma iw7{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(d:(4:ℤ)∣τ)
 (c:3<=l/\l<=4):
 0<=288946*((8*a+20*ρ-8*τ))+1688432*(H)-77637*(y)-1888432*(τ)+2410542*(Ce 4 τ)+107903*(i)+426875*(m)-886468*((a%2))+0:=by
 have b:((0 <= -τ+3)\/(0<=τ-5)\/(0 <=-a+3)\/(0<=a-5)\/(0 <= -ρ-1)\/(0<=ρ-1)\/(0 <=-H+3)\/(0<=H-5)):=by
  by_contra! e
  exact s.noFour79 rfl (by omega) (by omega) (by omega) (by omega) (by omega) c.2
 have f:=iwX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cRq s d c) b
 linarith only[f]
lemma iLl{h:ℤ}{l:ℕ}(d:h=4)(c:3<=l/\l<=4):
 c1p ⟨288946,1688432,0,-77637,-1888432,2410542,0⟩ bzg h l:=by
 subst h
 intro k a H ρ τ y t φ i m s b
 have f:=s.kind
 interval_cases k
 ·have v:=iw3 s b c
  norm_num[bzg,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iw4 s b c
  norm_num[bzg,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iw5 s b c
  by_cases e:(1:ℤ)<=a<;>norm_num[bzg,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iw6 s b c
  norm_num[bzg,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iw7 s b c
  norm_num[bzg,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma iLn{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(f:4*U<=W+n0+n1)(e:S<=2097152+8*U)
 (paid:bzg.total
  ((⟨288946,1688432,0,-77637,-1888432,2410542,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado bzg
   4200000 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[bzg,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,f,e]
