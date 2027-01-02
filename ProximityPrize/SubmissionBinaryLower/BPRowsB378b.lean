import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bhS:tK:=⟨6939399,4130270,393693,1906817,107903,728414,22467⟩
lemma ivm(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 W y ρ τ φ:ℤ)(hh:cuD H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 W y ρ τ φ):
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633227*W-158310*y+5162840*ρ-3999981*τ+6939399:=by
 obtain⟨_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,_,f13,oK,jW,kI,h,⟨f19,f19_1⟩,f20,_,_,d,⟨f27,f27_1⟩,_,⟨f29,f29_1⟩,_,_,_,f,e,b,_,⟨_,f110_1⟩,_,f112,⟨f113,f113_1⟩,⟨f114,f114_1⟩,_,_,_,_,⟨gC,_⟩,⟨g1,g1_1⟩,_,_,_,_,_,_,⟨g8,_⟩,_⟩:=hh
 by_contra! J
 have c:0 <=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633227*W+158310*y-5162840*ρ+3999981*τ-6939400:=by clear*-J;omega
 obtain d|d|d:=d
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·linarith only[c,f10,f13,oK,jW,f20_1,d,f4_1,f9]
  ·linarith only[f20,d]
 ·obtain f|f|f|f|f|f|f|f:=f
  ·linarith only[c,f10,f13,jW,f19_1,d,f,f4_1,f5,f9]
  ·linarith only[f13,f19,f,f6,f7]
  ·linarith only[c,f10,f13,jW,f19_1,d,f,f4_1,f5,f9]
  ·linarith only[f112,f19,d,f,f7]
  ·linarith only[c,f10,f13,jW,f19_1,d,f,f5,f6,f9,g8,gC]
  ·linarith only[f112,f13,f19,d,f,f6,f7]
  ·obtain e|e|e|e|e|e|e|e:=e
   ·linarith only[c,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[f13,f19,e,f6,f7]
   ·linarith only[c,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[f112,f19,d,e,f7]
   ·linarith only[c,f10,f13,jW,f19_1,d,e,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,d,f,e,f6,f7]
   ·obtain F|F:=lt_or_ge x4 0
    ·linarith only[f29_1,e,F]
    ·obtain Q|Q:=lt_or_ge x6 1
     ·linarith only[c,f10,f114_1,f13,jW,f19,d,f27,e,f5,f6,f9,Q]
     ·linarith only[c,f10,f114,f13,jW,kI,f19_1,d,f4_1,f6_1,f9,Q]
   ·obtain h3|h3:=lt_or_ge x3 0
    ·linarith only[f27_1,f,h3]
    ·obtain R|R:=lt_or_ge x6 1
     ·linarith only[c,f10,f114_1,f13,jW,f19,d,f,f5,f6,f9,R]
     ·linarith only[c,f10,f114,f13,jW,kI,f19_1,d,f4_1,f6_1,f9,R]
  ·obtain e|e|e|e|e|e|e|e:=e
   ·linarith only[c,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[f13,f19,e,f6,f7]
   ·linarith only[c,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[f112,f19,d,e,f7]
   ·linarith only[c,f10,f13,jW,f19_1,d,e,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,f19,d,e,f6,f7]
   ·obtain S|S:=lt_or_ge x4 0
    ·linarith only[f29_1,e,S]
    ·obtain T|T:=lt_or_ge x6 1
     ·linarith only[c,f10,f114_1,f13,jW,f19,d,f27,f29,f5,f6,f9,S,T]
     ·linarith only[c,f10,f114,f13,jW,kI,f19_1,d,f4_1,f6_1,f9,T]
   ·obtain P|P:=lt_or_ge t 1
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[c,f10,f13,jW,f19,f20,d,f5,f6,f9,P]
     ·linarith only[c,f10,f13,jW,kI,f20_1,d,f5,f6,f9,P]
    ·obtain U|U:=lt_or_ge x6 1
     ·linarith only[f114_1,P,U]
     ·linarith only[c,f10,f114,f13,jW,kI,f19_1,d,f4_1,f6_1,f9,U]
 ·obtain f|f|f|f|f|f|f|f:=f
  ·linarith only[c,f10,f13,jW,f19_1,d,f,f4_1,f5,f9]
  ·linarith only[f13,f19,f,f6,f7]
  ·linarith only[c,f10,f13,jW,f19_1,d,f,f4_1,f5,f9]
  ·linarith only[c,f10,f13,oK,jW,f19,f,f4,f5,f9]
  ·linarith only[c,f10,f13,jW,f19_1,d,f,f5,f6,f9,g8,gC]
  ·linarith only[c,f10,f13,jW,f19,d,f,f5,f6,f7,f9]
  ·obtain e|e|e|e|e|e|e|e:=e
   ·linarith only[c,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[f13,f19,e,f6,f7]
   ·linarith only[c,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[c,f10,f112,oK,jW,f19,f,e,f5,f6_1,f9]
   ·linarith only[c,f10,f13,jW,f19_1,d,e,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,oK,f,e,f6,f7]
   ·obtain b|b|b|b|b|b|b|b|b|b:=b
    ·obtain V|V:=lt_or_ge x1 1
     ·linarith only[c,f10,f110_1,f13,jW,f19_1,d,f4_1,f5,f9,V]
     ·linarith only[f11,b,V]
    ·linarith only[c,f10,f13,kI,f19_1,d,f27,e,f4_1,f6_1,f9,b]
    ·obtain K|K:=lt_or_ge x4 0
     ·linarith only[f29_1,e,K]
     ·obtain n|n:=lt_or_ge x5 0
      ·linarith only[f113_1,f,b,n]
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[c,f10,f13,jW,f20,f20_1,d,f4_1,f5,f9]
       ·obtain o|o:=lt_or_ge x1 1
        ·linarith only[f11_1,f20,o]
        ·linarith only[c,f10,f11,f113,f13,kI,f19_1,f4_1,f6,f9,b,n,o]
    ·linarith only[c,f10,oK,jW,kI,f19_1,d,f4_1,f6_1,f9,b]
    ·obtain L|L:=lt_or_ge x4 0
     ·linarith only[f29_1,e,L]
     ·obtain p|p:=lt_or_ge x5 0
      ·linarith only[c,f10,f113_1,oK,kI,f19_1,d,f,f4_1,f6_1,f9,p]
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[c,f10,f13,jW,f20,f20_1,d,f4_1,f5,f9]
       ·obtain q|q:=lt_or_ge x1 1
        ·linarith only[f11_1,f20,q]
        ·linarith only[c,f10,f11,f113,f13,kI,f19_1,f4_1,f9,b,p,q]
    ·linarith only[c,f10,f13,jW,kI,f19_1,d,f4_1,f9,b]
    ·linarith only[c,f10,f13,jW,kI,f19_1,f,f4_1,f6_1,f9,b]
    ·linarith only[c,f10,oK,jW,f19_1,d,f4_1,f9,b,g8,gC]
    ·linarith only[f19,b]
    ·linarith only[f19_1,b]
   ·obtain b|b|b|b|b|b|b|b|b|b:=b
    ·obtain r|r:=lt_or_ge x1 1
     ·linarith only[c,f10,f110_1,f13,jW,f19_1,d,f4_1,f5,f9,r]
     ·linarith only[f11,b,r]
    ·linarith only[c,f10,f13,kI,f19_1,d,f,f4_1,f6_1,f9,b]
    ·obtain M|M:=lt_or_ge x3 0
     ·linarith only[f27_1,f,M]
     ·obtain s|s:=lt_or_ge x5 0
      ·linarith only[f113_1,f,b,s]
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[c,f10,f13,jW,f20,f20_1,d,f4_1,f5,f9]
       ·obtain u|u:=lt_or_ge x1 1
        ·linarith only[f11_1,f20,u]
        ·linarith only[c,f10,f11,f113,f13,kI,f19_1,f4_1,f6,f9,b,s,u]
    ·linarith only[c,f10,oK,jW,kI,f19_1,d,f4_1,f6_1,f9,b]
    ·obtain v|v:=lt_or_ge x3 0
     ·linarith only[f27_1,f,v]
     ·obtain w|w:=lt_or_ge x5 0
      ·linarith only[c,f10,f113_1,oK,kI,f19_1,d,f27,f4_1,f6_1,f9,v,w]
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[c,f10,f13,jW,f20,f20_1,d,f4_1,f5,f9]
       ·obtain x|x:=lt_or_ge x1 1
        ·linarith only[f11_1,f20,x]
        ·linarith only[c,f10,f11,f113,f13,kI,f19_1,f4_1,f9,b,w,x]
    ·linarith only[c,f10,f13,jW,kI,f19_1,d,f4_1,f9,b]
    ·linarith only[c,f10,f13,jW,kI,f19_1,f,f4_1,f6_1,f9,b]
    ·linarith only[c,f10,oK,jW,f19_1,d,f4_1,f9,b,g8,gC]
    ·linarith only[f19,b]
    ·linarith only[f19_1,b]
  ·obtain e|e|e|e|e|e|e|e:=e
   ·linarith only[c,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[f13,f19,e,f6,f7]
   ·linarith only[c,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[c,f10,f13,oK,jW,f19,e,f4,f5,f9]
   ·linarith only[c,f10,f13,jW,f19_1,d,e,f5,f6,f9,g8,gC]
   ·linarith only[c,f10,f13,jW,f19,d,e,f5,f6,f7,f9]
   ·obtain b|b|b|b|b|b|b|b|b|b:=b
    ·obtain z|z:=lt_or_ge x1 1
     ·linarith only[c,f10,f110_1,f13,jW,f19_1,d,f4_1,f5,f9,z]
     ·linarith only[f11,b,z]
    ·linarith only[c,f10,f13,kI,f19_1,d,f27,e,f4_1,f6_1,f9,b]
    ·obtain N|N:=lt_or_ge x4 0
     ·linarith only[f29_1,e,N]
     ·obtain A|A:=lt_or_ge x5 0
      ·linarith only[f113_1,f27,e,b,A]
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[c,f10,f13,jW,f20,f20_1,d,f4_1,f5,f9]
       ·obtain B|B:=lt_or_ge x1 1
        ·linarith only[f11_1,f20,B]
        ·linarith only[c,f10,f11,f113,f13,kI,f19_1,f4_1,f6,f9,b,A,B]
    ·linarith only[c,f10,oK,jW,kI,f19_1,d,f4_1,f6_1,f9,b]
    ·obtain O|O:=lt_or_ge x4 0
     ·linarith only[f29_1,e,O]
     ·obtain C|C:=lt_or_ge x5 0
      ·linarith only[c,f10,f113_1,oK,kI,f19_1,d,f27,e,f4_1,f6_1,f9,C]
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[c,f10,f13,jW,f20,f20_1,d,f4_1,f5,f9]
       ·obtain D|D:=lt_or_ge x1 1
        ·linarith only[f11_1,f20,D]
        ·linarith only[c,f10,f11,f113,f13,kI,f19_1,f4_1,f9,b,C,D]
    ·linarith only[c,f10,f13,jW,kI,f19_1,d,f4_1,f9,b]
    ·linarith only[c,f10,f13,jW,kI,f19_1,f27,e,f4_1,f6_1,f9,b]
    ·linarith only[c,f10,oK,jW,f19_1,d,f4_1,f9,b,g8,gC]
    ·linarith only[f19,b]
    ·linarith only[f19_1,b]
   ·obtain k|k:=lt_or_ge t 1
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[c,f10,f13,jW,f20,f20_1,d,f4_1,f5,f9]
     ·obtain E|E:=lt_or_ge x3 (-1)
      ·obtain l|l:=lt_or_ge ρ 1
       ·linarith only[oK,f20_1,d,f,f6,E,l]
       ·obtain h|h|h:=h
        ·linarith only[c,f10,f13,kI,h,f19_1,f5,f7,f9,l]
        ·obtain G|G:=lt_or_ge x1 3
         ·linarith only[f11_1,h,G]
         ·linarith only[c,f10,f11,f13,oK,kI,f20_1,f5,f6,f9,k,G]
        ·linarith only[c,f10,f13,oK,h,f20_1,f5,f6,f9,k,l]
      ·obtain I|I:=lt_or_ge x4 0
       ·linarith only[e,E,I]
       ·linarith only[c,f10,f13,jW,f19_1,f20,f27,f29,f5,f6,f9,k,I]
    ·obtain g|g:=lt_or_ge x6 1
     ·linarith only[f114_1,k,g]
     ·obtain j|j:=lt_or_ge x8 1
      ·linarith only[c,f10,f114,oK,jW,kI,f19_1,f4_1,f6_1,f9,g1_1,g,j]
      ·obtain b|b|b|b|b|b|b|b|b|b:=b
       ·linarith only[c,f10,f114,jW,f19_1,d,f4_1,f6_1,f9,b,g1,g,j]
       ·linarith only[c,f10,f114,kI,f19_1,d,f4_1,f6_1,f9,b,g1,g,j]
       ·linarith only[f114,b,g]
       ·linarith only[c,f10,oK,jW,kI,f19_1,d,f4_1,f6_1,f9,b]
       ·linarith only[c,f10,f114,jW,kI,d,f4_1,f6_1,f9,b,g1,g,j]
       ·linarith only[c,f10,f13,jW,kI,f19_1,d,f4_1,f9,b]
       ·linarith only[c,f10,f114,kI,f19_1,d,f4_1,f6_1,f9,b,g1,g,j]
       ·linarith only[c,f10,jW,kI,f19_1,d,f4_1,f9,b,g1,j]
       ·linarith only[f19,b]
       ·linarith only[f19_1,b]
lemma iwa{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158310*(y)-1934845*(τ)+2633227*(Ce 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))+6939399:=by
 have e:=ivm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzm s d b c)
 linarith only[e]
lemma ivn(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ)(hh:cuE H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ):
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633227*xC-158310*y+5162840*ρ-3999981*τ+4130270:=by
 obtain⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,j,_,⟨f19,f19_1⟩,f20,e,o,f,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,_,⟨f35,f35_1⟩,_,_,_,g,d,c,_,_,⟨f111,_⟩,_,_,⟨_,f114_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,⟨g4,_⟩,_,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! wN
 have b:0 <=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633227*xC+158310*y-5162840*ρ+3999981*τ-4130271:=by clear*-wN;omega
 obtain f|⟨f,h⟩:=f
 ·obtain e|e|e|e:=e
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain h1|h1:=lt_or_ge x5 0
    ·linarith only[f13,f19,e,f,f33_1,f6,f7,h1]
    ·obtain h2|h2:=lt_or_ge x6 0
     ·linarith only[f35_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge ρ 0
      ·obtain h4|h4:=lt_or_ge a 2
       ·linarith only[f,f8,h3,h4]
       ·obtain h5|h5:=lt_or_ge x1 1
        ·linarith only[g2_1,h4,h5]
        ·obtain h6|h6:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,h4,h6]
         ·obtain o|o:=o
          ·linarith only[e,o]
          ·obtain h7|h7:=lt_or_ge x6 1
           ·linarith only[b,f10,jW,f19,e,f,f32,f33_1,f35_1,f3_1,f6_1,f9,h5,h6,h7]
           ·obtain h8|h8:=lt_or_ge x3 2
            ·linarith only[b,f10,jW,f19,e,f,f31_1,f33,f35,f4_1,f6_1,f9,h7,h8]
            ·obtain h9|h9:=lt_or_ge x4 2
             ·linarith only[b,f10,f111,f114_1,f13,jW,f20_1,f3_1,f8,f9,g2_1,g4,h8,h9]
             ·obtain O|O:=lt_or_ge x6 2
              ·linarith only[f31,f32,g7_1,O,h8,h9]
              ·obtain P|P:=lt_or_ge x3 3
               ·linarith only[b,f10,jW,f19,e,o,f31_1,f4_1,f6_1,f9,g7,O,P]
               ·linarith only[b,f10,f13,jW,f20_1,e,o,f31,f4_1,f9,P]
      ·linarith only[b,f10,f13,jW,f20_1,e,f5,f6_1,f9,g7,h2,h3]
   ·linarith only[f20,e]
  ·obtain g|g|g|g|g|g|g|g:=g
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain Q|Q:=lt_or_ge ρ 0
     ·linarith only[b,f10,jW,f20_1,e,f,f4_1,f8,f9,Q]
     ·linarith only[b,f10,f13,jW,f20_1,g,f5,f7,f9,Q]
    ·linarith only[f20,g]
   ·linarith only[f13,f19,g,f6,f7]
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain R|R:=lt_or_ge ρ 0
     ·linarith only[b,f10,jW,f20_1,e,f,f4_1,f8,f9,R]
     ·linarith only[b,f10,f13,jW,f20,f20_1,f5,f7,f9,R]
    ·linarith only[f20,f,g,f7]
   ·linarith only[f19,f,g,f7,f8]
   ·linarith only[b,f10,f13,jW,f19_1,f,g,f5,f6,f9,g8,gC]
   ·linarith only[f13,f19,f,g,f6,f7,f8]
   ·obtain d|d|d|d|d|d|d|d:=d
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain S|S:=lt_or_ge ρ 0
      ·linarith only[b,f10,jW,f20_1,e,f,f4_1,f8,f9,S]
      ·linarith only[b,f10,f13,jW,f20_1,g,d,f5,f6_1,f9,S]
     ·linarith only[f20,d]
    ·linarith only[f13,f19,d,f6,f7]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain T|T:=lt_or_ge ρ 0
      ·linarith only[b,f10,jW,f20_1,e,f,f4_1,f8,f9,T]
      ·linarith only[b,f10,f13,jW,f20,f20_1,g,f5,f6_1,f9,T]
     ·linarith only[f20,f,d,f7]
    ·linarith only[f19,f,d,f7,f8]
    ·linarith only[b,f10,f13,jW,f19_1,f,d,f5,f6,f9,g8,gC]
    ·linarith only[f13,f,g,d,f6,f7,f8]
    ·obtain k|k:=lt_or_ge x1 1
     ·obtain wO|wO:=lt_or_ge x6 0
      ·linarith only[f35_1,d,wO]
      ·obtain r|r:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain U|U:=lt_or_ge ρ 0
         ·linarith only[f19,e,f6,f8,r,U]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,d,f5,f6_1,f9,U]
        ·linarith only[b,f10,f13,jW,f19_1,f20,g,f5,f6,f9,r]
       ·obtain V|V:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,f,f3,f31_1,f33,d,f4_1,f6_1,f9,k,V]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,f,f4_1,f6_1,f9,g2_1,k,r]
         ·linarith only[b,f10,jW,f19_1,f20,f3,f31,f4_1,f6_1,f9,k,r,V]
     ·obtain c|c|c|c|c|c|c|c|c|c:=c
      ·obtain W|W:=lt_or_ge x2 1
       ·linarith only[b,f10,f13,jW,f19_1,e,f3_1,f4_1,f9,gdv,k,W]
       ·linarith only[f11,c,W]
      ·obtain F|F:=lt_or_ge x2 2
       ·linarith only[f11_1,c,F]
       ·linarith only[b,f10,f11,f13,kI,f19_1,e,g,f4_1,f6_1,f9,F]
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[b,f10,f13,jW,f20,f20_1,e,f3_1,f4_1,f9,k]
       ·obtain wP|wP:=lt_or_ge x3 0
        ·linarith only[f31_1,g,c,wP]
        ·obtain wa|wa:=lt_or_ge x4 1
         ·linarith only[f13,f20_1,f32_1,f6,g2,k,wa]
         ·linarith only[f32,c,wa]
      ·linarith only[b,f10,jW,kI,f19_1,e,f,f4_1,f6_1,f9,c]
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[b,f10,f13,jW,f19,f20,e,f3_1,f9,c,k]
       ·obtain wb|wb:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f20_1,f,f31_1,f3_1,g,f6_1,f9,c,k,wb]
        ·obtain wc|wc:=lt_or_ge x4 1
         ·linarith only[f13,f20_1,f32_1,f6,g2,k,wc]
         ·linarith only[b,f10,jW,f20_1,f,f31,f32,f3_1,f6_1,f9,c,k,wb,wc]
      ·obtain s|s:=lt_or_ge x1 2
       ·linarith only[f19_1,c,g2_1,s]
       ·obtain B|B:=lt_or_ge t 3
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f19,f20,e,f3_1,f6,f9,s,B]
         ·linarith only[b,f10,f13,jW,kI,f20_1,e,f6,f9,g1,s,B]
        ·linarith only[b,f10,jW,kI,f19_1,e,f3_1,f4_1,f6_1,f9,s,B]
      ·linarith only[b,f10,f13,kI,f19_1,f3_1,g,f4_1,f6_1,f9,c,k]
      ·linarith only[b,f10,jW,f19_1,e,f,f3_1,f4_1,f9,c,k]
      ·linarith only[f19,c]
      ·linarith only[f19_1,c]
    ·obtain l|l:=lt_or_ge x1 1
     ·obtain C|C:=lt_or_ge x5 0
      ·linarith only[f33_1,g,C]
      ·obtain u|u:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain wd|wd:=lt_or_ge ρ 0
         ·linarith only[f19,e,f6,f8,u,wd]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f5,f6_1,f9,C,wd]
        ·linarith only[b,f10,f13,jW,f19_1,f20,f33,f5,f6,f9,C,u]
       ·obtain we|we:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,f,f31_1,g,f4_1,f6_1,f9,g2_1,l,we]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,f,f4_1,f6_1,f9,g2_1,l,u]
         ·linarith only[b,f10,jW,f19_1,f20,f31,f4_1,f6_1,f9,g2_1,l,u,we]
     ·obtain c|c|c|c|c|c|c|c|c|c:=c
      ·obtain wf|wf:=lt_or_ge x2 1
       ·linarith only[b,f10,f13,jW,f19_1,e,f3_1,f4_1,f9,gdv,l,wf]
       ·linarith only[f11,c,wf]
      ·obtain wg|wg:=lt_or_ge x2 2
       ·linarith only[f11_1,c,wg]
       ·linarith only[b,f10,f11,f13,kI,f19_1,e,g,f4_1,f6_1,f9,wg]
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[b,f10,f13,jW,f20,f20_1,e,f3_1,f4_1,f9,l]
       ·obtain wQ|wQ:=lt_or_ge x3 0
        ·linarith only[f31_1,g,c,wQ]
        ·obtain wh|wh:=lt_or_ge x4 1
         ·linarith only[f13,f20_1,f32_1,f6,g2,l,wh]
         ·linarith only[f32,c,wh]
      ·linarith only[b,f10,jW,kI,f19_1,e,f,f4_1,f6_1,f9,c]
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[b,f10,f13,jW,f19,f20,e,f3_1,f9,c,l]
       ·obtain wi|wi:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f20_1,f,f31_1,f3_1,g,f6_1,f9,c,l,wi]
        ·obtain wj|wj:=lt_or_ge x4 1
         ·linarith only[f13,f20_1,f32_1,f6,g2,l,wj]
         ·linarith only[b,f10,jW,f20_1,f,f31,f32,f3_1,f6_1,f9,c,l,wi,wj]
      ·obtain v|v:=lt_or_ge x1 2
       ·linarith only[f19_1,c,g2_1,v]
       ·obtain D|D:=lt_or_ge t 3
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f19,f20,e,f3_1,f6,f9,v,D]
         ·linarith only[b,f10,f13,jW,kI,f20_1,e,f6,f9,g1,v,D]
        ·linarith only[b,f10,jW,kI,f19_1,e,f3_1,f4_1,f6_1,f9,v,D]
      ·linarith only[b,f10,f13,kI,f19_1,f3_1,g,f4_1,f6_1,f9,c,l]
      ·linarith only[b,f10,jW,f19_1,e,f,f3_1,f4_1,f9,c,l]
      ·linarith only[f19,c]
      ·linarith only[f19_1,c]
   ·obtain d|d|d|d|d|d|d|d:=d
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain wk|wk:=lt_or_ge x6 0
      ·linarith only[f13,f19,f,f35_1,g,d,f6,f7,wk]
      ·obtain wl|wl:=lt_or_ge ρ 0
       ·linarith only[b,f10,jW,f20_1,e,f,f4_1,f8,f9,wl]
       ·linarith only[b,f10,f13,jW,f20_1,d,f5,f6_1,f9,g7,wk,wl]
     ·linarith only[f20,d]
    ·linarith only[f13,f19,d,f6,f7]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain wm|wm:=lt_or_ge ρ 0
      ·linarith only[b,f10,jW,f20_1,e,f,f4_1,f8,f9,wm]
      ·linarith only[b,f10,f13,jW,f20,f20_1,f5,f7,f9,wm]
     ·linarith only[f20,f,d,f7]
    ·linarith only[f19,f,d,f7,f8]
    ·linarith only[b,f10,f13,jW,f19_1,f,d,f5,f6,f9,g8,gC]
    ·linarith only[f13,f19,f,d,f6,f7,f8]
    ·obtain n|n:=lt_or_ge x1 1
     ·obtain wR|wR:=lt_or_ge x6 0
      ·linarith only[f35_1,d,wR]
      ·obtain w|w:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain wn|wn:=lt_or_ge ρ 0
         ·linarith only[f19,e,f6,f8,w,wn]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,d,f5,f6_1,f9,wn]
        ·linarith only[b,f10,f13,jW,f19_1,f20,f33,d,f5,f6,f9,w]
       ·obtain wo|wo:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,f,f3,f31_1,f33,d,f4_1,f6_1,f9,n,wo]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,f,f3,f4_1,f6_1,f9,n,w]
         ·linarith only[b,f10,jW,f19_1,f20,f31,f4_1,f6_1,f9,g2_1,n,w,wo]
     ·obtain c|c|c|c|c|c|c|c|c|c:=c
      ·obtain wp|wp:=lt_or_ge x2 1
       ·linarith only[b,f10,f13,jW,f19_1,e,f3_1,f4_1,f9,gdv,n,wp]
       ·linarith only[f11,c,wp]
      ·obtain wq|wq:=lt_or_ge x2 2
       ·linarith only[f11_1,c,wq]
       ·linarith only[b,f10,f11,f13,kI,f19_1,e,f33,d,f4_1,f6_1,f9,wq]
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[b,f10,f13,jW,f20,f20_1,e,f3_1,f4_1,f9,n]
       ·obtain wS|wS:=lt_or_ge x3 0
        ·linarith only[f31_1,f33,d,c,wS]
        ·obtain wr|wr:=lt_or_ge x4 1
         ·linarith only[f13,f20_1,f32_1,f6,g2,n,wr]
         ·linarith only[f32,c,wr]
      ·linarith only[b,f10,jW,kI,f19_1,e,f,f4_1,f6_1,f9,c]
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[b,f10,f13,jW,f19,f20,e,f3_1,f9,c,n]
       ·obtain ws|ws:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f20_1,f,f31_1,f33,f3_1,d,f6_1,f9,c,n,ws]
        ·obtain wt|wt:=lt_or_ge x4 1
         ·linarith only[f13,f20_1,f32_1,f6,g2,n,wt]
         ·linarith only[b,f10,jW,f20_1,f,f31,f32,f3_1,f6_1,f9,c,n,ws,wt]
      ·obtain x|x:=lt_or_ge x1 2
       ·linarith only[f19_1,c,g2_1,x]
       ·obtain E|E:=lt_or_ge t 3
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f19,f20,e,f3_1,f6,f9,x,E]
         ·linarith only[b,f10,f13,jW,kI,f20_1,e,f6,f9,g1,x,E]
        ·linarith only[b,f10,jW,kI,f19_1,e,f3_1,f4_1,f6_1,f9,x,E]
      ·linarith only[b,f10,f13,kI,f19_1,f33,f3_1,d,f4_1,f6_1,f9,c,n]
      ·linarith only[b,f10,jW,f19_1,e,f,f3_1,f4_1,f9,c,n]
      ·linarith only[f19,c]
      ·linarith only[f19_1,c]
    ·obtain q|q:=lt_or_ge t 1
     ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·obtain wu|wu:=lt_or_ge ρ 0
       ·linarith only[f19,e,f6,f8,q,wu]
       ·linarith only[b,f10,f13,jW,f20,f20_1,f4,f5,f9,wu]
      ·obtain z|z:=lt_or_ge ρ 1
       ·linarith only[f13,f20,f20_1,f,f6,q,z]
       ·obtain j|j|j:=j
        ·obtain wv|wv:=lt_or_ge x2 2
         ·obtain ww|ww:=lt_or_ge x6 0
          ·linarith only[f11_1,f13,f20_1,g,d,f6,f7,z,wv,ww]
          ·linarith only[b,f10,f13,jW,f19_1,f5,f6,f9,g7,q,z,ww]
         ·linarith only[f11,j,wv]
        ·obtain wx|wx:=lt_or_ge x2 3
         ·linarith only[f11_1,j,wx]
         ·obtain wy|wy:=lt_or_ge x3 (-4)
          ·obtain wz|wz:=lt_or_ge x6 (-2)
           ·linarith only[b,f10,f13,kI,f20_1,f,g,d,f5,f6,f9,q,wz]
           ·linarith only[f31_1,g7,q,wy,wz]
          ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f5,f6,f9,q,wx,wy]
        ·linarith only[b,f10,f13,j,f20_1,f,f5,f6,f9,q,z]
     ·obtain p|p:=lt_or_ge x4 1
      ·linarith only[f32_1,q,p]
      ·obtain c|c|c|c|c|c|c|c|c|c:=c
       ·linarith only[b,f10,jW,f19_1,e,f,f32,f4_1,f6_1,f9,c,p]
       ·obtain G|G:=lt_or_ge x2 2
        ·linarith only[f11_1,c,G]
        ·obtain j|j|j:=j
         ·linarith only[f11,j,G]
         ·linarith only[b,f10,kI,j,f19_1,e,f,f32,f4_1,f6_1,f9,p]
         ·linarith only[b,f10,f11,j,f19_1,e,f,f32,f4_1,f6_1,f9,p,G]
       ·linarith only[f32,c,p]
       ·linarith only[b,f10,jW,kI,f19_1,e,f,f4_1,f6_1,f9,c]
       ·obtain I|I:=lt_or_ge x1 1
        ·linarith only[b,f10,jW,kI,f19_1,f,f3,f32,f4_1,f6_1,f9,p,I]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f19,f20,e,f32,f3_1,f6_1,f9,c,p,I]
         ·linarith only[b,f10,jW,kI,f20_1,f,f32,f3_1,f6_1,f9,c,p,I]
       ·obtain A|A:=lt_or_ge x1 2
        ·linarith only[f19_1,c,g2_1,A]
        ·obtain J|J:=lt_or_ge t 3
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[b,f10,f13,jW,f19,f20,e,f3_1,f6,f9,A,J]
          ·linarith only[b,f10,f13,jW,kI,f20_1,e,f6,f9,g1,A,J]
         ·linarith only[b,f10,jW,kI,f19_1,e,f3_1,f4_1,f6_1,f9,A,J]
       ·linarith only[b,f10,kI,f19_1,e,f,f32,f4_1,f6_1,f9,c,p]
       ·linarith only[b,f10,jW,f19_1,e,f,f32,f4_1,f6_1,f9,c,p]
       ·linarith only[f19,c]
       ·linarith only[f19_1,c]
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain K|K:=lt_or_ge x5 0
    ·linarith only[f13,f19,f20,f,f33_1,f6,f7,K]
    ·obtain wT|wT:=lt_or_ge x6 0
     ·linarith only[f35_1,K,wT]
     ·obtain L|L:=lt_or_ge x1 1
      ·obtain wA|wA:=lt_or_ge ρ 0
       ·linarith only[f,f8,g2_1,L,wA]
       ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f5,f6_1,f9,K,wA]
      ·obtain wB|wB:=lt_or_ge x4 1
       ·linarith only[f13,f19,f32_1,f6,g2,L,wB]
       ·obtain o|o:=o
        ·linarith only[f20,o]
        ·obtain wC|wC:=lt_or_ge x6 1
         ·linarith only[f19,f20,e,f32,f6_1,g2,g7_1,L,wB,wC]
         ·obtain M|M:=lt_or_ge x3 2
          ·linarith only[b,f10,jW,f19,f20,e,f31_1,f4_1,f6_1,f9,g7,wC,M]
          ·obtain wD|wD:=lt_or_ge x4 2
           ·linarith only[b,f10,f114_1,f13,jW,f20_1,f31,f4_1,f6,f8,f9,M,wD]
           ·obtain wE|wE:=lt_or_ge x6 2
            ·linarith only[f31,f32,g7_1,M,wD,wE]
            ·obtain wF|wF:=lt_or_ge x3 3
             ·linarith only[b,f10,jW,f19,f20,e,f31_1,f33,f35,f4_1,f6_1,f9,wE,wF]
             ·linarith only[b,f10,f13,jW,f20,f20_1,o,f31,f4_1,f9,wF]
   ·obtain d|d|d|d|d|d|d|d:=d
    ·linarith only[f20,d]
    ·linarith only[f13,f20_1,d,f6,f7]
    ·linarith only[f13,f20,e,d,f7]
    ·linarith only[f13,f20,f20_1,e,d,f7]
    ·linarith only[f13,f19_1,f20,d,f6,f7]
    ·linarith only[f13,f20,f20_1,e,d,f6,f7]
    ·obtain wG|wG:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,wG]
     ·linarith only[b,f10,f11,f13,kI,f19_1,e,f33,d,f4_1,f6_1,f9,wG]
    ·obtain wH|wH:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,wH]
     ·linarith only[b,f10,f11,f13,kI,f19_1,e,f4_1,f5,f9,wH]
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain N|N:=lt_or_ge x5 0
    ·linarith only[f13,f19,f20,f,f33_1,f6,f7,N]
    ·obtain wU|wU:=lt_or_ge x6 0
     ·linarith only[f35_1,N,wU]
     ·obtain wI|wI:=lt_or_ge x5 1
      ·obtain wJ|wJ:=lt_or_ge ρ 0
       ·obtain wK|wK:=lt_or_ge a 2
        ·linarith only[f,f8,wJ,wK]
        ·linarith only[f13,f19,f20,f,f33_1,f6,wI,wK]
       ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f5,f6_1,f9,N,wJ]
      ·obtain wL|wL:=lt_or_ge x4 1
       ·linarith only[b,f10,f13,jW,f20_1,f32_1,f33,f5,f6,f8,f9,wI,wL]
       ·linarith only[b,f10,f13,jW,f20_1,e,f32,f4_1,f6_1,f8,f9,wL]
   ·linarith only[b,f10,f13,jW,f19_1,f20,e,f4_1,f5,f9]
 ·obtain d|d|d|d|d|d|d|d:=d
  ·linarith only[h,d]
  ·linarith only[f19,f,d,f6,f7]
  ·linarith only[oK,h,d,f7]
  ·linarith only[oK,f19,h,d,f7]
  ·linarith only[f19_1,f,h,d,f6,f7]
  ·linarith only[oK,f19,f,h,d,f6,f7]
  ·linarith only[b,f10,oK,jW,f19_1,f,f33,d,f4_1,f5,f6_1,f9]
  ·obtain g|g|g|g|g|g|g|g:=g
   ·linarith only[h,g]
   ·linarith only[f19,f,g,f6,f7]
   ·linarith only[oK,h,g,f7]
   ·linarith only[oK,f19,h,g,f7]
   ·linarith only[f19_1,f,h,g,f6,f7]
   ·linarith only[oK,f19,f,h,g,f6,f7]
   ·linarith only[b,f10,oK,jW,f19_1,f,g,f4_1,f5,f6_1,f9]
   ·obtain wM|wM:=lt_or_ge x4 1
    ·linarith only[f19,f,f32_1,f6,f7,wM]
    ·linarith only[b,f10,oK,jW,kI,f19_1,f,f32,f4_1,f6_1,f9,wM]
lemma iwb{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158310*(y)-1934845*(τ)+2633227*(Ce 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))+4130270:=by
 have e:=ivn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzn s d b c)
 linarith only[e]
lemma ivo(H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ)(hh:cuF H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ):
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0-728414*xA+2633227*xC-158310*y+5162840*ρ-3999981*τ:=by
 obtain⟨_,_,⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,oK,jW,kI,e,⟨f19,f19_1⟩,f20,d,c,f26,f27,⟨f36,f36_1⟩,_,_,⟨f110,f110_1⟩,⟨f111,_⟩,f112,_,⟨_,f114_1⟩,_,_,_,_,_,_,_,⟨_,g2_1⟩,_,_,_,_⟩:=hh
 by_contra! O
 have b:0 <=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0+728414*xA-2633227*xC+158310*y-5162840*ρ+3999981*τ-1:=by clear*-O;omega
 obtain d|d|d|d:=d
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain c|c:=c
   ·linarith only[d,c]
   ·obtain R|R:=lt_or_ge t 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[b,f10,f13,jW,f20_1,d,c,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,R]
    ·obtain h2|h2:=lt_or_ge x1 1
     ·obtain S|S:=lt_or_ge x2 1
      ·linarith only[f36_1,R,S]
      ·linarith only[b,f10,jW,f20_1,d,c,f27,f36,f4_1,f6_1,f9,g2_1,h2,S]
     ·obtain T|T:=lt_or_ge t 2
      ·obtain U|U:=lt_or_ge x2 1
       ·linarith only[f36_1,R,U]
       ·linarith only[f36,T,U]
      ·obtain V|V:=lt_or_ge x1 2
       ·linarith only[b,f10,jW,f20_1,d,c,f27,f3_1,f6_1,f9,g2_1,T,V]
       ·obtain W|W:=lt_or_ge t 3
        ·linarith only[b,f10,f111,f13,jW,f19,d,c,f27,f3_1,f9,V,W]
        ·obtain F|F:=lt_or_ge x1 3
         ·linarith only[b,f10,jW,f20_1,d,c,f27,f3_1,f6_1,f9,g2_1,W,F]
         ·obtain h9|h9:=lt_or_ge t 4
          ·linarith only[b,f10,f111,f13,jW,f19,d,c,f27,f3_1,f9,F,h9]
          ·obtain l|l:=lt_or_ge x1 4
           ·linarith only[b,f10,jW,f20_1,d,c,f27,f3_1,f6_1,f9,g2_1,l,h9]
           ·obtain n|n:=lt_or_ge t 5
            ·linarith only[b,f10,f111,f13,jW,f19,d,c,f27,f3_1,f9,l,n]
            ·obtain o|o:=lt_or_ge x1 5
             ·linarith only[b,f10,jW,f20_1,d,c,f27,f3_1,f6_1,f9,g2_1,n,o]
             ·linarith only[b,f10,f13,jW,f20_1,d,c,f27,f3_1,f4_1,f9,o]
  ·linarith only[f20,d]
 ·obtain f|f:=lt_or_ge x2 1
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·linarith only[b,f10,f114_1,f13,jW,f19,f20,d,f27,f5,f6,f9,f]
   ·linarith only[f13,f20_1,f36_1,f6,f7,f]
  ·obtain g|g:=lt_or_ge ρ 1
   ·obtain h|h:=lt_or_ge x3 1
    ·linarith only[b,f10,f110_1,jW,f19_1,d,f27,f36,f4_1,f5,f6_1,f9,f,h]
    ·obtain p|p:=lt_or_ge x1 1
     ·linarith only[f110,oK,g2_1,g,h,p]
     ·obtain q|q:=lt_or_ge x2 2
      ·linarith only[f110,f19,d,f36_1,f6,g,h,q]
      ·linarith only[b,f10,f110,kI,f19_1,d,f27,f36,f3_1,f4_1,f6_1,f9,h,p,q]
   ·obtain e|e|e:=e
    ·obtain r|r:=lt_or_ge x3 2
     ·linarith only[b,f10,f110_1,jW,f19_1,f27,f36,f4_1,f5,f6_1,f9,f,g,r]
     ·linarith only[f110,e,r]
    ·obtain s|s:=lt_or_ge x3 3
     ·linarith only[f110_1,e,s]
     ·linarith only[b,f10,f110,kI,f19_1,d,f27,f36,f4_1,f5,f6_1,f9,f,s]
    ·linarith only[b,f10,e,f19_1,d,f27,f36,f4_1,f5,f6_1,f9,f,g]
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain c|c:=c
   ·linarith only[f20,c]
   ·obtain j|j:=lt_or_ge t 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[b,f10,f13,jW,f20,f20_1,c,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,j]
    ·obtain P|P:=lt_or_ge x1 1
     ·obtain u|u:=lt_or_ge x2 1
      ·linarith only[f36_1,j,u]
      ·linarith only[b,f10,f112,jW,f20_1,d,f27,f3,f36,f4_1,f6_1,f9,P,u]
     ·obtain v|v:=lt_or_ge t 2
      ·obtain w|w:=lt_or_ge x2 1
       ·linarith only[f36_1,j,w]
       ·linarith only[f36,v,w]
      ·obtain x|x:=lt_or_ge x1 2
       ·linarith only[b,f10,jW,f20,f20_1,c,f27,f3_1,f6_1,f9,g2_1,v,x]
       ·obtain z|z:=lt_or_ge t 3
        ·linarith only[b,f10,f111,f13,jW,f19,f20,c,f27,f3_1,f9,x,z]
        ·obtain A|A:=lt_or_ge x1 3
         ·linarith only[b,f10,jW,f20,f20_1,c,f27,f3_1,f6_1,f9,g2_1,z,A]
         ·obtain B|B:=lt_or_ge t 4
          ·linarith only[b,f10,f111,f13,jW,f19,f20,c,f27,f3_1,f9,A,B]
          ·obtain C|C:=lt_or_ge x1 4
           ·linarith only[b,f10,jW,f20,f20_1,c,f27,f3_1,f6_1,f9,g2_1,B,C]
           ·obtain D|D:=lt_or_ge t 5
            ·linarith only[b,f10,f111,f13,jW,f19,f20,c,f27,f3_1,f9,C,D]
            ·obtain E|E:=lt_or_ge x1 5
             ·linarith only[b,f10,jW,f20,f20_1,c,f27,f3_1,f6_1,f9,g2_1,D,E]
             ·linarith only[b,f10,f13,jW,f20,f20_1,c,f27,f3_1,f4_1,f9,E]
  ·obtain G|G:=lt_or_ge x2 1
   ·linarith only[f13,f20_1,f36_1,f6,f7,G]
   ·obtain I|I:=lt_or_ge x3 1
    ·linarith only[f110_1,f20,I]
    ·linarith only[b,f10,f110,f13,kI,f19_1,d,f27,f36,f4_1,f6_1,f9,G,I]
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain c|c:=c
   ·linarith only[f20,c]
   ·obtain k|k:=lt_or_ge t 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[b,f10,f13,jW,f20,f20_1,c,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,k]
    ·obtain Q|Q:=lt_or_ge x1 1
     ·obtain J|J:=lt_or_ge x2 1
      ·linarith only[f36_1,k,J]
      ·linarith only[b,f10,jW,f20,f20_1,c,f27,f3,f36,f4_1,f6_1,f9,Q,J]
     ·obtain K|K:=lt_or_ge t 2
      ·obtain L|L:=lt_or_ge x2 1
       ·linarith only[f36_1,k,L]
       ·linarith only[f36,K,L]
      ·obtain M|M:=lt_or_ge x1 2
       ·linarith only[b,f10,f112,jW,f20_1,d,f27,f3_1,f6_1,f9,g2_1,K,M]
       ·obtain N|N:=lt_or_ge t 3
        ·linarith only[b,f10,f111,f112,f13,jW,f19,d,f27,f3_1,f9,M,N]
        ·linarith only[b,f10,f112,f13,jW,f20_1,d,f27,f4_1,f6_1,f9,N]
  ·linarith only[b,f10,f13,jW,f19_1,f20,d,f27,f4_1,f5,f9]
lemma iwc{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158310*(y)-1934845*(τ)+2633227*(Ce 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have e:=ivo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzo s d b c)
 linarith only[e]
lemma ivp(H a i m t x0 x1 x2 x3 x4 x5 e y ρ τ φ:ℤ)(f:cuG H a i m t x0 x1 x2 x3 x4 x5 e y ρ τ φ):
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633227*e-158310*y+5162840*ρ-3999981*τ-393693:=by
 obtain⟨_,_,_,⟨f6,f6_1⟩,_,f9,f10,_,f13,oK,jW,kI,⟨f19,f19_1⟩,_,⟨f22,f22_1⟩,⟨f25,f25_1⟩,_,_,_,_,_,_,_,_,_,_,_,_,⟨g1,_⟩,_,_,_,_,⟨_,g6_1⟩⟩:=f
 by_contra! b
 have c:0 <=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633227*e+158310*y-5162840*ρ+3999981*τ+393692:=by clear*-b;omega
 obtain d|d:=lt_or_ge x2 1
 ·linarith only[f13,f19,f22,f25_1,f6,d]
 ·linarith only[c,f10,oK,jW,kI,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,d]
lemma iwd{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158310*(y)-1934845*(τ)+2633227*(Ce 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))-393693:=by
 have e:=ivp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzp s d b c)
 linarith only[e]
lemma ivq(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 F y ρ τ φ:ℤ)(hh:cuH H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 F y ρ τ φ):
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633227*F-158310*y+5162840*ρ-3999981*τ:=by
 obtain⟨_,_,_,⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,j,w,⟨f19,f19_1⟩,c,_,f,e,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f37,f37_1⟩,_,_,_,h,g,d,_,_,⟨f111,_⟩,_,_,⟨_,f114_1⟩,_,_,_,_,⟨gC,_⟩,_,⟨g2,g2_1⟩,_,_,_,_,_,⟨g8,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! wR
 have b:0 <=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633227*F+158310*y-5162840*ρ+3999981*τ-1:=by clear*-wR;omega
 obtain e|e|e:=e
 ·obtain h|h|h|h|h|h|h|h:=h
  ·obtain h1|h1:=lt_or_ge t 1
   ·linarith only[b,f10,f13,oK,jW,f19,h,f5,f6,f9,h1]
   ·linarith only[b,f10,f13,jW,e,h,f4_1,f5,f6_1,f9,h1]
  ·linarith only[f13,f19,h,f6,f7]
  ·obtain h2|h2:=lt_or_ge t 1
   ·obtain h3|h3:=lt_or_ge x6 0
    ·linarith only[f13,oK,f19,f35_1,h,f6,f7,h3]
    ·linarith only[b,f10,f13,jW,f35,f5,f6,f7,f9,g9,gC,h2,h3]
   ·obtain f|f|f|⟨f,k⟩:=f
    ·linarith only[b,f10,jW,f19_1,f,e,f4_1,f5,f6_1,f9,h2]
    ·obtain c|c:=c
     ·linarith only[b,f10,jW,f19_1,c,e,f4_1,f5,f6_1,f9,h2]
     ·obtain h4|h4:=lt_or_ge x5 1
      ·linarith only[f34_1,h2,h4]
      ·linarith only[b,f10,jW,c,f,f34,h,f4_1,f6_1,f8,f9,h4]
    ·linarith only[b,f10,oK,jW,f19_1,f,e,h,f6_1,f9,h2]
    ·linarith only[oK,f,h,f8]
  ·linarith only[oK,f19,h,f7,f8]
  ·linarith only[f13,f19_1,h,f6,f7,f8]
  ·linarith only[f13,oK,f19,h,f6,f7,f8]
  ·obtain c|c:=c
   ·obtain h5|h5:=lt_or_ge t 1
    ·linarith only[b,f10,f13,oK,jW,f19,c,f5,f6,f9,h5]
    ·linarith only[b,f10,f13,jW,c,e,f4_1,f5,f6_1,f9,h5]
   ·obtain g|g|g|g|g|g|g|g:=g
    ·obtain h6|h6:=lt_or_ge t 1
     ·linarith only[b,f10,f13,jW,f19,e,g,f5,f6,f9,h6]
     ·linarith only[b,f10,jW,c,e,g,f4_1,f5,f6_1,f9,h6]
    ·linarith only[f13,f19,g,f6,f7]
    ·obtain h7|h7:=lt_or_ge t 1
     ·linarith only[b,f10,f13,jW,c,h,f5,f6,f9,g9,gC,h7]
     ·obtain f|f|f|⟨f,k⟩:=f
      ·linarith only[b,f10,jW,c,f,e,f4_1,f5,f6_1,f9,h7]
      ·obtain h8|h8:=lt_or_ge x5 1
       ·linarith only[f34_1,h7,h8]
       ·linarith only[b,f10,jW,c,f,f34,g,f4_1,f6_1,f8,f9,h8]
      ·linarith only[b,f10,oK,jW,c,f,e,g,f6_1,f9,h7]
      ·linarith only[oK,f,g,f8]
    ·linarith only[oK,f19,g,f7,f8]
    ·linarith only[f13,c,g,f6,f7,f8]
    ·linarith only[f13,oK,h,g,f6,f7,f8]
    ·obtain h9|h9:=lt_or_ge x7 0
     ·linarith only[f37_1,g,h9]
     ·obtain n|n:=lt_or_ge a 3
      ·obtain x|x:=lt_or_ge x1 1
       ·obtain I|I:=lt_or_ge t 1
        ·linarith only[b,f10,f13,jW,c,h,f5,f6,f9,g9,gC,I]
        ·obtain f|f|f|⟨f,k⟩:=f
         ·linarith only[b,f10,oK,jW,c,f,f4_1,f6_1,f9,g2_1,x,I]
         ·obtain wa|wa:=lt_or_ge x4 0
          ·linarith only[b,f10,jW,c,f,f3,f33_1,h,f4_1,f6_1,f9,x,wa]
          ·obtain wb|wb:=lt_or_ge x5 1
           ·linarith only[f34_1,I,wb]
           ·linarith only[b,f10,jW,c,f,f33,f34,f4_1,f6_1,f9,g2_1,x,wa,wb]
         ·linarith only[b,f10,oK,jW,c,f,f3,f35,g,f6_1,f9,x,I]
         ·linarith only[oK,f,f8,n]
       ·obtain wc|wc:=lt_or_ge x4 0
        ·linarith only[b,f10,kI,f19,e,f33_1,f35,f3_1,g,f6_1,f9,n,x,wc]
        ·linarith only[b,f10,f13,jW,c,e,f33,f3_1,f9,n,x,wc]
      ·obtain s|s:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,n,s]
       ·obtain u|u:=lt_or_ge x4 0
        ·obtain wS|wS:=lt_or_ge F 1
         ·linarith only[oK,kI,f19,f33_1,n,u,wS]
         ·obtain wd|wd:=lt_or_ge x2 2
          ·linarith only[f11_1,oK,f19,f33_1,n,u,wd]
          ·linarith only[b,f10,f11,f13,kI,c,e,h,f4_1,f6_1,f9,wd]
        ·obtain d|d|d|d|d|d|d|d|d|d:=d
         ·linarith only[b,f10,jW,c,e,f4_1,f6_1,f9,d,n,s]
         ·linarith only[b,f10,f13,kI,c,e,f33,f4_1,f9,d,u]
         ·linarith only[d,s]
         ·linarith only[b,f10,jW,kI,c,e,f33,f4_1,f6_1,f9,d,u]
         ·obtain wT|wT:=lt_or_ge x6 1
          ·linarith only[f33,f35_1,s,u,wT]
          ·obtain we|we:=lt_or_ge τ 2
           ·linarith only[b,f10,jW,c,e,f3_1,f6_1,f9,g2_1,n,s,we]
           ·linarith only[b,f10,kI,c,f33,f3_1,f6_1,f9,d,g2_1,s,u,we]
         ·obtain wf|wf:=lt_or_ge t 3
          ·linarith only[f13,f6,d,wf]
          ·linarith only[b,f10,jW,kI,c,e,f4_1,f6_1,f9,d,wf]
         ·linarith only[b,f10,f13,kI,c,f33,f4_1,f6_1,f9,d,s,u]
         ·linarith only[b,f10,oK,jW,f19,e,f4_1,f9,d,n]
         ·linarith only[f19,d]
         ·linarith only[c,d]
    ·obtain N|N:=lt_or_ge x6 0
     ·linarith only[f35_1,h,N]
     ·obtain q|q:=lt_or_ge a 3
      ·obtain E|E:=lt_or_ge x1 1
       ·obtain J|J:=lt_or_ge t 1
        ·linarith only[b,f10,f13,jW,c,h,f5,f6,f9,g9,gC,J]
        ·obtain f|f|f|⟨f,k⟩:=f
         ·linarith only[b,f10,jW,c,f,e,f4_1,f5,f6_1,f9,J]
         ·obtain wg|wg:=lt_or_ge x4 0
          ·linarith only[b,f10,jW,c,f,f33_1,f35,f4_1,f6_1,f9,g2_1,N,E,wg]
          ·obtain wh|wh:=lt_or_ge x5 1
           ·linarith only[f34_1,J,wh]
           ·linarith only[b,f10,jW,c,f,f33,f34,f4_1,f6_1,f9,g2_1,E,wg,wh]
         ·linarith only[b,f10,oK,jW,c,f,f3,h,f6_1,f9,E,J]
         ·linarith only[oK,f,f8,q]
       ·obtain wi|wi:=lt_or_ge x4 0
        ·linarith only[b,f10,kI,f19,e,f33_1,f3_1,h,f6_1,f9,q,E,wi]
        ·linarith only[b,f10,f13,jW,c,e,f33,f3_1,f9,q,E,wi]
      ·obtain z|z:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,q,z]
       ·obtain A|A:=lt_or_ge x4 0
        ·obtain wU|wU:=lt_or_ge F 1
         ·linarith only[oK,kI,f19,f33_1,q,A,wU]
         ·obtain wj|wj:=lt_or_ge x2 2
          ·linarith only[f11_1,oK,f19,f33_1,q,A,wj]
          ·linarith only[b,f10,f11,f13,kI,c,e,f35,f4_1,f6_1,f9,N,wj]
        ·obtain d|d|d|d|d|d|d|d|d|d:=d
         ·linarith only[b,f10,jW,c,e,f4_1,f6_1,f9,d,q,z]
         ·linarith only[b,f10,f13,kI,c,e,f33,f4_1,f9,d,A]
         ·linarith only[d,z]
         ·linarith only[b,f10,jW,kI,c,e,f33,f4_1,f6_1,f9,d,A]
         ·obtain wk|wk:=lt_or_ge x6 1
          ·linarith only[f33,f35_1,z,A,wk]
          ·obtain wl|wl:=lt_or_ge x7 1
           ·linarith only[g,wk,wl]
           ·linarith only[b,f10,jW,c,e,f35,f37,f3_1,f6_1,f9,d,g2_1,z,wl]
         ·obtain wm|wm:=lt_or_ge t 3
          ·linarith only[f13,f6,d,wm]
          ·linarith only[b,f10,jW,kI,c,e,f4_1,f6_1,f9,d,wm]
         ·linarith only[b,f10,f13,kI,c,f33,f4_1,f6_1,f9,d,z,A]
         ·linarith only[b,f10,oK,jW,f19,e,f4_1,f9,d,q]
         ·linarith only[f19,d]
         ·linarith only[c,d]
  ·obtain g|g|g|g|g|g|g|g:=g
   ·obtain wn|wn:=lt_or_ge t 1
    ·linarith only[b,f10,f13,oK,jW,f19,g,f5,f6,f9,wn]
    ·linarith only[b,f10,f13,jW,e,g,f4_1,f5,f6_1,f9,wn]
   ·linarith only[f13,f19,g,f6,f7]
   ·obtain G|G:=lt_or_ge t 1
    ·obtain wo|wo:=lt_or_ge τ 1
     ·linarith only[b,f10,f13,oK,jW,f19,f5,f6,f9,G,wo]
     ·linarith only[oK,g,f7,wo]
    ·obtain f|f|f|⟨f,k⟩:=f
     ·linarith only[b,f10,jW,f19_1,f,e,f4_1,f5,f6_1,f9,G]
     ·obtain c|c:=c
      ·linarith only[b,f10,jW,f19_1,c,e,f4_1,f5,f6_1,f9,G]
      ·obtain wp|wp:=lt_or_ge x5 1
       ·linarith only[f34_1,G,wp]
       ·linarith only[b,f10,jW,c,f,f34,g,f4_1,f6_1,f8,f9,wp]
     ·linarith only[b,f10,oK,jW,f19_1,f,e,g,f6_1,f9,G]
     ·linarith only[oK,f,g,f8]
   ·linarith only[oK,f19,g,f7,f8]
   ·linarith only[f13,f19_1,g,f6,f7,f8]
   ·linarith only[f13,oK,f19,g,f6,f7,f8]
   ·obtain c|c:=c
    ·obtain wq|wq:=lt_or_ge t 1
     ·linarith only[b,f10,f13,oK,jW,f19,c,f5,f6,f9,wq]
     ·linarith only[b,f10,f13,jW,c,e,f4_1,f5,f6_1,f9,wq]
    ·obtain O|O:=lt_or_ge x7 0
     ·linarith only[f37_1,g,O]
     ·obtain o|o:=lt_or_ge a 3
      ·obtain B|B:=lt_or_ge x1 1
       ·obtain K|K:=lt_or_ge t 1
        ·linarith only[b,f10,f13,oK,jW,f19,f35,f37,f5,f6,f9,O,K]
        ·obtain f|f|f|⟨f,k⟩:=f
         ·linarith only[b,f10,oK,jW,c,f,f4_1,f6_1,f9,g2_1,B,K]
         ·obtain wr|wr:=lt_or_ge x4 0
          ·linarith only[b,f10,jW,c,f,f3,f33_1,f35,g,f4_1,f6_1,f9,B,wr]
          ·obtain ws|ws:=lt_or_ge x5 1
           ·linarith only[f34_1,K,ws]
           ·linarith only[b,f10,jW,c,f,f33,f34,f4_1,f6_1,f9,g2_1,B,wr,ws]
         ·linarith only[b,f10,oK,jW,c,f,f3,f35,g,f6_1,f9,B,K]
         ·linarith only[oK,f,f8,o]
       ·obtain wt|wt:=lt_or_ge x4 0
        ·linarith only[b,f10,kI,f19,e,f33_1,f35,f37,f3_1,f6_1,f9,O,o,B,wt]
        ·linarith only[b,f10,f13,jW,c,e,f33,f3_1,f9,o,B,wt]
      ·obtain v|v:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,o,v]
       ·obtain C|C:=lt_or_ge x4 0
        ·obtain wV|wV:=lt_or_ge F 1
         ·linarith only[oK,kI,f19,f33_1,o,C,wV]
         ·obtain wu|wu:=lt_or_ge x2 2
          ·linarith only[f11_1,oK,f19,f33_1,o,C,wu]
          ·linarith only[b,f10,f11,f13,kI,c,e,f35,g,f4_1,f6_1,f9,wu]
        ·obtain d|d|d|d|d|d|d|d|d|d:=d
         ·linarith only[b,f10,jW,c,e,f4_1,f6_1,f9,d,o,v]
         ·linarith only[b,f10,f13,kI,c,e,f33,f4_1,f9,d,C]
         ·linarith only[d,v]
         ·linarith only[b,f10,jW,kI,c,e,f33,f4_1,f6_1,f9,d,C]
         ·obtain wv|wv:=lt_or_ge x7 1
          ·obtain ww|ww:=lt_or_ge τ 2
           ·linarith only[f19,e,f37_1,h,f6,o,v,wv,ww]
           ·linarith only[b,f10,kI,c,f33,f3_1,f6_1,f9,d,g2_1,v,C,ww]
          ·linarith only[b,f10,jW,c,e,f35,f37,f3_1,f6_1,f9,d,g2_1,v,wv]
         ·obtain wx|wx:=lt_or_ge t 3
          ·linarith only[f13,f6,d,wx]
          ·linarith only[b,f10,jW,kI,c,e,f4_1,f6_1,f9,d,wx]
         ·linarith only[b,f10,f13,kI,c,f33,f4_1,f6_1,f9,d,v,C]
         ·linarith only[b,f10,oK,jW,f19,e,f4_1,f9,d,o]
         ·linarith only[f19,d]
         ·linarith only[c,d]
   ·obtain l|l:=lt_or_ge t 1
    ·obtain P|P:=lt_or_ge x3 1
     ·obtain Q|Q:=lt_or_ge x4 (-1)
      ·obtain wW|wW:=lt_or_ge F 1
       ·linarith only[oK,kI,f19,f33_1,f7,Q,wW]
       ·obtain wy|wy:=lt_or_ge τ 3
        ·linarith only[oK,f19,f33_1,f7,Q,wy]
        ·linarith only[f12_1,f19,e,f6,l,P,wy]
      ·obtain wz|wz:=lt_or_ge x7 0
       ·linarith only[f13,f19,f33,h,g,f6,f7,Q,wz]
       ·linarith only[b,f10,f13,jW,f35,f37,f5,f6,f7,f9,g9,gC,l,wz]
     ·obtain R|R:=lt_or_ge x2 3
      ·obtain j|j|j:=j
       ·linarith only[b,f10,f12,f13,kI,j,f5,f6,f7,f9,l,P]
       ·linarith only[f11_1,j,R]
       ·linarith only[b,f10,f11_1,f12,f13,j,f5,f6,f7,f9,l,P,R]
      ·obtain S|S:=lt_or_ge x7 (-2)
       ·obtain w|w|w:=w
        ·linarith only[f13,oK,w,f19,h,g,f6,f7,S]
        ·linarith only[b,f10,f13,oK,kI,w,f19,f5,f6,f9,l]
        ·linarith only[b,f10,f13,oK,w,f19,h,g,f5,f6,f9,l,S]
       ·linarith only[b,f10,f11,f13,kI,f35,f37,f5,f6,f7,f9,l,R,S]
    ·obtain c|c:=c
     ·linarith only[b,f10,jW,f19_1,c,e,f4_1,f5,f6_1,f9,l]
     ·obtain f|f|f|⟨f,k⟩:=f
      ·linarith only[b,f10,oK,jW,c,f,e,f4_1,f6_1,f9,l]
      ·obtain p|p:=lt_or_ge x5 1
       ·linarith only[f34_1,l,p]
       ·obtain r|r:=lt_or_ge x1 1
        ·linarith only[b,f10,jW,kI,c,f,f34,f4_1,f6_1,f9,g2_1,p,r]
        ·obtain D|D:=lt_or_ge x4 0
         ·obtain wX|wX:=lt_or_ge F 1
          ·linarith only[kI,f19,f,f33_1,g2,r,D,wX]
          ·obtain T|T:=lt_or_ge x2 2
           ·linarith only[f11_1,f19,f,f33_1,g2,r,D,T]
           ·obtain j|j|j:=j
            ·linarith only[f11,j,T]
            ·linarith only[b,f10,kI,j,c,e,f34,f3_1,f4_1,f6_1,f9,p,r]
            ·linarith only[b,f10,f11,j,c,e,f34,f3_1,f4_1,f6_1,f9,p,r,T]
         ·obtain d|d|d|d|d|d|d|d|d|d:=d
          ·linarith only[b,f10,jW,c,e,f34,f3_1,f4_1,f6_1,f9,d,p,r]
          ·linarith only[b,f10,f13,kI,c,e,f33,f4_1,f9,d,D]
          ·linarith only[f34,d,p]
          ·linarith only[b,f10,jW,kI,c,e,f33,f4_1,f6_1,f9,d,D]
          ·obtain wA|wA:=lt_or_ge x7 1
           ·linarith only[f33,f34,h,g,p,D,wA]
           ·linarith only[b,f10,jW,f19,e,f34,f35,f37,f3_1,f6_1,f9,d,p,r,wA]
          ·obtain wB|wB:=lt_or_ge t 3
           ·linarith only[f13,f6,d,wB]
           ·linarith only[b,f10,jW,kI,c,e,f4_1,f6_1,f9,d,wB]
          ·linarith only[b,f10,f13,kI,c,f33,f34,f4_1,f6_1,f9,d,p,D]
          ·linarith only[b,f10,jW,f19,f,e,f3_1,f4_1,f9,d,r]
          ·linarith only[f19,d]
          ·linarith only[c,d]
      ·obtain wC|wC:=lt_or_ge x5 1
       ·linarith only[f34_1,l,wC]
       ·linarith only[b,f10,oK,jW,kI,c,f,e,f34,f6_1,f9,wC]
      ·linarith only[b,f10,oK,jW,f19,f,e,f4_1,f9,g9,gC]
 ·obtain c|c:=c
  ·obtain L|L:=lt_or_ge x5 1
   ·linarith only[b,f10,f111,f114_1,f13,oK,jW,f19,c,f5,f9,L]
   ·obtain wD|wD:=lt_or_ge x7 1
    ·linarith only[b,f10,jW,f19,c,e,f34,f5,f6_1,f9,g8_1,L,wD]
    ·obtain U|U:=lt_or_ge x3 0
     ·obtain V|V:=lt_or_ge x4 2
      ·linarith only[f12_1,f19,e,f33_1,f34,f6_1,f8,L,U,V]
      ·obtain W|W:=lt_or_ge x5 2
       ·linarith only[f12_1,f13,f33,f34_1,f6,f8,U,V,W]
       ·obtain wY|wY:=lt_or_ge x7 2
        ·linarith only[f33,f34,g8_1,V,W,wY]
        ·obtain M|M:=lt_or_ge ρ (-2)
         ·obtain wZ|wZ:=lt_or_ge x3 (-1)
          ·obtain w0|w0:=lt_or_ge x1 4
           ·linarith only[f13,f19_1,e,f8,g2_1,M,w0]
           ·obtain wE|wE:=lt_or_ge x5 3
            ·linarith only[f13,f19,e,f34_1,f6,f8,M,wE]
            ·linarith only[b,f10,f13,jW,f19_1,e,f34,f4_1,f6_1,f8,f9,wE]
          ·linarith only[f12,M,wZ]
         ·linarith only[b,f10,jW,f19_1,c,e,f34,f4_1,f6_1,f9,W,M]
     ·linarith only[b,f10,f12,jW,f19_1,c,f34,f4_1,f6_1,f9,g8,L,wD,U]
  ·obtain wF|wF:=lt_or_ge t 1
   ·linarith only[b,f10,f13,oK,jW,f19,e,f5,f6,f9,wF]
   ·obtain wG|wG:=lt_or_ge x1 1
    ·linarith only[b,f10,jW,c,f3,e,f4_1,f6_1,f8,f9,wF,wG]
    ·obtain wH|wH:=lt_or_ge t 2
     ·linarith only[b,f10,f111,f13,jW,f19,e,f3_1,f9,g9,gC,wG,wH]
     ·obtain wI|wI:=lt_or_ge x1 2
      ·linarith only[b,f10,jW,c,e,f3_1,f6_1,f9,g2_1,g9,gC,wH,wI]
      ·obtain wJ|wJ:=lt_or_ge t 3
       ·linarith only[b,f10,f111,f13,jW,f19,e,f3_1,f9,g9,gC,wI,wJ]
       ·obtain wK|wK:=lt_or_ge x1 3
        ·linarith only[b,f10,jW,c,e,f3_1,f6_1,f9,g2_1,g9,gC,wJ,wK]
        ·obtain wL|wL:=lt_or_ge t 4
         ·linarith only[b,f10,f111,f13,jW,f19,e,f3_1,f9,g9,gC,wK,wL]
         ·linarith only[b,f10,f13,jW,c,e,f4_1,f6_1,f8,f9,wL]
 ·obtain c|c:=c
  ·obtain wM|wM:=lt_or_ge x5 1
   ·linarith only[b,f10,f111,f114_1,f13,oK,jW,f19,c,f5,f9,wM]
   ·obtain wN|wN:=lt_or_ge x3 0
    ·obtain wO|wO:=lt_or_ge x4 2
     ·linarith only[f12_1,e,f33_1,f8,wN,wO]
     ·linarith only[b,f10,f13,jW,f19_1,e,f33,f4_1,f8,f9,wO]
    ·linarith only[b,f10,f12,jW,f19_1,c,f34,f4_1,f5,f6_1,f9,wM,wN]
  ·obtain wP|wP:=lt_or_ge t 1
   ·linarith only[b,f10,f13,oK,jW,e,f5,f6,f9,g9,gC,wP]
   ·obtain wQ|wQ:=lt_or_ge x1 1
    ·linarith only[b,f10,jW,c,f3,e,f4_1,f6_1,f9,g9,gC,wP,wQ]
    ·linarith only[b,f10,f13,jW,c,e,f3_1,f4_1,f9,g9,gC,wQ]
lemma iwe{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158310*(y)-1934845*(τ)+2633227*(Ce 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))+0:=by
 have e:=ivq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzq s d b c)
 linarith only[e]
lemma iKS{j:ℕ}(d:2<=j):
 a9E ⟨258142,1934864,0,-158310,-1934845,2633227,0⟩ bhS 2 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=iwa s c b d
  norm_num[bhS,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwb s c b d
  norm_num[bhS,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwc s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[bhS,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iwd s c b d
  norm_num[bhS,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwe s c b d
  norm_num[bhS,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma iK2{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(e:4*U<=W+n0+n1)
 (paid:bhS.total
  ((⟨258142,1934864,0,-158310,-1934845,2633227,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado bhS
   3999980 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[bhS,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,e]
def bhT:tK:=⟨5093669,2177929,393693,314632,5679,728414,426875⟩
lemma ivr(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ)(hh:cuD H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=2441952*H+1558048*a+5679*i+426875*m-314632*x0+3220957*xC-305243*y+3895120*ρ-3999982*τ+5093669:=by
 obtain⟨_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,e,⟨f19,f19_1⟩,f20,h,_,c,⟨f27,f27_1⟩,_,⟨f29,f29_1⟩,_,_,_,g,f,d,_,⟨_,f110_1⟩,⟨f111,_⟩,f112,⟨f113,f113_1⟩,⟨f114,f114_1⟩,_,j,_,_,_,⟨g1,g1_1⟩,_,_,_,⟨g5,_⟩,_,_,_,⟨_,g9_1⟩⟩:=hh
 by_contra! w3
 have b:0 <=-2441952*H-1558048*a-5679*i-426875*m+314632*x0-3220957*xC+305243*y-3895120*ρ+3999982*τ-5093670:=by clear*-w3;omega
 obtain c|c|c:=c
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·linarith only[b,f10,f13,oK,jW,f20_1,c,f4_1,f9]
  ·linarith only[f20,c]
 ·obtain g|g|g|g|g|g|g|g:=g
  ·linarith only[b,f10,f13,jW,f19_1,c,g,f4_1,f5,f9]
  ·linarith only[f13,f19,g,f6,f7]
  ·linarith only[b,f10,f13,jW,f19_1,c,g,f5,f7,f9]
  ·linarith only[f112,f19,c,g,f7]
  ·linarith only[b,f10,f13,jW,f19_1,c,g,f5,f6,f7,f9]
  ·linarith only[f112,f13,f19,c,g,f6,f7]
  ·obtain f|f|f|f|f|f|f|f:=f
   ·linarith only[b,f10,f13,jW,f19_1,c,f,f4_1,f5,f9]
   ·linarith only[f13,f19,f,f6,f7]
   ·linarith only[b,f10,f13,jW,f19_1,c,f,f5,f7,f9]
   ·linarith only[f112,f19,c,f,f7]
   ·linarith only[b,f10,f13,jW,f19_1,c,f,f5,f6,f7,f9]
   ·linarith only[f112,f13,c,g,f,f6,f7]
   ·obtain h1|h1:=lt_or_ge x4 0
    ·linarith only[f29_1,f,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[b,f10,f114_1,f13,jW,f19_1,c,f27,f,f5,f6,f9,h2]
     ·obtain h3|h3:=lt_or_ge x8 2
      ·linarith only[b,f10,f114,jW,kI,f19_1,c,f4_1,f6_1,f9,g1_1,h2,h3]
      ·obtain h|h|h|h:=h
       ·linarith only[b,f10,f13,jW,f19_1,h,c,f4_1,f9,g1,h3]
       ·obtain h4|h4:=lt_or_ge ρ 0
        ·obtain h5|h5:=lt_or_ge x2 0
         ·obtain h6|h6:=lt_or_ge x6 2
          ·linarith only[b,f10,f114_1,f12_1,f13,jW,f19,h,f4_1,f6,f9,h5,h6]
          ·linarith only[b,f10,f114,f13,jW,kI,f19_1,h,f4_1,f6_1,f9,h6]
         ·linarith only[f12,h4,h5]
        ·obtain e|e|e:=e
         ·obtain h7|h7:=lt_or_ge x1 2
          ·linarith only[b,f10,f11_1,f13,jW,f19_1,f4,f9,g1,h3,h4,h7]
          ·linarith only[f11,e,h7]
         ·linarith only[b,f10,f13,kI,e,f19_1,h,f27,f,f4_1,f6_1,f9]
         ·linarith only[b,f10,f114,f13,e,f19_1,g,f6_1,f9,g1,h2,h3,h4]
       ·linarith only[b,f10,f13,jW,f19_1,h,c,f4_1,f9,g1,h3]
       ·linarith only[b,f10,f13,jW,f19_1,h,c,f4,f9,g1,h3]
   ·obtain h8|h8:=lt_or_ge x3 0
    ·linarith only[f27_1,g,h8]
    ·obtain h9|h9:=lt_or_ge x6 1
     ·linarith only[b,f10,f114_1,f13,jW,f19_1,c,g,f5,f6,f9,h9]
     ·obtain p|p:=lt_or_ge x8 2
      ·linarith only[b,f10,f114,jW,kI,f19_1,c,f4_1,f6_1,f9,g1_1,p,h9]
      ·obtain h|h|h|h:=h
       ·linarith only[b,f10,f13,jW,f19_1,h,c,f4_1,f9,g1,p]
       ·obtain G|G:=lt_or_ge ρ 0
        ·obtain wf|wf:=lt_or_ge x2 0
         ·obtain wg|wg:=lt_or_ge x6 2
          ·linarith only[b,f10,f114_1,f12_1,f13,jW,f19,h,f4_1,f6,f9,wf,wg]
          ·linarith only[b,f10,f114,f13,jW,kI,f19_1,h,f4_1,f6_1,f9,wg]
         ·linarith only[f12,G,wf]
        ·obtain e|e|e:=e
         ·obtain wh|wh:=lt_or_ge x1 2
          ·linarith only[b,f10,f11_1,f13,jW,f19_1,f4,f9,g1,p,G,wh]
          ·linarith only[f11,e,wh]
         ·linarith only[b,f10,f13,kI,e,f19_1,h,g,f4_1,f6_1,f9]
         ·linarith only[b,f10,f114,f13,e,f19_1,g,f6_1,f9,g1,p,G,h9]
       ·linarith only[b,f10,f13,jW,f19_1,h,c,f4_1,f9,g1,p]
       ·linarith only[b,f10,f13,jW,f19_1,h,c,f4,f9,g1,p]
  ·obtain f|f|f|f|f|f|f|f:=f
   ·linarith only[b,f10,f13,jW,f19_1,c,f,f4_1,f5,f9]
   ·linarith only[f13,f19,f,f6,f7]
   ·linarith only[b,f10,f13,jW,f19_1,c,f,f5,f7,f9]
   ·linarith only[f112,f19,c,f,f7]
   ·linarith only[b,f10,f13,jW,f19_1,c,f,f5,f6,f7,f9]
   ·linarith only[f112,f13,f19,c,f,f6,f7]
   ·obtain wi|wi:=lt_or_ge x4 0
    ·linarith only[f29_1,f,wi]
    ·obtain A|A:=lt_or_ge x6 1
     ·linarith only[b,f10,f114_1,f13,jW,f19_1,c,f27,f29,f5,f6,f9,wi,A]
     ·obtain q|q:=lt_or_ge x8 2
      ·linarith only[b,f10,f114,jW,kI,f19_1,c,f4_1,f6_1,f9,g1_1,A,q]
      ·obtain h|h|h|h:=h
       ·linarith only[b,f10,f13,jW,f19_1,h,c,f4_1,f9,g1,q]
       ·obtain I|I:=lt_or_ge ρ 0
        ·obtain wj|wj:=lt_or_ge x2 0
         ·obtain wk|wk:=lt_or_ge x6 2
          ·linarith only[b,f10,f114_1,f12_1,f13,jW,f19,h,f4_1,f6,f9,wj,wk]
          ·linarith only[b,f10,f114,f13,jW,kI,f19_1,h,f4_1,f6_1,f9,wk]
         ·linarith only[f12,I,wj]
        ·obtain e|e|e:=e
         ·obtain wl|wl:=lt_or_ge x1 2
          ·linarith only[b,f10,f11_1,f13,jW,f19_1,f4,f9,g1,q,I,wl]
          ·linarith only[f11,e,wl]
         ·linarith only[b,f10,f13,kI,e,f19_1,h,f27,f,f4_1,f6_1,f9]
         ·linarith only[b,f10,f114,f13,e,f19_1,f27,f,f6_1,f9,g1,A,q,I]
       ·linarith only[b,f10,f13,jW,f19_1,h,c,f4_1,f9,g1,q]
       ·linarith only[b,f10,f114,f13,jW,f19_1,h,c,f6_1,f9,g1,A,q]
   ·obtain J|J:=lt_or_ge t 1
    ·obtain B|B:=lt_or_ge x4 0
     ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·linarith only[f13,f19,f20,c,g,f,f6,f7,B]
      ·obtain e|e|e:=e
       ·linarith only[f13,e,f20_1,c,g,f,f6,f7,B]
       ·obtain wm|wm:=lt_or_ge x1 3
        ·linarith only[f11_1,e,wm]
        ·linarith only[b,f10,f11,f13,kI,f19_1,c,f5,f6,f9,J,wm]
       ·linarith only[b,f10,f13,e,f20_1,c,g,f,f5,f6,f7,f9,B]
     ·linarith only[b,f10,f13,jW,f19_1,c,f27,f29,f5,f6,f9,J,B]
    ·obtain C|C:=lt_or_ge x6 1
     ·linarith only[f114_1,J,C]
     ·obtain l|l:=lt_or_ge x8 2
      ·linarith only[b,f10,f114,jW,kI,f19_1,c,f4_1,f6_1,f9,g1_1,C,l]
      ·obtain h|h|h|h:=h
       ·linarith only[b,f10,f13,jW,f19_1,h,c,f4_1,f9,g1,l]
       ·obtain D|D:=lt_or_ge x4 1
        ·obtain e|e|e:=e
         ·linarith only[b,f10,f114,kI,e,f19,c,g,f,f6_1,f9,g1,C,l,D]
         ·linarith only[b,f10,f13,kI,e,f19_1,h,c,f9,g1,l]
         ·linarith only[b,f10,f114,f13,e,f19_1,c,g,f,f6_1,f9,g1,C,l,D]
        ·obtain w4|w4:=lt_or_ge x2 0
         ·obtain wn|wn:=lt_or_ge x6 2
          ·linarith only[b,f10,f114_1,f13,jW,f19_1,c,f27,f29,f6,f9,g1,l,D,wn]
          ·linarith only[b,f10,f114,f13,jW,kI,f19_1,h,f4_1,f6_1,f9,wn]
         ·linarith only[b,f10,f12,f13,jW,kI,f19_1,f27,f29,f6_1,f9,g1,l,D,w4]
       ·linarith only[b,f10,f13,jW,f19_1,h,c,f4_1,f9,g1,l]
       ·linarith only[b,f10,f13,jW,f19_1,h,c,f4,f9,g1,l]
 ·obtain g|g|g|g|g|g|g|g:=g
  ·linarith only[b,f10,f13,oK,jW,f19_1,c,g,f5,f9]
  ·linarith only[f13,f19,g,f6,f7]
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·linarith only[b,f10,f13,jW,f20,f20_1,c,f5,f7,f9]
   ·linarith only[oK,f20,g,f7]
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·linarith only[b,f10,f13,oK,jW,f20,f20_1,c,f5,f9]
   ·linarith only[oK,f20,f20_1,g,f7]
  ·linarith only[b,f10,f13,jW,f19_1,c,g,f5,f6,f7,f9]
  ·linarith only[b,f10,f13,jW,f19,c,g,f5,f6,f7,f9]
  ·obtain f|f|f|f|f|f|f|f:=f
   ·linarith only[b,f10,f13,oK,jW,f19_1,c,f,f5,f9]
   ·linarith only[f13,f19,f,f6,f7]
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[b,f10,f13,jW,f20,f20_1,c,g,f5,f6_1,f9]
    ·linarith only[oK,f20,f,f7]
   ·linarith only[b,f10,f112,oK,jW,g,f,f5,f6_1,f7,f9]
   ·linarith only[b,f10,f13,jW,f19_1,c,f,f5,f6,f7,f9]
   ·linarith only[f112,f13,oK,g,f,f6,f7]
   ·obtain d|d|d|d|d|d|d|d|d|d:=d
    ·obtain wo|wo:=lt_or_ge x1 1
     ·linarith only[b,f10,f110_1,f13,oK,jW,f19_1,c,f5,f9,wo]
     ·linarith only[f11,d,wo]
    ·obtain K|K:=lt_or_ge x1 2
     ·linarith only[f11_1,d,K]
     ·obtain e|e|e:=e
      ·linarith only[f11,e,K]
      ·linarith only[b,f10,f13,kI,e,f19_1,c,f27,f,f4_1,f6_1,f9]
      ·linarith only[b,f10,f11,f13,e,f19_1,c,f27,f,f4_1,f6_1,f9,K]
    ·obtain w5|w5:=lt_or_ge x4 0
     ·linarith only[f29_1,f,w5]
     ·obtain w6|w6:=lt_or_ge x5 0
      ·linarith only[f113_1,g,d,w6]
      ·obtain wp|wp:=lt_or_ge x6 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,f27,f,f5,f6_1,f9]
        ·linarith only[b,f10,f114_1,f13,jW,f19_1,f20,g,f5,f6,f9,wp]
       ·linarith only[f114,d,wp]
    ·obtain w7|w7:=lt_or_ge x4 1
     ·linarith only[b,f10,f13,kI,f19_1,c,f27_1,f29_1,f4_1,f6_1,f9,d,w7]
     ·obtain wq|wq:=lt_or_ge x6 2
      ·linarith only[f114_1,d,wq]
      ·linarith only[b,f10,f114,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,wq]
    ·obtain w8|w8:=lt_or_ge x4 0
     ·linarith only[f29_1,f,w8]
     ·obtain L|L:=lt_or_ge x5 0
      ·obtain wr|wr:=lt_or_ge x8 1
       ·linarith only[b,f10,f113_1,oK,jW,f19_1,g,f4_1,f6_1,f9,g1_1,L,wr]
       ·linarith only[b,f10,f113_1,kI,f19_1,c,g,f6_1,f9,d,g1,L,wr]
      ·obtain ws|ws:=lt_or_ge x6 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,g,f5,f6_1,f9]
        ·linarith only[b,f10,f111,f114_1,f13,jW,f19_1,f20,g,f5,f9,ws]
       ·linarith only[b,f10,f113,f114,jW,f19_1,c,f4_1,f6_1,f9,d,L,ws]
    ·obtain M|M:=lt_or_ge x8 2
     ·linarith only[f19_1,d,g9_1,M]
     ·obtain N|N:=lt_or_ge ρ 0
      ·obtain wt|wt:=lt_or_ge x2 0
       ·obtain wu|wu:=lt_or_ge x6 2
        ·linarith only[b,f10,f114_1,f12_1,f13,jW,f19,c,f4_1,f6,f9,wt,wu]
        ·linarith only[b,f10,f114,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,wu]
       ·linarith only[f12,N,wt]
      ·obtain e|e|e:=e
       ·obtain wv|wv:=lt_or_ge x1 2
        ·linarith only[b,f10,f11_1,f13,jW,f19_1,f9,d,g1,M,N,wv]
        ·linarith only[f11,e,wv]
       ·linarith only[b,f10,f13,kI,e,f19_1,c,f27,f,f4_1,f6_1,f9]
       ·linarith only[b,f10,f13,e,f19_1,g,f6_1,f9,d,g1,M,N]
    ·linarith only[b,f10,f13,jW,kI,f19_1,g,f4_1,f6_1,f9,d]
    ·obtain ww|ww:=lt_or_ge x2 0
     ·obtain wx|wx:=lt_or_ge x6 2
      ·linarith only[b,f10,f114_1,f12_1,f13,jW,f19,c,f4_1,f6,f9,ww,wx]
      ·linarith only[b,f10,f114,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,wx]
     ·linarith only[f12,d,ww]
    ·linarith only[f19,d]
    ·linarith only[f19_1,d]
   ·obtain d|d|d|d|d|d|d|d|d|d:=d
    ·obtain wy|wy:=lt_or_ge x1 1
     ·linarith only[b,f10,f110_1,f13,oK,jW,f19_1,c,f5,f9,wy]
     ·linarith only[f11,d,wy]
    ·obtain O|O:=lt_or_ge x1 2
     ·linarith only[f11_1,d,O]
     ·obtain e|e|e:=e
      ·linarith only[f11,e,O]
      ·linarith only[b,f10,f13,kI,e,f19_1,c,g,f4_1,f6_1,f9]
      ·linarith only[b,f10,f11,f13,e,f19_1,c,g,f4_1,f6_1,f9,O]
    ·obtain wz|wz:=lt_or_ge x3 0
     ·linarith only[f27_1,g,wz]
     ·obtain w9|w9:=lt_or_ge x5 0
      ·linarith only[f113_1,g,d,w9]
      ·obtain wA|wA:=lt_or_ge x6 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,g,f5,f6_1,f9]
        ·linarith only[b,f10,f114_1,f13,jW,f19_1,f20,f27,f5,f6,f9,wz,wA]
       ·linarith only[f114,d,wA]
    ·obtain wB|wB:=lt_or_ge x6 2
     ·linarith only[f114_1,d,wB]
     ·linarith only[b,f10,f114,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,wB]
    ·obtain E|E:=lt_or_ge x3 0
     ·linarith only[f27_1,g,E]
     ·obtain P|P:=lt_or_ge x5 0
      ·obtain wC|wC:=lt_or_ge x8 1
       ·linarith only[b,f10,f113_1,oK,jW,f19_1,g,f4_1,f6_1,f9,g1_1,P,wC]
       ·linarith only[b,f10,f113_1,kI,f19_1,c,f27,f6_1,f9,d,g1,E,P,wC]
      ·obtain wD|wD:=lt_or_ge x6 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,f27,f5,f6_1,f9,E]
        ·linarith only[b,f10,f111,f114_1,f13,jW,f19_1,f20,f27,f5,f9,E,wD]
       ·linarith only[b,f10,f113,f114,jW,f19_1,c,f4_1,f6_1,f9,d,P,wD]
    ·obtain Q|Q:=lt_or_ge x8 2
     ·linarith only[f19_1,d,g9_1,Q]
     ·obtain R|R:=lt_or_ge ρ 0
      ·obtain wE|wE:=lt_or_ge x2 0
       ·obtain wF|wF:=lt_or_ge x6 2
        ·linarith only[b,f10,f114_1,f12_1,f13,jW,f19,c,f4_1,f6,f9,wE,wF]
        ·linarith only[b,f10,f114,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,wF]
       ·linarith only[f12,R,wE]
      ·obtain e|e|e:=e
       ·obtain wG|wG:=lt_or_ge x1 2
        ·linarith only[b,f10,f11_1,f13,jW,f19_1,f9,d,g1,Q,R,wG]
        ·linarith only[f11,e,wG]
       ·linarith only[b,f10,f13,kI,e,f19_1,c,g,f4_1,f6_1,f9]
       ·linarith only[b,f10,f13,e,f19_1,g,f6_1,f9,d,g1,Q,R]
    ·linarith only[b,f10,f13,jW,kI,f19_1,g,f4_1,f6_1,f9,d]
    ·obtain wH|wH:=lt_or_ge x2 0
     ·obtain wI|wI:=lt_or_ge x6 2
      ·linarith only[b,f10,f114_1,f12_1,f13,jW,f19,c,f4_1,f6,f9,wH,wI]
      ·linarith only[b,f10,f114,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,wI]
     ·linarith only[f12,d,wH]
    ·linarith only[f19,d]
    ·linarith only[f19_1,d]
  ·obtain f|f|f|f|f|f|f|f:=f
   ·linarith only[b,f10,f13,oK,jW,f19_1,c,f,f5,f9]
   ·linarith only[f13,f19,f,f6,f7]
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[b,f10,f13,jW,f20,f20_1,c,f5,f7,f9]
    ·linarith only[oK,f20,f,f7]
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[b,f10,f13,oK,jW,f20,f20_1,c,f5,f9]
    ·linarith only[oK,f20,f20_1,f,f7]
   ·linarith only[b,f10,f13,jW,f19_1,c,f,f5,f6,f7,f9]
   ·linarith only[b,f10,f13,jW,f19,c,f,f5,f6,f7,f9]
   ·obtain d|d|d|d|d|d|d|d|d|d:=d
    ·obtain wJ|wJ:=lt_or_ge x1 1
     ·linarith only[b,f10,f110_1,f13,oK,jW,f19_1,c,f5,f9,wJ]
     ·linarith only[f11,d,wJ]
    ·obtain S|S:=lt_or_ge x1 2
     ·linarith only[f11_1,d,S]
     ·obtain e|e|e:=e
      ·linarith only[f11,e,S]
      ·linarith only[b,f10,f13,kI,e,f19_1,c,f27,f,f4_1,f6_1,f9]
      ·linarith only[b,f10,f11,f13,e,f19_1,c,f27,f,f4_1,f6_1,f9,S]
    ·obtain xa|xa:=lt_or_ge x4 0
     ·linarith only[f29_1,f,xa]
     ·obtain wK|wK:=lt_or_ge x5 0
      ·linarith only[f113_1,f27,f,d,wK]
      ·obtain T|T:=lt_or_ge x3 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,f27,f,f5,f6_1,f9]
        ·linarith only[b,f10,f113,f13,jW,f19_1,f20,g,f5,f6,f9,wK,T]
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,f27,f4_1,f6_1,f9,T]
        ·linarith only[b,f10,f13,jW,f19_1,f20,f27,f4_1,f6,f9,d,T]
    ·obtain wL|wL:=lt_or_ge x3 3
     ·obtain wM|wM:=lt_or_ge x4 1
      ·linarith only[b,f10,f13,kI,f19_1,c,f29_1,g,f4_1,f6_1,f9,d,wM]
      ·obtain wN|wN:=lt_or_ge x5 1
       ·linarith only[b,f10,f113_1,f13,kI,f19_1,c,f27,f29,f4_1,f6_1,f9,wM,wN]
       ·linarith only[f113,g,d,wL,wN]
     ·linarith only[b,f10,f13,jW,kI,f19_1,c,f27,f4_1,f6_1,f9,wL]
    ·obtain xb|xb:=lt_or_ge x4 0
     ·linarith only[f29_1,f,xb]
     ·obtain U|U:=lt_or_ge x5 0
      ·obtain wO|wO:=lt_or_ge x8 1
       ·linarith only[b,f10,f113_1,oK,jW,f19_1,f27,f,f4_1,f6_1,f9,g1_1,U,wO]
       ·linarith only[b,f10,f113_1,kI,f19_1,c,f27,f,f6_1,f9,d,g1,U,wO]
      ·obtain V|V:=lt_or_ge x3 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,f27,f,f5,f6_1,f9]
        ·linarith only[b,f10,f113,f13,jW,f19_1,f20,g,f5,f6,f9,U,V]
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,f27,f4_1,f6_1,f9,V]
        ·linarith only[b,f10,f13,jW,f19_1,f20,f27,f4_1,f6_1,f9,d,V]
    ·obtain W|W:=lt_or_ge x8 2
     ·linarith only[f19_1,d,g9_1,W]
     ·obtain F|F:=lt_or_ge ρ 0
      ·obtain wP|wP:=lt_or_ge x2 0
       ·obtain wQ|wQ:=lt_or_ge x6 2
        ·linarith only[b,f10,f114_1,f12_1,f13,jW,f19,c,f4_1,f6,f9,wP,wQ]
        ·linarith only[b,f10,f114,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,wQ]
       ·linarith only[f12,F,wP]
      ·obtain e|e|e:=e
       ·obtain wR|wR:=lt_or_ge x1 2
        ·linarith only[b,f10,f11_1,f13,jW,f19_1,f9,d,g1,W,F,wR]
        ·linarith only[f11,e,wR]
       ·linarith only[b,f10,f13,kI,e,f19_1,c,f27,f,f4_1,f6_1,f9]
       ·linarith only[b,f10,f13,e,f19_1,f27,f,f6_1,f9,d,g1,W,F]
    ·linarith only[b,f10,f13,jW,kI,f19_1,f27,f,f4_1,f6_1,f9,d]
    ·obtain wS|wS:=lt_or_ge x2 0
     ·obtain wT|wT:=lt_or_ge x6 2
      ·linarith only[b,f10,f114_1,f12_1,f13,jW,f19,c,f4_1,f6,f9,wS,wT]
      ·linarith only[b,f10,f114,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,wT]
     ·linarith only[f12,d,wS]
    ·linarith only[f19,d]
    ·linarith only[f19_1,d]
   ·obtain s|s:=lt_or_ge x3 (-1)
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,oK,f19,f20,g,f6,f7,s]
     ·obtain wa|wa:=lt_or_ge ρ 1
      ·linarith only[oK,f20_1,c,g,f6,s,wa]
      ·obtain e|e|e:=e
       ·obtain wU|wU:=lt_or_ge x1 2
        ·linarith only[f11_1,f13,f20_1,g,f6,f7,s,wa,wU]
        ·linarith only[f11,e,wU]
       ·obtain wV|wV:=lt_or_ge x1 3
        ·linarith only[f11_1,e,wV]
        ·obtain wW|wW:=lt_or_ge x3 (-4)
         ·obtain wb|wb:=lt_or_ge x4 (-2)
          ·obtain j|j|j:=j
           ·linarith only[j,f13,oK,f20_1,g,f,f6,f7,wb]
           ·linarith only[b,f10,j,f13,kI,f19_1,c,f4,f5,f9]
           ·linarith only[b,f10,j,f13,oK,f20_1,g,f,f5,f6,f7,f9,wb]
          ·linarith only[f29,wW,wb]
         ·obtain wX|wX:=lt_or_ge t 1
          ·linarith only[b,f10,f11,f13,kI,f19_1,f27,f5,f6,f9,wV,wW,wX]
          ·obtain wY|wY:=lt_or_ge x6 1
           ·linarith only[f114_1,wX,wY]
           ·linarith only[b,f10,f114,f13,kI,f19_1,c,g,f4_1,f6_1,f9,s,wY]
       ·linarith only[b,f10,f13,oK,e,f19_1,f5,f7,f9,wa]
    ·obtain k|k:=lt_or_ge x4 0
     ·linarith only[f,s,k]
     ·obtain d|d|d|d|d|d|d|d|d|d:=d
      ·obtain wZ|wZ:=lt_or_ge x1 1
       ·linarith only[b,f10,f110_1,f13,oK,jW,f19_1,c,f5,f9,wZ]
       ·linarith only[f11,d,wZ]
      ·obtain wc|wc:=lt_or_ge x1 2
       ·linarith only[f11_1,d,wc]
       ·obtain e|e|e:=e
        ·linarith only[f11,e,wc]
        ·linarith only[b,f10,f13,kI,e,f19_1,c,f27,f29,f4_1,f6_1,f9,k]
        ·linarith only[b,f10,f11,f13,e,f19_1,c,f27,f29,f4_1,f6_1,f9,k,wc]
      ·obtain w0|w0:=lt_or_ge x5 0
       ·linarith only[f113_1,d,g5,k,w0]
       ·obtain wd|wd:=lt_or_ge x3 1
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f20,f20_1,c,f27,f29,f5,f6_1,f9,k]
         ·linarith only[b,f10,f113,f13,jW,f19_1,f20,g,f5,f6,f9,w0,wd]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f20,f20_1,c,f27,f4_1,f6_1,f9,wd]
         ·linarith only[b,f10,f13,jW,f19_1,f20,f27,f4_1,f6,f9,d,wd]
      ·obtain w1|w1:=lt_or_ge x3 3
       ·obtain w2|w2:=lt_or_ge x5 1
        ·linarith only[b,f10,f113_1,f13,kI,f19_1,c,f4_1,f6_1,f9,d,w2]
        ·linarith only[f113,g,d,w1,w2]
       ·linarith only[b,f10,f13,jW,kI,f19_1,c,f27,f4_1,f6_1,f9,w1]
      ·obtain we|we:=lt_or_ge x5 0
       ·obtain u|u:=lt_or_ge x8 1
        ·linarith only[b,f10,f113_1,oK,jW,f19_1,f27,f29,f4_1,f6_1,f9,g1_1,u,k,we]
        ·linarith only[b,f10,f113_1,kI,f19_1,c,f27,f29,f6_1,f9,d,g1,u,k,we]
       ·obtain r|r:=lt_or_ge x3 1
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f20,f20_1,c,f27,f29,f5,f6_1,f9,k]
         ·linarith only[b,f10,f113,f13,jW,f19_1,f20,g,f5,f6,f9,r,we]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f20,f20_1,c,f27,f4_1,f6_1,f9,r]
         ·linarith only[b,f10,f13,jW,f19_1,f20,f27,f4_1,f6_1,f9,d,r]
      ·obtain n|n:=lt_or_ge x8 2
       ·linarith only[f19_1,d,g9_1,n]
       ·obtain o|o:=lt_or_ge x4 1
        ·obtain e|e|e:=e
         ·linarith only[f13,e,f19,c,g,f,f6,d,o]
         ·linarith only[b,f10,f13,kI,e,f19_1,c,f27,f29,f4_1,f6_1,f9,k]
         ·linarith only[b,f10,f13,e,f19_1,c,g,f,f6,f9,d,g1,n,o]
        ·obtain v|v:=lt_or_ge x2 0
         ·obtain w|w:=lt_or_ge x6 2
          ·linarith only[b,f10,f114_1,f12_1,f13,jW,c,f27,f29,f6,f9,g1,n,o,v,w]
          ·linarith only[b,f10,f114,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,w]
         ·linarith only[b,f10,f12,f13,jW,kI,f19_1,f27,f29,f6_1,f9,g1,n,o,v]
      ·linarith only[b,f10,f13,jW,kI,f19_1,f27,f29,f4_1,f6_1,f9,d,k]
      ·obtain x|x:=lt_or_ge x2 0
       ·obtain z|z:=lt_or_ge x6 2
        ·linarith only[b,f10,f114_1,f12_1,f13,jW,f19,c,f4_1,f6,f9,x,z]
        ·linarith only[b,f10,f114,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,z]
       ·linarith only[f12,d,x]
      ·linarith only[f19,d]
      ·linarith only[f19_1,d]
lemma iwf{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=194756*((8*a+20*ρ-8*τ))+2441952*(H)-305243*(y)-2441934*(τ)+3220957*(Ce 2 τ)+5679*(i)+426875*(m)-314632*((a%2))+5093669:=by
 have e:=ivr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzm s d b c)
 linarith only[e]
lemma ivs(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ)(hh:cuE H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ):
 0<=2441952*H+1558048*a+5679*i+426875*m-314632*x0+3220957*xC-305243*y+3895120*ρ-3999982*τ+2177929:=by
 obtain⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,h,wi,⟨f19,f19_1⟩,f20,c,x,j,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,_,⟨f35,f35_1⟩,_,_,_,f,e,d,_,_,⟨f111,_⟩,_,_,⟨_,f114_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,⟨g3,_⟩,⟨g4,_⟩,_,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! zn
 have b:0 <=-2441952*H-1558048*a-5679*i-426875*m+314632*x0-3220957*xC+305243*y-3895120*ρ+3999982*τ-2177930:=by clear*-zn;omega
 obtain j|⟨j,l⟩:=j
 ·obtain c|c|c|c:=c
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain h1|h1:=lt_or_ge x5 0
    ·linarith only[f13,f19,c,j,f33_1,f6,f7,h1]
    ·obtain h2|h2:=lt_or_ge x6 0
     ·linarith only[f35_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge ρ 0
      ·obtain h4|h4:=lt_or_ge a 2
       ·linarith only[j,f8,h3,h4]
       ·obtain h5|h5:=lt_or_ge x1 1
        ·linarith only[g2_1,h4,h5]
        ·obtain h6|h6:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,h4,h6]
         ·obtain x|x:=x
          ·linarith only[c,x]
          ·obtain h7|h7:=lt_or_ge x6 1
           ·linarith only[b,f10,jW,f19,c,j,f32,f33_1,f35_1,f3_1,f6_1,f9,h5,h6,h7]
           ·obtain h8|h8:=lt_or_ge x3 2
            ·linarith only[b,f10,jW,f19,c,j,f31_1,f33,f35,f4_1,f6_1,f9,h7,h8]
            ·obtain h9|h9:=lt_or_ge x4 2
             ·linarith only[b,f10,f111,f114_1,f13,jW,f20_1,f3_1,f8,f9,g2_1,g4,h8,h9]
             ·obtain vv|vv:=lt_or_ge x6 2
              ·linarith only[f31,f32,g7_1,vv,h8,h9]
              ·obtain vw|vw:=lt_or_ge x3 3
               ·linarith only[b,f10,jW,f19,c,x,f31_1,f4_1,f6_1,f9,g7,vv,vw]
               ·obtain vx|vx:=lt_or_ge x1 5
                ·linarith only[b,f10,f13,jW,f20_1,f3,f31,f4_1,f8,f9,vw,vx]
                ·obtain u6|u6:=lt_or_ge x4 3
                 ·linarith only[f13,f19,f32_1,f6,g2,vx,u6]
                 ·obtain zo|zo:=lt_or_ge x5 7
                  ·linarith only[b,f10,jW,f19,c,x,f32,f33_1,f4_1,f6_1,f9,u6,zo]
                  ·obtain vy|vy:=lt_or_ge ρ (-5)
                   ·linarith only[b,f10,f13,jW,f20_1,c,x,f4_1,f9,vy]
                   ·linarith only[b,f10,f13,jW,f20_1,c,f32,f4_1,f6_1,f9,u6,vy]
      ·linarith only[b,f10,f13,jW,f20_1,c,f5,f6_1,f9,g7,h2,h3]
   ·linarith only[f20,c]
  ·obtain f|f|f|f|f|f|f|f:=f
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain vz|vz:=lt_or_ge ρ 0
     ·linarith only[b,f10,f13,jW,f20_1,c,f,f4_1,f9,vz]
     ·obtain vA|vA:=lt_or_ge t 0
      ·linarith only[f13,f19,f6,f7,vA]
      ·linarith only[b,f10,f13,jW,f20_1,f,f5,f6_1,f9,vz,vA]
    ·linarith only[f20,f]
   ·linarith only[f13,f19,f,f6,f7]
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain vB|vB:=lt_or_ge ρ 0
     ·linarith only[b,f10,jW,f20_1,c,f,f4_1,f8,f9,vB]
     ·obtain vC|vC:=lt_or_ge t 0
      ·linarith only[f13,f19,f6,f7,vC]
      ·linarith only[b,f10,f13,jW,f20,f20_1,f5,f6_1,f9,vB,vC]
    ·linarith only[f20,j,f,f7]
   ·linarith only[f19,j,f,f7,f8]
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[f13,f20_1,f,f6,f7,f8]
    ·linarith only[f13,f19_1,f20,f,f6,f7]
   ·linarith only[f13,f19,j,f,f6,f7,f8]
   ·obtain e|e|e|e|e|e|e|e:=e
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain vD|vD:=lt_or_ge x5 0
      ·linarith only[f33_1,f,vD]
      ·obtain vE|vE:=lt_or_ge x6 0
       ·linarith only[f35_1,vD,vE]
       ·obtain vF|vF:=lt_or_ge ρ 0
        ·linarith only[b,f10,f13,jW,f20_1,c,e,f4_1,f9,vF]
        ·linarith only[b,f10,f13,jW,f20_1,e,f5,f6_1,f9,g7,vE,vF]
     ·linarith only[f20,e]
    ·linarith only[f13,f19,e,f6,f7]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain u7|u7:=lt_or_ge x5 0
      ·linarith only[f33_1,f,u7]
      ·obtain zp|zp:=lt_or_ge x6 0
       ·linarith only[f35_1,u7,zp]
       ·obtain vG|vG:=lt_or_ge ρ 0
        ·linarith only[b,f10,jW,f20_1,c,e,f4_1,f8,f9,vG]
        ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f5,f6_1,f9,u7,vG]
     ·linarith only[f20,j,e,f7]
    ·linarith only[f19,j,e,f7,f8]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f20_1,e,f6,f7,f8]
     ·linarith only[f13,f19_1,f20,e,f6,f7]
    ·linarith only[f13,j,f,e,f6,f7,f8]
    ·obtain z|z:=lt_or_ge x1 1
     ·obtain zq|zq:=lt_or_ge x6 0
      ·linarith only[f35_1,e,zq]
      ·obtain y1|y1:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain vH|vH:=lt_or_ge ρ 0
         ·linarith only[f19,c,f6,f8,y1,vH]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,e,f5,f6_1,f9,vH]
        ·obtain vI|vI:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,vI]
         ·linarith only[b,f10,f11,f13,kI,f19_1,f33,e,f5,f6,f9,y1,vI]
       ·obtain vJ|vJ:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,j,f3,f31_1,f33,e,f4_1,f6_1,f9,z,vJ]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,j,f4_1,f6_1,f9,g2_1,z,y1]
         ·obtain vK|vK:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,vK]
          ·linarith only[b,f10,f11,kI,f19_1,f31,f4_1,f6_1,f9,g2_1,z,y1,vJ,vK]
     ·obtain E|E:=lt_or_ge x3 0
      ·obtain h|h|h:=h
       ·obtain vL|vL:=lt_or_ge x2 2
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,j,f31_1,g2,z,E]
         ·linarith only[f11_1,f20_1,j,f31_1,g2,z,E,vL]
        ·linarith only[f11,h,vL]
       ·obtain vM|vM:=lt_or_ge x2 3
        ·linarith only[f11_1,h,vM]
        ·linarith only[b,f10,f11,f13,kI,f19_1,c,f,f4_1,f6_1,f9,vM]
       ·linarith only[b,f10,f13,h,f19_1,c,f31_1,f,f4_1,f6_1,f9,E]
      ·obtain d|d|d|d|d|d|d|d|d|d:=d
       ·obtain vN|vN:=lt_or_ge x2 1
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·obtain vO|vO:=lt_or_ge t 1
          ·linarith only[f13,f19,f6,g2,z,vO]
          ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f6_1,f9,z,vO]
         ·linarith only[f11_1,f20,vN]
        ·linarith only[f11,d,vN]
       ·obtain u8|u8:=lt_or_ge x2 2
        ·linarith only[f11_1,d,u8]
        ·obtain h|h|h:=h
         ·linarith only[f11,h,u8]
         ·linarith only[b,f10,f13,kI,h,f19_1,c,f31,f4_1,f9,E]
         ·linarith only[b,f10,f11,f13,h,f19_1,c,f31,f4_1,f9,E,u8]
       ·obtain vP|vP:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,z,vP]
        ·linarith only[f32,d,vP]
       ·obtain zr|zr:=lt_or_ge x1 3
        ·obtain vQ|vQ:=lt_or_ge x4 2
         ·linarith only[f32_1,d,vQ]
         ·linarith only[b,f10,jW,kI,f19_1,c,f3,f32,f4_1,f6_1,f9,zr,vQ]
        ·obtain wj|wj:=lt_or_ge x4 2
         ·linarith only[f32_1,d,wj]
         ·obtain uY|uY:=lt_or_ge x1 4
          ·obtain vR|vR:=lt_or_ge x3 2
           ·linarith only[b,f10,kI,f19_1,c,f31_1,f32,f3_1,f6_1,f9,g2_1,wj,uY,vR]
           ·linarith only[b,f10,jW,f19_1,c,f31,f32,f3_1,f6_1,f9,g2_1,wj,uY,vR]
          ·obtain u9|u9:=lt_or_ge x5 4
           ·obtain vS|vS:=lt_or_ge x3 2
            ·linarith only[b,f10,f13,kI,c,f31_1,f32,f3_1,f6_1,f9,g2,wj,uY,vS]
            ·linarith only[f31,f32,f33_1,wj,u9,vS]
           ·obtain zs|zs:=lt_or_ge x6 2
            ·linarith only[f35_1,u9,zs]
            ·obtain vT|vT:=lt_or_ge ρ (-1)
             ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f9,vT]
             ·linarith only[b,f10,f13,kI,f19_1,f32,f33,f3_1,f6_1,f9,wj,uY,u9,vT]
       ·obtain vU|vU:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,z,vU]
        ·linarith only[b,f10,jW,f19_1,j,f31,f32,f3_1,f6_1,f9,d,z,E,vU]
       ·obtain uZ|uZ:=lt_or_ge x1 2
        ·linarith only[f19_1,d,g2_1,uZ]
        ·obtain M|M:=lt_or_ge ρ 0
         ·obtain w3|w3:=lt_or_ge x3 2
          ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[f19,f20,j,f31_1,d,w3]
           ·obtain vV|vV:=lt_or_ge x1 3
            ·obtain vW|vW:=lt_or_ge x4 2
             ·linarith only[f20,f20_1,c,f32_1,f6,M,vW]
             ·linarith only[b,f10,jW,kI,f19_1,c,f32,f3_1,f6_1,f9,g2_1,vV,vW]
            ·obtain vX|vX:=lt_or_ge t 4
             ·linarith only[f20_1,c,f31_1,f6,g2,M,w3,vV,vX]
             ·linarith only[b,f10,kI,f19_1,c,f31_1,f4_1,f6_1,f9,M,w3,vX]
          ·obtain u0|u0:=lt_or_ge x5 4
           ·linarith only[b,f10,f13,jW,f19_1,c,f31,f33_1,f4_1,f6,f9,w3,u0]
           ·obtain zt|zt:=lt_or_ge x6 2
            ·linarith only[f35_1,u0,zt]
            ·obtain vY|vY:=lt_or_ge x1 4
             ·linarith only[b,f10,f13,jW,f19_1,c,f33,f4_1,f6_1,f9,g2_1,u0,vY]
             ·obtain u1|u1:=lt_or_ge x0 1
              ·obtain va|va:=lt_or_ge a 9
               ·obtain vZ|vZ:=lt_or_ge ρ (-1)
                ·linarith only[b,f10,f13,jW,f19_1,c,f9,u1,va,vZ]
                ·linarith only[b,f10,f13,jW,f19_1,f31,f9,w3,u1,va,vZ]
               ·linarith only[b,f10,f13,jW,kI,f19_1,c,f9,u1,va]
              ·obtain v0|v0:=lt_or_ge t 5
               ·linarith only[b,f10,f111,f13,jW,c,f33,f9,g1,u0,vY,u1,v0]
               ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,v0]
         ·obtain zu|zu:=lt_or_ge x5 1
          ·linarith only[f13,f31,f33_1,f6,d,E,zu]
          ·obtain vb|vb:=lt_or_ge xC 1
           ·obtain vc|vc:=lt_or_ge x3 1
            ·linarith only[kI,f31_1,d,M,vb,vc]
            ·obtain v1|v1:=lt_or_ge t 3
             ·obtain v2|v2:=lt_or_ge x5 2
              ·linarith only[f13,f31,f33_1,f6,d,vc,v2]
              ·obtain zv|zv:=lt_or_ge x6 1
               ·linarith only[f35_1,v2,zv]
               ·obtain v3|v3:=lt_or_ge τ 2
                ·linarith only[b,f10,f13,jW,f19_1,f3_1,f9,d,uZ,M,v3]
                ·linarith only[b,f10,f13,jW,f19_1,f31,f3_1,f6,f9,uZ,vc,v1,v3]
             ·linarith only[b,f10,f13,kI,f19_1,f4_1,f6_1,f9,M,vb,v1]
           ·obtain v4|v4:=lt_or_ge x2 2
            ·linarith only[b,f10,f11_1,f13,f19_1,f3_1,f9,d,uZ,M,vb,v4]
            ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f4_1,f9,E,M,v4]
       ·obtain v5|v5:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,z,v5]
        ·linarith only[b,f10,f13,kI,f19_1,f31,f32,f4_1,f6_1,f9,d,E,v5]
       ·obtain u2|u2:=lt_or_ge x3 2
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f20,f20_1,c,f4_1,f9,d]
         ·obtain v6|v6:=lt_or_ge x1 3
          ·obtain v7|v7:=lt_or_ge x4 2
           ·linarith only[f20,f20_1,c,f32_1,f6,d,v7]
           ·linarith only[b,f10,jW,kI,f19_1,c,f3,f32,f4_1,f6_1,f9,v6,v7]
          ·obtain v8|v8:=lt_or_ge t 4
           ·linarith only[f20_1,c,f31_1,f6,d,g2,u2,v6,v8]
           ·linarith only[b,f10,kI,f19_1,c,f31_1,f4_1,f6_1,f9,d,u2,v8]
        ·obtain u3|u3:=lt_or_ge x5 4
         ·linarith only[b,f10,f13,jW,f19_1,c,f31,f33_1,f4_1,f6,f9,u2,u3]
         ·obtain zw|zw:=lt_or_ge x6 2
          ·linarith only[f35_1,u3,zw]
          ·obtain v9|v9:=lt_or_ge x1 4
           ·linarith only[b,f10,f13,jW,f19_1,c,f3,f33,f4_1,f6_1,f9,u3,v9]
           ·obtain u4|u4:=lt_or_ge x0 1
            ·obtain vd|vd:=lt_or_ge a 9
             ·obtain za|za:=lt_or_ge ρ (-1)
              ·linarith only[b,f10,f13,jW,f19_1,c,f9,u4,vd,za]
              ·linarith only[b,f10,f13,jW,f19_1,f31,f9,u2,u4,vd,za]
             ·linarith only[b,f10,f13,jW,kI,f19_1,c,f9,u4,vd]
            ·obtain zb|zb:=lt_or_ge t 5
             ·linarith only[b,f10,f111,f13,jW,c,f33,f9,g1,u3,v9,u4,zb]
             ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,zb]
       ·linarith only[f19,d]
       ·linarith only[f19_1,d]
    ·obtain v|v:=lt_or_ge x1 1
     ·obtain zc|zc:=lt_or_ge x5 0
      ·linarith only[f33_1,f,zc]
      ·obtain u5|u5:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain zd|zd:=lt_or_ge ρ 0
         ·linarith only[f19,c,f6,f8,u5,zd]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f5,f6_1,f9,zc,zd]
        ·obtain ze|ze:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,ze]
         ·linarith only[b,f10,f11,f13,kI,f19_1,f,f5,f6,f9,u5,ze]
       ·obtain zf|zf:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,j,f31_1,f,f4_1,f6_1,f9,g2_1,v,zf]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,j,f4_1,f6_1,f9,g2_1,v,u5]
         ·obtain zg|zg:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,zg]
          ·linarith only[b,f10,f11,kI,f19_1,f3,f31,f4_1,f6_1,f9,v,u5,zf,zg]
     ·obtain N|N:=lt_or_ge x3 0
      ·obtain h|h|h:=h
       ·obtain zh|zh:=lt_or_ge x2 2
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,j,f31_1,g2,v,N]
         ·linarith only[f11_1,f20_1,j,f31_1,g2,v,N,zh]
        ·linarith only[f11,h,zh]
       ·obtain zi|zi:=lt_or_ge x2 3
        ·linarith only[f11_1,h,zi]
        ·linarith only[b,f10,f11,f13,kI,f19_1,c,f,f4_1,f6_1,f9,zi]
       ·linarith only[b,f10,f13,h,f19_1,c,f31_1,f,f4_1,f6_1,f9,N]
      ·obtain d|d|d|d|d|d|d|d|d|d:=d
       ·obtain zj|zj:=lt_or_ge x2 1
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·obtain zk|zk:=lt_or_ge t 1
          ·linarith only[f13,f19,f6,g2,v,zk]
          ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f6_1,f9,v,zk]
         ·linarith only[f11_1,f20,zj]
        ·linarith only[f11,d,zj]
       ·obtain ve|ve:=lt_or_ge x2 2
        ·linarith only[f11_1,d,ve]
        ·obtain h|h|h:=h
         ·linarith only[f11,h,ve]
         ·linarith only[b,f10,f13,kI,h,f19_1,c,f31,f4_1,f9,N]
         ·linarith only[b,f10,f11,f13,h,f19_1,c,f31,f4_1,f9,N,ve]
       ·obtain zl|zl:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,v,zl]
        ·linarith only[f32,d,zl]
       ·obtain zx|zx:=lt_or_ge x1 3
        ·obtain zm|zm:=lt_or_ge x4 2
         ·linarith only[f32_1,d,zm]
         ·linarith only[b,f10,jW,kI,f19_1,c,f3,f32,f4_1,f6_1,f9,zx,zm]
        ·obtain wk|wk:=lt_or_ge x4 2
         ·linarith only[f32_1,d,wk]
         ·obtain O|O:=lt_or_ge x1 4
          ·obtain w4|w4:=lt_or_ge x6 2
           ·linarith only[b,f10,kI,f19_1,c,f32,f33_1,f3_1,e,f6_1,f9,g2_1,O,w4,wk]
           ·linarith only[b,f10,jW,f19_1,c,f32,f33,f35,f3_1,f6_1,f9,g2_1,O,w4,wk]
          ·obtain w5|w5:=lt_or_ge x5 4
           ·obtain w6|w6:=lt_or_ge x3 2
            ·linarith only[b,f10,f13,kI,c,f31_1,f32,f3_1,f6_1,f9,g2,O,w6,wk]
            ·linarith only[f31,f32,f33_1,w5,w6,wk]
           ·obtain w7|w7:=lt_or_ge ρ (-1)
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f9,w7]
            ·linarith only[b,f10,f13,kI,f19_1,f32,f33,f3_1,f6_1,f9,O,w5,w7,wk]
       ·obtain w8|w8:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,w8,v]
        ·linarith only[b,f10,jW,f19_1,j,f31,f32,f3_1,f6_1,f9,d,w8,v,N]
       ·obtain wl|wl:=lt_or_ge x1 2
        ·linarith only[f19_1,d,g2_1,wl]
        ·obtain w9|w9:=lt_or_ge x6 1
         ·linarith only[f13,f31,f33_1,e,f6,d,w9,N]
         ·obtain wm|wm:=lt_or_ge t 3
          ·obtain xa|xa:=lt_or_ge x2 1
           ·linarith only[b,f10,f13,jW,f19_1,c,f3_1,f4,f9,gdv,wl,xa]
           ·linarith only[b,f10,f11,f13,kI,f19_1,f33,f35,f3_1,f6,f9,wl,w9,wm,xa]
          ·obtain vf|vf:=lt_or_ge x1 3
           ·obtain xb|xb:=lt_or_ge x4 2
            ·linarith only[f32_1,wm,xb]
            ·linarith only[b,f10,jW,kI,f19_1,c,f32,f3_1,f6_1,f9,g2_1,vf,xb]
           ·obtain A|A:=lt_or_ge x4 2
            ·linarith only[f32_1,wm,A]
            ·obtain P|P:=lt_or_ge x1 4
             ·obtain xc|xc:=lt_or_ge x6 2
              ·linarith only[b,f10,kI,f19_1,c,f32,f33_1,f3_1,e,f6_1,f9,g2_1,A,P,xc]
              ·linarith only[b,f10,jW,f19_1,c,f32,f33,f35,f3_1,f6_1,f9,g2_1,A,P,xc]
             ·obtain xd|xd:=lt_or_ge x5 4
              ·obtain xe|xe:=lt_or_ge x3 2
               ·linarith only[b,f10,f13,kI,c,f31_1,f32,f3_1,f6_1,f9,g2,A,P,xe]
               ·linarith only[f31,f32,f33_1,A,xd,xe]
              ·obtain xf|xf:=lt_or_ge ρ (-1)
               ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f9,xf]
               ·linarith only[b,f10,f13,kI,f19_1,f32,f33,f3_1,f6_1,f9,A,P,xd,xf]
       ·obtain xg|xg:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,xg,v]
        ·linarith only[b,f10,f13,kI,f19_1,f31,f32,f4_1,f6_1,f9,d,xg,N]
       ·obtain Q|Q:=lt_or_ge x3 2
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f9,d,v]
         ·obtain xh|xh:=lt_or_ge x1 3
          ·obtain xi|xi:=lt_or_ge x4 2
           ·linarith only[f20,f20_1,c,f32_1,f6,d,xi]
           ·linarith only[b,f10,jW,kI,f19_1,c,f3,f32,f4_1,f6_1,f9,xh,xi]
          ·obtain xj|xj:=lt_or_ge t 4
           ·linarith only[f20_1,c,f31_1,f6,d,g2,Q,xh,xj]
           ·linarith only[b,f10,kI,f19_1,c,f31_1,f4_1,f6_1,f9,d,Q,xj]
        ·obtain wn|wn:=lt_or_ge x5 4
         ·linarith only[b,f10,f13,jW,f19_1,c,f31,f33_1,f4_1,f6,f9,Q,wn]
         ·obtain xk|xk:=lt_or_ge x1 4
          ·linarith only[b,f10,f13,jW,f19_1,c,f3,f33,f4_1,f6_1,f9,wn,xk]
          ·obtain R|R:=lt_or_ge x0 1
           ·obtain wo|wo:=lt_or_ge a 9
            ·obtain xl|xl:=lt_or_ge ρ (-1)
             ·linarith only[b,f10,f13,jW,f19_1,c,f9,R,wo,xl]
             ·linarith only[b,f10,f13,jW,f19_1,f31,f9,Q,R,wo,xl]
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f9,R,wo]
           ·obtain xm|xm:=lt_or_ge t 5
            ·linarith only[b,f10,f111,f13,jW,c,f33,f9,g1,wn,xk,R,xm]
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,xm]
       ·linarith only[f19,d]
       ·linarith only[f19_1,d]
   ·obtain e|e|e|e|e|e|e|e:=e
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain xn|xn:=lt_or_ge ρ 0
      ·linarith only[b,f10,f13,jW,f20_1,c,e,f4_1,f9,xn]
      ·obtain xo|xo:=lt_or_ge t 0
       ·linarith only[f13,f19,f6,f7,xo]
       ·linarith only[b,f10,f13,jW,f20_1,e,f5,f6_1,f9,xn,xo]
     ·linarith only[f20,e]
    ·linarith only[f13,f19,e,f6,f7]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain xp|xp:=lt_or_ge ρ 0
      ·linarith only[b,f10,jW,f20_1,c,e,f4_1,f8,f9,xp]
      ·obtain xq|xq:=lt_or_ge t 0
       ·linarith only[f13,f19,f6,f7,xq]
       ·linarith only[b,f10,f13,jW,f20,f20_1,f5,f6_1,f9,xp,xq]
     ·linarith only[f20,j,e,f7]
    ·linarith only[f19,j,e,f7,f8]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f20_1,e,f6,f7,f8]
     ·linarith only[f13,f19_1,f20,e,f6,f7]
    ·linarith only[f13,f19,j,e,f6,f7,f8]
    ·obtain n|n:=lt_or_ge x1 1
     ·obtain vg|vg:=lt_or_ge x6 0
      ·linarith only[f35_1,e,vg]
      ·obtain S|S:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain xr|xr:=lt_or_ge ρ 0
         ·linarith only[f19,c,f6,f8,S,xr]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,e,f5,f6_1,f9,xr]
        ·obtain xs|xs:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,xs]
         ·linarith only[b,f10,f11,f13,kI,f19_1,f33,e,f5,f6,f9,S,xs]
       ·obtain xt|xt:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,j,f31_1,f33,e,f4_1,f6_1,f9,g2_1,n,xt]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,j,f3,f4_1,f6_1,f9,n,S]
         ·obtain xu|xu:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,xu]
          ·linarith only[b,f10,f11,kI,f19_1,f31,f4_1,f6_1,f9,g2_1,n,S,xt,xu]
     ·obtain p|p:=lt_or_ge x3 0
      ·obtain h|h|h:=h
       ·obtain xv|xv:=lt_or_ge x2 2
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,j,f31_1,g2,n,p]
         ·linarith only[f11_1,f20_1,j,f31_1,g2,n,p,xv]
        ·linarith only[f11,h,xv]
       ·obtain xw|xw:=lt_or_ge x2 3
        ·linarith only[f11_1,h,xw]
        ·linarith only[b,f10,f11,f13,kI,f19_1,c,f33,e,f4_1,f6_1,f9,xw]
       ·linarith only[b,f10,f13,h,f19_1,c,f31_1,f33,e,f4_1,f6_1,f9,p]
      ·obtain d|d|d|d|d|d|d|d|d|d:=d
       ·obtain xx|xx:=lt_or_ge x2 1
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·obtain xy|xy:=lt_or_ge t 1
          ·linarith only[f13,f19,f6,g2,n,xy]
          ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f6_1,f9,n,xy]
         ·linarith only[f11_1,f20,xx]
        ·linarith only[f11,d,xx]
       ·obtain wp|wp:=lt_or_ge x2 2
        ·linarith only[f11_1,d,wp]
        ·obtain h|h|h:=h
         ·linarith only[f11,h,wp]
         ·linarith only[b,f10,f13,kI,h,f19_1,c,f31,f4_1,f9,p]
         ·linarith only[b,f10,f11,f13,h,f19_1,c,f31,f4_1,f9,p,wp]
       ·obtain xz|xz:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,n,xz]
        ·linarith only[f32,d,xz]
       ·obtain vh|vh:=lt_or_ge x1 3
        ·obtain xA|xA:=lt_or_ge x4 2
         ·linarith only[f32_1,d,xA]
         ·linarith only[b,f10,jW,kI,f19_1,c,f3,f32,f4_1,f6_1,f9,vh,xA]
        ·obtain T|T:=lt_or_ge x4 2
         ·linarith only[f32_1,d,T]
         ·obtain U|U:=lt_or_ge x1 4
          ·obtain xB|xB:=lt_or_ge x3 2
           ·linarith only[b,f10,kI,f19_1,c,f31_1,f32,f3_1,f6_1,f9,g2_1,T,U,xB]
           ·linarith only[b,f10,jW,f19_1,c,f31,f32,f3_1,f6_1,f9,g2_1,T,U,xB]
          ·obtain xD|xD:=lt_or_ge x6 2
           ·linarith only[b,f10,f13,kI,c,f32,f35_1,f3_1,f4,f,f6_1,f9,T,U,xD]
           ·obtain xE|xE:=lt_or_ge ρ (-1)
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f9,xE]
            ·linarith only[b,f10,f13,kI,f19_1,f3_1,f4,f6_1,f9,g7,U,xD,xE]
       ·obtain xF|xF:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,n,xF]
        ·linarith only[b,f10,jW,f19_1,j,f31,f32,f3_1,f6_1,f9,d,n,p,xF]
       ·obtain G|G:=lt_or_ge x1 2
        ·linarith only[f19_1,d,g2_1,G]
        ·obtain q|q:=lt_or_ge ρ 0
         ·obtain B|B:=lt_or_ge x3 2
          ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[f19,f20,j,f31_1,d,B]
           ·obtain xG|xG:=lt_or_ge x1 3
            ·obtain xH|xH:=lt_or_ge x4 2
             ·linarith only[f20,f20_1,c,f32_1,f6,q,xH]
             ·linarith only[b,f10,jW,kI,f19_1,c,f32,f3_1,f6_1,f9,g2_1,xG,xH]
            ·obtain xI|xI:=lt_or_ge t 4
             ·linarith only[f20_1,c,f31_1,f6,g2,q,B,xG,xI]
             ·linarith only[b,f10,kI,f19_1,c,f31_1,f4_1,f6_1,f9,q,B,xI]
          ·obtain xJ|xJ:=lt_or_ge x6 2
           ·linarith only[b,f10,f13,jW,f19_1,f31,f35_1,f3_1,f,f6,f9,g8,gC,G,B,xJ]
           ·obtain xK|xK:=lt_or_ge x1 4
            ·linarith only[b,f10,f13,jW,f19_1,c,f4_1,f6_1,f9,g2_1,g7,xJ,xK]
            ·obtain V|V:=lt_or_ge x0 1
             ·obtain wq|wq:=lt_or_ge a 9
              ·obtain xL|xL:=lt_or_ge ρ (-1)
               ·linarith only[b,f10,f13,jW,f19_1,c,f9,V,wq,xL]
               ·linarith only[b,f10,f13,jW,f19_1,f31,f9,B,V,wq,xL]
              ·linarith only[b,f10,f13,jW,kI,f19_1,c,f9,V,wq]
             ·obtain xM|xM:=lt_or_ge t 5
              ·linarith only[b,f10,f111,f13,jW,c,f31,f9,g1,B,xK,V,xM]
              ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,xM]
         ·obtain wr|wr:=lt_or_ge xC 1
          ·obtain ws|ws:=lt_or_ge x3 1
           ·linarith only[kI,f31_1,d,q,wr,ws]
           ·obtain xN|xN:=lt_or_ge t 3
            ·obtain vi|vi:=lt_or_ge x6 1
             ·linarith only[f13,f31,f35_1,f,f6,d,ws,vi]
             ·obtain xO|xO:=lt_or_ge τ 2
              ·linarith only[b,f10,f13,jW,f19_1,f3_1,f9,d,G,q,xO]
              ·linarith only[b,f10,f13,jW,f19_1,f31,f3_1,f6,f9,G,ws,xN,xO]
            ·linarith only[b,f10,f13,kI,f19_1,f4_1,f6_1,f9,q,wr,xN]
          ·obtain xP|xP:=lt_or_ge x2 2
           ·linarith only[b,f10,f11_1,f13,f19_1,f3_1,f9,d,G,q,wr,xP]
           ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f4_1,f9,p,q,xP]
       ·obtain xQ|xQ:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,n,xQ]
        ·linarith only[b,f10,f13,kI,f19_1,f31,f32,f4_1,f6_1,f9,d,p,xQ]
       ·obtain I|I:=lt_or_ge x3 2
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f20,f20_1,c,f4_1,f9,d]
         ·obtain xR|xR:=lt_or_ge x1 3
          ·obtain xS|xS:=lt_or_ge x4 2
           ·linarith only[f20,f20_1,c,f32_1,f6,d,xS]
           ·linarith only[b,f10,jW,kI,f19_1,c,f32,f4_1,f6_1,f9,g2_1,xR,xS]
          ·obtain xT|xT:=lt_or_ge t 4
           ·linarith only[f20_1,c,f31_1,f6,d,g2,I,xR,xT]
           ·linarith only[b,f10,kI,f19_1,c,f31_1,f4_1,f6_1,f9,d,I,xT]
        ·obtain xU|xU:=lt_or_ge x6 2
         ·linarith only[b,f10,f13,jW,f19_1,f31,f35_1,f,f4_1,f6,f9,g8,gC,I,xU]
         ·obtain xV|xV:=lt_or_ge x1 4
          ·linarith only[b,f10,f13,jW,f19_1,c,f3,f33,f35,f4_1,f6_1,f9,xU,xV]
          ·obtain W|W:=lt_or_ge x0 1
           ·obtain wt|wt:=lt_or_ge a 9
            ·obtain xW|xW:=lt_or_ge ρ (-1)
             ·linarith only[b,f10,f13,jW,f19_1,c,f9,W,wt,xW]
             ·linarith only[b,f10,f13,jW,f19_1,f31,f9,I,W,wt,xW]
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f9,W,wt]
           ·obtain xX|xX:=lt_or_ge t 5
            ·linarith only[b,f10,f111,f13,jW,c,f31,f9,g1,I,xV,W,xX]
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,xX]
       ·linarith only[f19,d]
       ·linarith only[f19_1,d]
    ·obtain r|r:=lt_or_ge x6 0
     ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·linarith only[f13,f19,f20,j,f,e,f6,f7,r]
      ·obtain wu|wu:=lt_or_ge x2 2
       ·linarith only[f11_1,f13,f20_1,j,f,e,f6,f7,r,wu]
       ·obtain h|h|h:=h
        ·linarith only[f11,h,wu]
        ·obtain F|F:=lt_or_ge x2 3
         ·linarith only[f11_1,h,F]
         ·obtain wa|wa:=lt_or_ge x3 (-4)
          ·obtain wv|wv:=lt_or_ge x6 (-2)
           ·obtain wi|wi|wi:=wi
            ·linarith only[f13,wi,f20_1,j,f,e,f6,f7,wv]
            ·obtain xY|xY:=lt_or_ge x2 5
             ·linarith only[f11_1,wi,xY]
             ·obtain xZ|xZ:=lt_or_ge x5 (-7)
              ·obtain x8|x8:=lt_or_ge xC 9
               ·linarith only[f13,kI,f20_1,j,f,f6,f7,xZ,x8]
               ·linarith only[b,f10,f13,kI,f19_1,c,j,f5,f9,x8]
              ·obtain x9|x9:=lt_or_ge x6 (-3)
               ·linarith only[e,xZ,x9]
               ·linarith only[b,f10,f11,f13,kI,f19_1,c,f33,f35,f4_1,f6_1,f9,xY,x9]
            ·linarith only[b,f10,f13,wi,f20_1,j,f,e,f5,f6,f7,f9,wv]
           ·linarith only[b,f10,f13,kI,f19_1,c,f31_1,f33,f35,f4_1,f6_1,f9,wa,wv]
          ·obtain ww|ww:=lt_or_ge t 1
           ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f5,f6,f9,F,wa,ww]
           ·obtain vj|vj:=lt_or_ge x1 1
            ·obtain ya|ya:=lt_or_ge x4 1
             ·linarith only[f32_1,ww,ya]
             ·linarith only[b,f10,f11,kI,f19_1,f31,f32,f4_1,f6_1,f9,g2_1,F,wa,vj,ya]
            ·obtain wx|wx:=lt_or_ge x4 1
             ·linarith only[f32_1,ww,wx]
             ·obtain wb|wb:=lt_or_ge x1 2
              ·obtain yb|yb:=lt_or_ge x3 (-3)
               ·linarith only[b,f10,kI,f19_1,c,f31_1,f32,f3_1,f6_1,f9,g2_1,wx,wb,yb]
               ·linarith only[b,f10,f11,kI,f19_1,f31,f32,f3_1,f6_1,f9,g2_1,F,wx,wb,yb]
              ·obtain yc|yc:=lt_or_ge ρ 2
               ·linarith only[b,f10,kI,f20_1,c,f3_1,f4,f,e,f6,f9,r,wb,yc]
               ·linarith only[b,f10,f13,kI,f19_1,f31,f3_1,f4,f9,wa,wb,yc]
        ·linarith only[b,f10,f11,f13,h,f19_1,c,j,f5,f9,wu]
     ·obtain o|o:=lt_or_ge x1 1
      ·obtain wc|wc:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain yd|yd:=lt_or_ge ρ 0
         ·linarith only[f19,c,f6,f8,wc,yd]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f35,f5,f6_1,f9,r,yd]
        ·obtain ye|ye:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,ye]
         ·linarith only[b,f10,f11,f13,kI,f19_1,f33,f35,f5,f6,f9,r,wc,ye]
       ·obtain yf|yf:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,j,f3,f31_1,f33,f35,f4_1,f6_1,f9,r,o,yf]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,j,f4_1,f6_1,f9,g2_1,o,wc]
         ·obtain yg|yg:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,yg]
          ·linarith only[b,f10,f11,kI,f19_1,f31,f4_1,f6_1,f9,g2_1,o,wc,yf,yg]
      ·obtain s|s:=lt_or_ge x3 0
       ·obtain h|h|h:=h
        ·obtain yh|yh:=lt_or_ge x2 2
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[f19,f20,j,f31_1,g2,o,s]
          ·linarith only[f11_1,f20_1,j,f31_1,g2,o,s,yh]
         ·linarith only[f11,h,yh]
        ·obtain yi|yi:=lt_or_ge x2 3
         ·linarith only[f11_1,h,yi]
         ·linarith only[b,f10,f11,f13,kI,f19_1,c,f33,f35,f4_1,f6_1,f9,r,yi]
        ·linarith only[b,f10,f13,h,f19_1,c,f31_1,f33,f35,f4_1,f6_1,f9,r,s]
       ·obtain d|d|d|d|d|d|d|d|d|d:=d
        ·obtain yj|yj:=lt_or_ge x2 1
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·obtain yk|yk:=lt_or_ge t 1
           ·linarith only[f13,f19,f6,g2,o,yk]
           ·linarith only[b,f10,f13,jW,f20,f20_1,c,f4_1,f6_1,f9,yk]
          ·linarith only[f11_1,f20,yj]
         ·linarith only[f11,d,yj]
        ·obtain wy|wy:=lt_or_ge x2 2
         ·linarith only[f11_1,d,wy]
         ·obtain h|h|h:=h
          ·linarith only[f11,h,wy]
          ·linarith only[b,f10,f13,kI,h,f19_1,c,f31,f4_1,f9,s]
          ·linarith only[b,f10,f11,f13,h,f19_1,c,f31,f4_1,f9,s,wy]
        ·obtain yl|yl:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,g2,o,yl]
         ·linarith only[f32,d,yl]
        ·obtain vk|vk:=lt_or_ge x1 3
         ·obtain ym|ym:=lt_or_ge x4 2
          ·linarith only[f32_1,d,ym]
          ·linarith only[b,f10,jW,kI,f19_1,c,f3,f32,f4_1,f6_1,f9,vk,ym]
         ·obtain wd|wd:=lt_or_ge x4 2
          ·linarith only[f32_1,d,wd]
          ·obtain we|we:=lt_or_ge x1 4
           ·obtain yn|yn:=lt_or_ge x3 2
            ·linarith only[b,f10,kI,f19_1,c,f31_1,f32,f3_1,f6_1,f9,g2_1,wd,we,yn]
            ·linarith only[b,f10,jW,f19_1,c,f31,f32,f3_1,f6_1,f9,g2_1,wd,we,yn]
           ·obtain yo|yo:=lt_or_ge ρ (-1)
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f9,yo]
            ·obtain yp|yp:=lt_or_ge x3 2
             ·linarith only[b,f10,f13,kI,c,f31_1,f32,f3_1,f6_1,f9,g2,wd,we,yp]
             ·linarith only[b,f10,f13,jW,kI,f19_1,f31,f3_1,f9,we,yo,yp]
        ·obtain yq|yq:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,g2,o,yq]
         ·linarith only[b,f10,jW,f19_1,j,f31,f32,f3_1,f6_1,f9,d,o,s,yq]
        ·obtain wz|wz:=lt_or_ge x1 2
         ·linarith only[f19_1,d,g2_1,wz]
         ·obtain u|u:=lt_or_ge ρ 0
          ·obtain w|w:=lt_or_ge x3 2
           ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
            ·linarith only[f19,f20,j,f31_1,d,w]
            ·obtain yr|yr:=lt_or_ge x1 3
             ·obtain ys|ys:=lt_or_ge x4 2
              ·linarith only[f20,f20_1,c,f32_1,f6,u,ys]
              ·linarith only[b,f10,jW,kI,f19_1,c,f32,f3_1,f6_1,f9,g2_1,yr,ys]
             ·obtain yt|yt:=lt_or_ge t 4
              ·linarith only[f20_1,c,f31_1,f6,g2,u,w,yr,yt]
              ·linarith only[b,f10,kI,f19_1,c,f31_1,f4_1,f6_1,f9,u,w,yt]
           ·obtain yu|yu:=lt_or_ge x1 4
            ·obtain yv|yv:=lt_or_ge t 4
             ·linarith only[b,f10,f13,jW,f19_1,c,f31,f4_1,f6,f9,w,yv]
             ·linarith only[b,f10,jW,f19_1,c,f3,f31,f4_1,f6_1,f9,w,yu,yv]
            ·obtain wf|wf:=lt_or_ge x0 1
             ·obtain wA|wA:=lt_or_ge a 9
              ·obtain yw|yw:=lt_or_ge ρ (-1)
               ·linarith only[b,f10,f13,jW,f19_1,c,f9,wf,wA,yw]
               ·linarith only[b,f10,f13,jW,f19_1,f31,f9,w,wf,wA,yw]
              ·linarith only[b,f10,f13,jW,kI,f19_1,c,f9,wf,wA]
             ·obtain yx|yx:=lt_or_ge t 5
              ·linarith only[b,f10,f111,f13,jW,c,f31,f9,g1,w,yu,wf,yx]
              ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,yx]
          ·obtain C|C:=lt_or_ge x6 1
           ·linarith only[f13,f31,f,e,f6,d,s,C]
           ·obtain wg|wg:=lt_or_ge x0 1
            ·obtain yy|yy:=lt_or_ge x1 3
             ·obtain yz|yz:=lt_or_ge τ 2
              ·linarith only[b,f10,f13,jW,f19_1,f9,g2,wz,u,wg,yz]
              ·linarith only[b,f10,f13,kI,f19_1,f33,f35,f6_1,f9,g1_1,C,wg,yy,yz]
             ·linarith only[b,f10,f13,kI,f19_1,f33,f35,f3_1,f4,f6_1,f9,u,C,yy]
            ·obtain yA|yA:=lt_or_ge t 3
             ·linarith only[b,f10,f111,f13,jW,f33,f35,f9,g1,wz,u,C,wg,yA]
             ·obtain yB|yB:=lt_or_ge x1 3
              ·linarith only[b,f10,kI,f19_1,f33,f35,f4_1,f6_1,f9,g2_1,u,C,yA,yB]
              ·linarith only[b,f10,f13,kI,f19_1,f33,f35,f3_1,f6_1,f9,u,C,wg,yB]
        ·obtain yC|yC:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,g2,o,yC]
         ·linarith only[b,f10,f13,kI,f19_1,f31,f32,f4_1,f6_1,f9,d,s,yC]
        ·obtain D|D:=lt_or_ge x3 2
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f9,d,o]
          ·obtain yD|yD:=lt_or_ge x1 3
           ·obtain yE|yE:=lt_or_ge x4 2
            ·linarith only[f20,f20_1,c,f32_1,f6,d,yE]
            ·linarith only[b,f10,jW,kI,f19_1,c,f32,f4_1,f6_1,f9,g2_1,yD,yE]
           ·obtain yF|yF:=lt_or_ge t 4
            ·linarith only[f20_1,c,f31_1,f6,d,g2,D,yD,yF]
            ·linarith only[b,f10,kI,f19_1,c,f31_1,f4_1,f6_1,f9,d,D,yF]
         ·obtain yG|yG:=lt_or_ge x1 4
          ·obtain yH|yH:=lt_or_ge t 4
           ·linarith only[b,f10,f13,jW,f19_1,c,f31,f4_1,f6,f9,D,yH]
           ·linarith only[b,f10,jW,f19_1,c,f3,f31,f4_1,f6_1,f9,D,yG,yH]
          ·obtain wh|wh:=lt_or_ge x0 1
           ·obtain wB|wB:=lt_or_ge a 9
            ·obtain yI|yI:=lt_or_ge ρ (-1)
             ·linarith only[b,f10,f13,jW,f19_1,c,f9,wh,wB,yI]
             ·linarith only[b,f10,f13,jW,f19_1,f31,f9,D,wh,wB,yI]
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f9,wh,wB]
           ·obtain yJ|yJ:=lt_or_ge t 5
            ·linarith only[b,f10,f111,f13,jW,c,f31,f9,g1,D,yG,wh,yJ]
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,yJ]
        ·linarith only[f19,d]
        ·linarith only[f19_1,d]
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain wC|wC:=lt_or_ge x5 0
    ·linarith only[f13,f19,f20,j,f33_1,f6,f7,wC]
    ·obtain vl|vl:=lt_or_ge x6 0
     ·linarith only[f35_1,wC,vl]
     ·obtain wD|wD:=lt_or_ge x1 1
      ·obtain yK|yK:=lt_or_ge ρ 0
       ·linarith only[j,f8,g2_1,wD,yK]
       ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f5,f6_1,f9,wC,yK]
      ·obtain yL|yL:=lt_or_ge x4 1
       ·linarith only[f13,f19,f32_1,f6,g2,wD,yL]
       ·obtain x|x:=x
        ·linarith only[f20,x]
        ·obtain yM|yM:=lt_or_ge x6 1
         ·linarith only[f19,f20,c,f32,f6_1,g2,g7_1,wD,yL,yM]
         ·obtain wE|wE:=lt_or_ge x3 2
          ·linarith only[b,f10,jW,f19,f20,c,f31_1,f4_1,f6_1,f9,g7,yM,wE]
          ·obtain yN|yN:=lt_or_ge x4 2
           ·linarith only[b,f10,f114_1,f13,jW,f20_1,f31,f4_1,f6,f8,f9,wE,yN]
           ·obtain yO|yO:=lt_or_ge x6 2
            ·linarith only[f31,f32,g7_1,wE,yN,yO]
            ·obtain yP|yP:=lt_or_ge x3 3
             ·linarith only[b,f10,jW,f19,f20,c,f31_1,f33,f35,f4_1,f6_1,f9,yO,yP]
             ·obtain yQ|yQ:=lt_or_ge x1 5
              ·linarith only[b,f10,f13,jW,f20_1,f3,f31,f4_1,f8,f9,yP,yQ]
              ·obtain yR|yR:=lt_or_ge x4 3
               ·linarith only[f13,f19,f32_1,f6,g2,yQ,yR]
               ·obtain yS|yS:=lt_or_ge x5 7
                ·linarith only[b,f10,jW,f19,f20,c,f32,f33_1,f4_1,f6_1,f9,yR,yS]
                ·obtain yT|yT:=lt_or_ge ρ (-5)
                 ·linarith only[b,f10,f13,jW,f20,f20_1,x,f4_1,f9,yT]
                 ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f4_1,f6_1,f9,yS,yT]
   ·obtain e|e|e|e|e|e|e|e:=e
    ·linarith only[f20,e]
    ·linarith only[f13,f20_1,e,f6,f7]
    ·linarith only[f13,f20,c,e,f7]
    ·linarith only[f13,f20,f20_1,c,e,f7]
    ·linarith only[f13,f19_1,f20,e,f6,f7]
    ·linarith only[f13,f20,f20_1,c,e,f6,f7]
    ·obtain k|k:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,k]
     ·obtain vm|vm:=lt_or_ge x6 0
      ·linarith only[f35_1,e,vm]
      ·obtain J|J:=lt_or_ge t 1
       ·linarith only[b,f10,f11,f13,kI,f19_1,f33,e,f5,f6,f9,k,J]
       ·obtain wF|wF:=lt_or_ge x1 1
        ·linarith only[b,f10,f11,kI,f19_1,c,f4_1,f6_1,f9,g2_1,k,J,wF]
        ·obtain d|d|d|d|d|d|d|d|d|d:=d
         ·linarith only[f11,d,k]
         ·linarith only[b,f10,f13,kI,f19_1,c,f3_1,f4_1,f9,d,wF]
         ·obtain yU|yU:=lt_or_ge x4 1
          ·linarith only[f32_1,J,yU]
          ·linarith only[f32,d,yU]
         ·obtain vn|vn:=lt_or_ge x1 3
          ·linarith only[b,f10,f11,kI,f19_1,c,f4_1,f6_1,f9,d,g2_1,k,vn]
          ·obtain wG|wG:=lt_or_ge t 4
           ·obtain yV|yV:=lt_or_ge x4 2
            ·linarith only[f32_1,d,yV]
            ·linarith only[f32,wG,yV]
           ·obtain wH|wH:=lt_or_ge x1 4
            ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,wG,wH]
            ·obtain yW|yW:=lt_or_ge t 5
             ·obtain yX|yX:=lt_or_ge x5 4
              ·linarith only[b,f10,f13,kI,f20_1,c,f33_1,f3_1,f4,f9,wG,wH,yX]
              ·linarith only[b,f10,f11,f111,f13,kI,f19_1,f33,f3_1,f9,k,wH,yW,yX]
             ·obtain yY|yY:=lt_or_ge x1 5
              ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,yW,yY]
              ·obtain yZ|yZ:=lt_or_ge t 6
               ·linarith only[b,f10,f11,f111,f13,kI,f19_1,c,f3_1,f9,k,yY,yZ]
               ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,k,yZ]
         ·obtain y0|y0:=lt_or_ge x4 1
          ·linarith only[f32_1,J,y0]
          ·linarith only[b,f10,f11,kI,f19_1,c,f32,f3_1,f6_1,f9,d,k,wF,y0]
         ·obtain wI|wI:=lt_or_ge x1 2
          ·linarith only[f19_1,d,g2_1,wI]
          ·obtain wJ|wJ:=lt_or_ge t 3
           ·obtain y2|y2:=lt_or_ge x3 1
            ·linarith only[b,f10,f13,kI,f20_1,c,f31_1,f9,d,g1,wI,y2]
            ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f6,f9,g1,k,wI,wJ,y2]
           ·obtain vo|vo:=lt_or_ge x1 3
            ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,wJ,vo]
            ·obtain wK|wK:=lt_or_ge t 4
             ·obtain y3|y3:=lt_or_ge x4 2
              ·linarith only[f32_1,wJ,y3]
              ·linarith only[f32,wK,y3]
             ·obtain wL|wL:=lt_or_ge x1 4
              ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,wK,wL]
              ·obtain y4|y4:=lt_or_ge t 5
               ·obtain y5|y5:=lt_or_ge x5 4
                ·linarith only[b,f10,f13,kI,f20_1,c,f33_1,f3_1,f4,f9,wK,wL,y5]
                ·linarith only[b,f10,f11,f111,f13,kI,f19_1,f33,f3_1,f9,k,wL,y4,y5]
               ·obtain y6|y6:=lt_or_ge x1 5
                ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,y4,y6]
                ·obtain y7|y7:=lt_or_ge t 6
                 ·linarith only[b,f10,f11,f111,f13,kI,f19_1,c,f3_1,f9,k,y6,y7]
                 ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,k,y7]
         ·obtain y8|y8:=lt_or_ge x4 1
          ·linarith only[f32_1,J,y8]
          ·linarith only[b,f10,f13,kI,f19_1,c,f32,f4_1,f6_1,f9,d,y8]
         ·obtain wM|wM:=lt_or_ge x1 4
          ·linarith only[f11,f13,c,d,g2_1,k,wM]
          ·obtain y9|y9:=lt_or_ge t 5
           ·obtain ua|ua:=lt_or_ge x5 4
            ·linarith only[f13,f20_1,c,f33_1,f6,d,g2,wM,ua]
            ·linarith only[b,f10,f111,f13,jW,f19_1,f33,f9,g1,g3,k,wM,y9,ua]
           ·obtain ub|ub:=lt_or_ge x1 5
            ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,y9,ub]
            ·obtain uc|uc:=lt_or_ge t 6
             ·linarith only[b,f10,f11,f111,f13,kI,f19_1,c,f3_1,f9,k,ub,uc]
             ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,k,uc]
         ·linarith only[f20_1,d]
         ·linarith only[f19_1,d]
    ·obtain g|g:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,g]
     ·obtain f|f|f|f|f|f|f|f:=f
      ·linarith only[f20,f]
      ·linarith only[f13,f20_1,f,f6,f7]
      ·linarith only[f13,f20,c,f,f7]
      ·linarith only[f13,f20,f20_1,c,f,f7]
      ·linarith only[f13,f19_1,f20,f,f6,f7]
      ·linarith only[f13,f20,f20_1,c,f,f6,f7]
      ·obtain vp|vp:=lt_or_ge x5 0
       ·linarith only[f33_1,f,vp]
       ·obtain K|K:=lt_or_ge t 1
        ·linarith only[b,f10,f11,f13,kI,f19_1,f,f5,f6,f9,g,K]
        ·obtain wN|wN:=lt_or_ge x1 1
         ·linarith only[b,f10,f11,kI,f19_1,c,f3,f4_1,f6_1,f9,g,K,wN]
         ·obtain d|d|d|d|d|d|d|d|d|d:=d
          ·linarith only[f11,d,g]
          ·linarith only[b,f10,f13,kI,f19_1,c,f3_1,f4_1,f9,d,wN]
          ·obtain ud|ud:=lt_or_ge x4 1
           ·linarith only[f32_1,K,ud]
           ·linarith only[f32,d,ud]
          ·obtain vq|vq:=lt_or_ge x1 3
           ·linarith only[b,f10,f11,kI,f19_1,c,f4_1,f6_1,f9,d,g2_1,g,vq]
           ·obtain wO|wO:=lt_or_ge t 4
            ·obtain ue|ue:=lt_or_ge x4 2
             ·linarith only[f32_1,d,ue]
             ·linarith only[f32,wO,ue]
            ·obtain wP|wP:=lt_or_ge x1 4
             ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,g,wO,wP]
             ·obtain uf|uf:=lt_or_ge t 5
              ·obtain ug|ug:=lt_or_ge x5 4
               ·linarith only[b,f10,f13,kI,f20_1,c,f33_1,f3_1,f4,f9,wO,wP,ug]
               ·linarith only[b,f10,f11,f111,f13,kI,f19_1,f33,f3_1,f9,g,wP,uf,ug]
              ·obtain uh|uh:=lt_or_ge x1 5
               ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,g,uf,uh]
               ·obtain ui|ui:=lt_or_ge t 6
                ·linarith only[b,f10,f11,f111,f13,kI,f19_1,c,f3_1,f9,g,uh,ui]
                ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,g,ui]
          ·obtain uj|uj:=lt_or_ge x4 1
           ·linarith only[f32_1,K,uj]
           ·linarith only[b,f10,f11,kI,f19_1,c,f32,f3_1,f6_1,f9,d,g,wN,uj]
          ·obtain wQ|wQ:=lt_or_ge x1 2
           ·linarith only[f19_1,d,g2_1,wQ]
           ·obtain wR|wR:=lt_or_ge t 3
            ·obtain uk|uk:=lt_or_ge x6 1
             ·linarith only[b,f10,f13,kI,f20_1,c,f33_1,e,f6,f9,d,g1,wQ,uk]
             ·linarith only[b,f10,f11,f13,kI,f19_1,f33,f35,f6,f9,g1,g,wQ,wR,uk]
            ·obtain vr|vr:=lt_or_ge x1 3
             ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,g,wR,vr]
             ·obtain wS|wS:=lt_or_ge t 4
              ·obtain ul|ul:=lt_or_ge x4 2
               ·linarith only[f32_1,wR,ul]
               ·linarith only[f32,wS,ul]
              ·obtain wT|wT:=lt_or_ge x1 4
               ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,g,wS,wT]
               ·obtain um|um:=lt_or_ge t 5
                ·obtain un|un:=lt_or_ge x5 4
                 ·linarith only[b,f10,f13,kI,f20_1,c,f33_1,f3_1,f4,f9,wS,wT,un]
                 ·linarith only[b,f10,f11,f111,f13,kI,f19_1,f33,f3_1,f9,g,wT,um,un]
                ·obtain uo|uo:=lt_or_ge x1 5
                 ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,g,um,uo]
                 ·obtain up|up:=lt_or_ge t 6
                  ·linarith only[b,f10,f11,f111,f13,kI,f19_1,c,f3_1,f9,g,uo,up]
                  ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,g,up]
          ·obtain uq|uq:=lt_or_ge x4 1
           ·linarith only[f32_1,K,uq]
           ·linarith only[b,f10,f13,kI,f19_1,c,f32,f4_1,f6_1,f9,d,uq]
          ·obtain wU|wU:=lt_or_ge x6 2
           ·linarith only[f11,f13,f20_1,c,f33_1,e,f6,d,g,wU]
           ·obtain ur|ur:=lt_or_ge x1 4
            ·linarith only[f11,f19_1,c,f6_1,d,g2_1,g7,g,wU,ur]
            ·obtain us|us:=lt_or_ge t 5
             ·linarith only[b,f10,f111,f13,jW,f19_1,f9,g1,g3,g7,g,wU,ur,us]
             ·obtain ut|ut:=lt_or_ge x1 5
              ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,g,us,ut]
              ·obtain uu|uu:=lt_or_ge t 6
               ·linarith only[b,f10,f11,f111,f13,kI,f19_1,c,f3_1,f9,g,ut,uu]
               ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,g,uu]
          ·linarith only[f20_1,d]
          ·linarith only[f19_1,d]
      ·obtain L|L:=lt_or_ge t 1
       ·obtain uv|uv:=lt_or_ge x3 0
        ·linarith only[b,f10,f13,kI,f20_1,c,f31_1,f5,f7,f9,uv]
        ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f5,f6,f9,g,L,uv]
       ·obtain wV|wV:=lt_or_ge x1 1
        ·linarith only[b,f10,f11,kI,f19_1,c,f4_1,f6_1,f9,g2_1,g,L,wV]
        ·obtain d|d|d|d|d|d|d|d|d|d:=d
         ·linarith only[f11,d,g]
         ·linarith only[b,f10,f13,kI,f19_1,c,f3_1,f4_1,f9,d,wV]
         ·obtain uw|uw:=lt_or_ge x4 1
          ·linarith only[f32_1,L,uw]
          ·linarith only[f32,d,uw]
         ·obtain vs|vs:=lt_or_ge x1 3
          ·linarith only[b,f10,f11,kI,f19_1,c,f4_1,f6_1,f9,d,g2_1,g,vs]
          ·obtain ux|ux:=lt_or_ge t 4
           ·obtain uy|uy:=lt_or_ge x4 2
            ·linarith only[f32_1,d,uy]
            ·linarith only[f32,ux,uy]
           ·obtain wW|wW:=lt_or_ge x1 4
            ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,g,ux,wW]
            ·obtain uz|uz:=lt_or_ge t 5
             ·obtain uA|uA:=lt_or_ge ρ (-1)
              ·linarith only[f11,f13,f20_1,c,f6,g,uz,uA]
              ·obtain uB|uB:=lt_or_ge x3 2
               ·linarith only[b,f10,f13,kI,f20_1,c,f31_1,f3_1,f4,f9,wW,uB]
               ·linarith only[b,f10,f13,kI,f19_1,f31,f3_1,f4,f9,wW,uA,uB]
             ·obtain uC|uC:=lt_or_ge x1 5
              ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,g,uz,uC]
              ·obtain uD|uD:=lt_or_ge t 6
               ·linarith only[b,f10,f11,f111,f13,kI,f19_1,c,f3_1,f9,g,uC,uD]
               ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,g,uD]
         ·obtain uE|uE:=lt_or_ge x4 1
          ·linarith only[f32_1,L,uE]
          ·linarith only[b,f10,f11,kI,f19_1,c,f32,f3_1,f6_1,f9,d,g,wV,uE]
         ·obtain wX|wX:=lt_or_ge x1 2
          ·linarith only[f19_1,d,g2_1,wX]
          ·obtain wY|wY:=lt_or_ge t 3
           ·obtain uF|uF:=lt_or_ge x3 1
            ·linarith only[b,f10,f13,kI,f20_1,c,f31_1,f9,d,g1,wX,uF]
            ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f6,f9,g1,g,wX,wY,uF]
           ·obtain vt|vt:=lt_or_ge x1 3
            ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,g,wY,vt]
            ·obtain uG|uG:=lt_or_ge t 4
             ·obtain uH|uH:=lt_or_ge x4 2
              ·linarith only[f32_1,wY,uH]
              ·linarith only[f32,uG,uH]
             ·obtain wZ|wZ:=lt_or_ge x1 4
              ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,g,uG,wZ]
              ·obtain uI|uI:=lt_or_ge t 5
               ·obtain uJ|uJ:=lt_or_ge ρ (-1)
                ·linarith only[f11,f13,f20_1,c,f6,g,uI,uJ]
                ·obtain uK|uK:=lt_or_ge x3 2
                 ·linarith only[b,f10,f13,kI,f20_1,c,f31_1,f3_1,f4,f9,wZ,uK]
                 ·linarith only[b,f10,f13,kI,f19_1,f31,f3_1,f4,f9,wZ,uJ,uK]
               ·obtain uL|uL:=lt_or_ge x1 5
                ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,g,uI,uL]
                ·obtain uM|uM:=lt_or_ge t 6
                 ·linarith only[b,f10,f11,f111,f13,kI,f19_1,c,f3_1,f9,g,uL,uM]
                 ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,g,uM]
         ·obtain uN|uN:=lt_or_ge x4 1
          ·linarith only[f32_1,L,uN]
          ·linarith only[b,f10,f13,kI,f19_1,c,f32,f4_1,f6_1,f9,d,uN]
         ·obtain w0|w0:=lt_or_ge x1 4
          ·linarith only[f11,f13,c,d,g2_1,g,w0]
          ·obtain w1|w1:=lt_or_ge t 5
           ·obtain uO|uO:=lt_or_ge ρ (-1)
            ·linarith only[f11,f13,f20_1,c,f6,g,w1,uO]
            ·obtain uP|uP:=lt_or_ge x3 2
             ·linarith only[f13,f20_1,c,f31_1,d,g2,w0,uP]
             ·linarith only[b,f10,f111,f13,jW,f19_1,f9,g1,g4,w0,w1,uO,uP]
           ·obtain uQ|uQ:=lt_or_ge x1 5
            ·linarith only[b,f10,f11,jW,f19_1,c,f3_1,f6_1,f9,g2_1,g,w1,uQ]
            ·obtain uR|uR:=lt_or_ge t 6
             ·linarith only[b,f10,f11,f111,f13,kI,f19_1,c,f3_1,f9,g,uQ,uR]
             ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,g,uR]
         ·linarith only[f20_1,d]
         ·linarith only[f19_1,d]
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain w2|w2:=lt_or_ge x5 0
    ·linarith only[f13,f19,f20,j,f33_1,f6,f7,w2]
    ·obtain vu|vu:=lt_or_ge x6 0
     ·linarith only[f35_1,w2,vu]
     ·obtain uS|uS:=lt_or_ge x5 1
      ·obtain uT|uT:=lt_or_ge ρ 0
       ·obtain uU|uU:=lt_or_ge a 2
        ·linarith only[j,f8,uT,uU]
        ·linarith only[f13,f19,f20,j,f33_1,f6,uS,uU]
       ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f5,f6_1,f9,w2,uT]
      ·obtain uV|uV:=lt_or_ge x4 1
       ·linarith only[b,f10,f13,jW,f20_1,f32_1,f33,f5,f6,f8,f9,uS,uV]
       ·obtain uW|uW:=lt_or_ge x3 2
        ·linarith only[b,f10,jW,f20_1,c,f31_1,f32,f4_1,f6_1,f8,f9,uV,uW]
        ·linarith only[b,f10,f13,jW,f20_1,c,f31,f4_1,f8,f9,uW]
   ·linarith only[b,f10,f13,jW,f19_1,f20,c,f5,f7,f9]
 ·obtain e|e|e|e|e|e|e|e:=e
  ·linarith only[l,e]
  ·linarith only[f19,j,e,f6,f7]
  ·linarith only[oK,l,e,f7]
  ·linarith only[oK,f19,l,e,f7]
  ·linarith only[f19_1,j,l,e,f6,f7]
  ·linarith only[oK,f19,j,l,e,f6,f7]
  ·linarith only[b,f10,oK,jW,f19_1,j,f33,e,f4_1,f5,f6_1,f9]
  ·obtain f|f|f|f|f|f|f|f:=f
   ·linarith only[l,f]
   ·linarith only[f19,j,f,f6,f7]
   ·linarith only[oK,l,f,f7]
   ·linarith only[oK,f19,l,f,f7]
   ·linarith only[f19_1,j,l,f,f6,f7]
   ·linarith only[oK,f19,j,l,f,f6,f7]
   ·linarith only[b,f10,oK,jW,f19_1,j,f,f4_1,f5,f6_1,f9]
   ·obtain uX|uX:=lt_or_ge x4 1
    ·linarith only[f19,j,f32_1,f6,f7,uX]
    ·linarith only[b,f10,oK,jW,kI,f19_1,j,f32,f4_1,f6_1,f9,uX]
lemma iwg{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=194756*((8*a+20*ρ-8*τ))+2441952*(H)-305243*(y)-2441934*(τ)+3220957*(Ce 2 τ)+5679*(i)+426875*(m)-314632*((a%2))+2177929:=by
 have e:=ivs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzn s d b c)
 linarith only[e]
lemma ivt(H a i m t x0 x1 x2 x3 x4 x5 W F y ρ τ φ:ℤ)(hh:cuF H a i m t x0 x1 x2 x3 x4 x5 W F y ρ τ φ):
 0<=2441952*H+1558048*a+5679*i+426875*m-314632*x0-728414*W+3220957*F-305243*y+3895120*ρ-3999982*τ:=by
 obtain⟨_,_,⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,oK,jW,kI,d,⟨f19,f19_1⟩,f20,c,f,f26,f27,⟨f36,f36_1⟩,e,_,⟨f110,f110_1⟩,⟨f111,_⟩,f112,⟨f113,f113_1⟩,_,_,_,_,_,_,_,_,⟨_,g2_1⟩,_,_,_,_⟩:=hh
 by_contra! M
 have b:0 <=-2441952*H-1558048*a-5679*i-426875*m+314632*x0+728414*W-3220957*F+305243*y-3895120*ρ+3999982*τ-1:=by clear*-M;omega
 obtain c|c|c|c:=c
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f|f:=f
   ·linarith only[c,f]
   ·obtain P|P:=lt_or_ge t 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[b,f10,f13,jW,f20_1,c,f,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,P]
    ·obtain h2|h2:=lt_or_ge x1 1
     ·linarith only[b,f10,jW,f20_1,c,f,f27,f4_1,f6_1,f9,g2_1,P,h2]
     ·obtain Q|Q:=lt_or_ge t 2
      ·obtain R|R:=lt_or_ge x2 1
       ·linarith only[f36_1,P,R]
       ·linarith only[f36,Q,R]
      ·obtain S|S:=lt_or_ge x1 2
       ·linarith only[b,f10,jW,f20_1,c,f,f27,f3_1,f6_1,f9,g2_1,Q,S]
       ·obtain T|T:=lt_or_ge t 3
        ·linarith only[b,f10,f111,f13,jW,f20_1,c,f,f27,f3_1,f9,S,T]
        ·linarith only[b,f10,f13,jW,f20_1,c,f,f27,f4_1,f6_1,f9,T]
  ·linarith only[f20,c]
 ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
  ·obtain U|U:=lt_or_ge t 1
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[b,f10,f13,jW,f20,f20_1,c,f26_1,f5,f7,f9]
    ·linarith only[f13,f20_1,f6,f7,U]
   ·obtain V|V:=lt_or_ge x2 1
    ·linarith only[f36_1,U,V]
    ·linarith only[b,f10,oK,jW,kI,f19_1,f26,f26_1,f36,f5,f6_1,f9,V]
  ·obtain h|h:=lt_or_ge x2 1
   ·linarith only[f13,f19,f26,f36_1,f6,h]
   ·obtain e|e|e|e|e|e|e|e|e|e:=e
    ·obtain q|q:=lt_or_ge x3 1
     ·linarith only[b,f10,f110_1,f13,jW,f19_1,c,f27,f36,f4_1,f6_1,f9,q,h]
     ·linarith only[f110,e,q]
    ·obtain j|j:=lt_or_ge x3 2
     ·linarith only[f110_1,e,j]
     ·obtain d|d|d:=d
      ·linarith only[f110,d,j]
      ·obtain r|r:=lt_or_ge x3 3
       ·linarith only[f110_1,d,r]
       ·linarith only[b,f10,f110,f13,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,r,h]
      ·linarith only[b,f10,f110,f13,d,f19_1,c,f27,f36,f4_1,f6_1,f9,j,h]
    ·linarith only[f36,e,h]
    ·obtain s|s:=lt_or_ge x2 2
     ·linarith only[f36_1,e,s]
     ·linarith only[b,f10,f13,jW,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,s]
    ·obtain g|g:=lt_or_ge x1 1
     ·obtain k|k:=lt_or_ge ρ 1
      ·linarith only[b,f10,jW,f19_1,c,f27,f3,f36,f4_1,f6_1,f9,g,k,h]
      ·obtain d|d|d:=d
       ·linarith only[b,f10,kI,d,f19_1,f27,f3,f36,f4_1,f6_1,f9,g,k,h]
       ·linarith only[b,f10,oK,kI,d,f19_1,f27,f3,f36,f4_1,f6_1,f9,g,h]
       ·linarith only[b,f10,oK,d,f19_1,f27,f3,f36,f4_1,f6_1,f9,g,k,h]
     ·obtain l|l:=lt_or_ge ρ 1
      ·linarith only[b,f10,jW,f19,c,f27,f36,f4_1,f6_1,f9,e,l,h]
      ·obtain d|d|d:=d
       ·obtain u|u:=lt_or_ge x3 2
        ·linarith only[b,f10,f110_1,jW,f19_1,f27,f36,f3_1,f6_1,f9,e,g,l,u,h]
        ·linarith only[f110,d,u]
       ·linarith only[b,f10,kI,d,f19_1,c,f27,f36,f3_1,f6_1,f9,e,g,h]
       ·linarith only[b,f10,d,f19_1,c,f27,f36,f3_1,f6_1,f9,e,g,l,h]
    ·obtain N|N:=lt_or_ge x1 2
     ·linarith only[f19_1,e,g2_1,N]
     ·obtain v|v:=lt_or_ge t 3
      ·linarith only[f13,f6,e,v]
      ·obtain w|w:=lt_or_ge x2 2
       ·linarith only[f36_1,v,w]
       ·linarith only[b,f10,f13,jW,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,w]
    ·obtain d|d|d:=d
     ·obtain n|n:=lt_or_ge x3 2
      ·obtain x|x:=lt_or_ge x4 1
       ·linarith only[b,f10,f110_1,f113_1,jW,f19_1,f27,f36,f4_1,f6_1,f9,e,n,x,h]
       ·linarith only[b,f10,f110_1,f113,f13,jW,f19_1,f27,f4_1,f9,e,n,x]
      ·linarith only[f110,d,n]
     ·obtain z|z:=lt_or_ge x3 3
      ·linarith only[f110_1,d,z]
      ·linarith only[b,f10,f110,f13,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,z,h]
     ·linarith only[b,f10,f13,d,f19_1,c,f27,f36,f4_1,f6_1,f9,e,h]
    ·linarith only[b,f10,f13,jW,kI,f19_1,c,f27,f4_1,f9,e]
    ·linarith only[f19,e]
    ·linarith only[f19_1,e]
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f|f:=f
   ·linarith only[f20,f]
   ·obtain o|o:=lt_or_ge t 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[b,f10,f13,jW,f20,f20_1,f,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,o]
    ·obtain O|O:=lt_or_ge x1 1
     ·linarith only[b,f10,f112,jW,f20_1,c,f27,f3,f4_1,f6_1,f9,o,O]
     ·obtain A|A:=lt_or_ge t 2
      ·obtain B|B:=lt_or_ge x2 1
       ·linarith only[f36_1,o,B]
       ·linarith only[f36,A,B]
      ·obtain C|C:=lt_or_ge x1 2
       ·linarith only[b,f10,jW,f20,f20_1,f,f27,f3_1,f6_1,f9,g2_1,A,C]
       ·obtain D|D:=lt_or_ge t 3
        ·linarith only[b,f10,f111,f13,jW,f20,f20_1,f,f27,f3_1,f9,C,D]
        ·linarith only[b,f10,f13,jW,f20,f20_1,f,f27,f4_1,f6_1,f9,D]
  ·obtain E|E:=lt_or_ge x2 1
   ·linarith only[f13,f20_1,f36_1,f6,f7,E]
   ·obtain G|G:=lt_or_ge x3 1
    ·linarith only[f110_1,f20,G]
    ·linarith only[b,f10,f110,f13,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,E,G]
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f|f:=f
   ·linarith only[f20,f]
   ·obtain p|p:=lt_or_ge t 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[b,f10,f13,jW,f20,f20_1,f,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,p]
    ·obtain I|I:=lt_or_ge x1 1
     ·linarith only[b,f10,jW,f20,f20_1,f,f27,f3,f4_1,f6_1,f9,p,I]
     ·obtain J|J:=lt_or_ge x0 1
      ·obtain K|K:=lt_or_ge x2 1
       ·linarith only[f36_1,p,K]
       ·linarith only[b,f10,f112,f13,jW,f20_1,c,f27,f36,f6_1,f9,J,K]
      ·obtain L|L:=lt_or_ge t 2
       ·linarith only[f13,f19,f3_1,f6,I,J,L]
       ·linarith only[b,f10,f112,f13,jW,f20_1,c,f27,f4_1,f6_1,f9,L]
  ·linarith only[b,f10,f13,jW,f19_1,f20,c,f27,f5,f7,f9]
lemma iwh{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=194756*((8*a+20*ρ-8*τ))+2441952*(H)-305243*(y)-2441934*(τ)+3220957*(Ce 2 τ)+5679*(i)+426875*(m)-314632*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have e:=ivt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzo s d b c)
 linarith only[e]
lemma ivu(H a i m t x0 x1 x2 x3 x4 x5 e y ρ τ φ:ℤ)(f:cuG H a i m t x0 x1 x2 x3 x4 x5 e y ρ τ φ):
 0<=2441952*H+1558048*a+5679*i+426875*m-314632*x0+3220957*e-305243*y+3895120*ρ-3999982*τ-393693:=by
 obtain⟨_,_,_,⟨f6,f6_1⟩,_,f9,f10,_,f13,oK,jW,kI,⟨f19,f19_1⟩,_,⟨f22,f22_1⟩,⟨f25,f25_1⟩,_,_,_,_,_,_,_,_,_,_,_,_,⟨g1,_⟩,_,_,_,_,⟨_,g6_1⟩⟩:=f
 by_contra! b
 have c:0 <=-2441952*H-1558048*a-5679*i-426875*m+314632*x0-3220957*e+305243*y-3895120*ρ+3999982*τ+393692:=by clear*-b;omega
 obtain d|d:=lt_or_ge x2 1
 ·linarith only[f13,f19,f22,f25_1,f6,d]
 ·linarith only[c,f10,oK,jW,kI,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,d]
lemma iwi{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=194756*((8*a+20*ρ-8*τ))+2441952*(H)-305243*(y)-2441934*(τ)+3220957*(Ce 2 τ)+5679*(i)+426875*(m)-314632*((a%2))-393693:=by
 have e:=ivu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzp s d b c)
 linarith only[e]
lemma ivv(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ)(hh:cuH H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=2441952*H+1558048*a+5679*i+426875*m-314632*x0+3220957*xC-305243*y+3895120*ρ-3999982*τ:=by
 obtain⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,j,x,⟨f19,f19_1⟩,b,_,f,e,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f37,f37_1⟩,_,_,_,h,g,d,_,_,⟨f111,_⟩,_,⟨_,f113_1⟩,⟨_,f114_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,⟨g4,g4_1⟩,⟨g5,_⟩,_,_,⟨_,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! wV
 have c:0 <=-2441952*H-1558048*a-5679*i-426875*m+314632*x0-3220957*xC+305243*y-3895120*ρ+3999982*τ-1:=by clear*-wV;omega
 obtain e|e|e:=e
 ·obtain h|h|h|h|h|h|h|h:=h
  ·linarith only[c,f10,f13,jW,f19,e,h,f5,f7,f9]
  ·linarith only[f13,f19,h,f6,f7]
  ·obtain h1|h1:=lt_or_ge x6 0
   ·linarith only[f13,oK,f19,f35_1,h,f6,f7,h1]
   ·obtain b|b:=b
    ·linarith only[c,f10,f13,jW,f19,b,e,f5,f7,f9]
    ·obtain f|f|f|⟨f,k⟩:=f
     ·linarith only[c,f10,f13,jW,f19,f,e,f5,f7,f9]
     ·obtain h2|h2:=lt_or_ge x7 0
      ·linarith only[f37_1,h1,h2]
      ·obtain h3|h3:=lt_or_ge x0 1
       ·obtain h4|h4:=lt_or_ge a 1
        ·linarith only[c,f10,f13,jW,b,f,f35,f6_1,f9,h1,h3,h4]
        ·linarith only[c,f10,f13,jW,f19,e,h,f9,h3,h4]
       ·linarith only[c,f10,f13,jW,f19,e,h,f5,f9,h3]
     ·obtain h5|h5:=lt_or_ge x7 0
      ·linarith only[f37_1,h1,h5]
      ·obtain h6|h6:=lt_or_ge a 1
       ·linarith only[c,f10,f13,jW,b,f,e,f35,f6_1,f9,h1,h6]
       ·linarith only[c,f10,f13,jW,f19,f,e,h,f9,h6]
     ·linarith only[oK,f,h,f8]
  ·linarith only[oK,f19,h,f7,f8]
  ·linarith only[f13,f19_1,h,f6,f7,f8]
  ·linarith only[f13,oK,f19,h,f6,f7,f8]
  ·obtain b|b:=b
   ·linarith only[c,f10,f13,jW,f19,b,e,f5,f7,f9]
   ·obtain g|g|g|g|g|g|g|g:=g
    ·linarith only[c,f10,f13,oK,jW,f19,e,g,f5,f9]
    ·linarith only[f13,f19,g,f6,f7]
    ·obtain f|f|f|⟨f,k⟩:=f
     ·linarith only[c,f10,f13,jW,f19,f,e,f5,f7,f9]
     ·obtain h7|h7:=lt_or_ge x6 0
      ·linarith only[f35_1,h,h7]
      ·obtain h8|h8:=lt_or_ge x7 0
       ·linarith only[f37_1,h7,h8]
       ·obtain h9|h9:=lt_or_ge x0 1
        ·obtain we|we:=lt_or_ge a 1
         ·linarith only[c,f10,f13,jW,b,f,h,f6_1,f9,we,h9]
         ·linarith only[c,f10,f13,jW,f19,e,g,f9,we,h9]
        ·linarith only[c,f10,f13,jW,f19,e,g,f5,f9,h9]
     ·obtain wf|wf:=lt_or_ge x6 0
      ·linarith only[f35_1,h,wf]
      ·obtain wW|wW:=lt_or_ge x7 0
       ·linarith only[f37_1,wf,wW]
       ·obtain wg|wg:=lt_or_ge a 1
        ·linarith only[c,f10,f13,oK,jW,b,f,h,f6_1,f9,wg]
        ·linarith only[c,f10,f13,jW,f19,f,e,g,f9,wg]
     ·linarith only[oK,f,g,f8]
    ·linarith only[oK,f19,g,f7,f8]
    ·linarith only[f13,b,g,f6,f7,f8]
    ·linarith only[f13,oK,h,g,f6,f7,f8]
    ·obtain wX|wX:=lt_or_ge x7 0
     ·linarith only[f37_1,g,wX]
     ·obtain z|z:=lt_or_ge a 3
      ·obtain n|n:=lt_or_ge x1 1
       ·obtain K|K:=lt_or_ge t 1
        ·linarith only[c,f10,f13,jW,b,h,f5,f6,f9,g9,gC,K]
        ·obtain f|f|f|⟨f,k⟩:=f
         ·linarith only[c,f10,oK,jW,b,f,f4_1,f6_1,f9,g2_1,n,K]
         ·obtain wh|wh:=lt_or_ge x4 0
          ·linarith only[c,f10,jW,b,f,f3,f33_1,h,f4_1,f6_1,f9,n,wh]
          ·linarith only[c,f10,jW,b,f,f33,f4_1,f6_1,f9,g2_1,n,K,wh]
         ·linarith only[c,f10,oK,jW,b,f,f3,f35,g,f6_1,f9,n,K]
         ·linarith only[oK,f,f8,z]
       ·obtain wi|wi:=lt_or_ge x4 0
        ·linarith only[c,f10,kI,b,e,f33_1,f35,f3_1,g,f6_1,f9,z,n,wi]
        ·obtain wj|wj:=lt_or_ge x2 1
         ·linarith only[c,f10,f13,jW,f19,e,f3_1,f4,f9,gdv,n,wj]
         ·linarith only[c,f10,f11,f13,kI,b,f33,f3_1,f9,z,n,wi,wj]
      ·obtain o|o:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,z,o]
       ·obtain d|d|d|d|d|d|d|d|d|d:=d
        ·linarith only[c,f10,f13,jW,b,e,f4_1,f6_1,f9,d,o]
        ·obtain wk|wk:=lt_or_ge x1 2
         ·linarith only[c,f10,kI,b,f3,h,f4_1,f6_1,f9,d,o,wk]
         ·obtain wl|wl:=lt_or_ge x2 2
          ·linarith only[f11_1,d,wl]
          ·linarith only[c,f10,f11,f13,kI,b,e,f35,f3_1,g,f6_1,f9,wk,wl]
        ·linarith only[d,o]
        ·obtain wY|wY:=lt_or_ge x1 3
         ·linarith only[c,f10,jW,kI,b,e,f4_1,f6_1,f9,d,g2_1,wY]
         ·obtain wm|wm:=lt_or_ge x5 2
          ·linarith only[f34_1,d,wm]
          ·linarith only[c,f10,f13,jW,kI,b,e,f34,f4_1,f6_1,f9,wm]
        ·obtain wn|wn:=lt_or_ge x4 0
         ·obtain wo|wo:=lt_or_ge xC 1
          ·linarith only[oK,kI,f19,f33_1,z,wn,wo]
          ·linarith only[c,f10,b,e,f35,f3_1,g,f6_1,f9,d,g2_1,o,wo]
         ·linarith only[c,f10,jW,b,e,f33,f3_1,f6_1,f9,d,g2_1,o,wn]
        ·obtain R|R:=lt_or_ge t 3
         ·linarith only[f13,f6,d,R]
         ·obtain wZ|wZ:=lt_or_ge x1 3
          ·linarith only[c,f10,jW,kI,b,f3,e,f4_1,f6_1,f9,R,wZ]
          ·obtain wp|wp:=lt_or_ge x5 2
           ·linarith only[f34_1,R,wp]
           ·linarith only[c,f10,f13,jW,kI,b,e,f34,f4_1,f6_1,f9,wp]
        ·linarith only[c,f10,f13,kI,b,f35,g,f4_1,f6_1,f9,d,o]
        ·linarith only[c,f10,f13,jW,kI,f19,e,f4_1,f9,d]
        ·linarith only[f19,d]
        ·linarith only[b,d]
    ·obtain L|L:=lt_or_ge x6 0
     ·linarith only[f35_1,h,L]
     ·obtain A|A:=lt_or_ge a 3
      ·obtain p|p:=lt_or_ge x1 1
       ·obtain M|M:=lt_or_ge t 1
        ·linarith only[c,f10,f13,jW,b,h,f5,f6,f9,g9,gC,M]
        ·obtain f|f|f|⟨f,k⟩:=f
         ·linarith only[c,f10,jW,b,f,f3,e,f4_1,f6_1,f9,p,M]
         ·obtain wq|wq:=lt_or_ge x4 0
          ·linarith only[c,f10,jW,b,f,f33_1,f35,f4_1,f6_1,f9,g2_1,L,p,wq]
          ·linarith only[c,f10,jW,b,f,f33,f4_1,f6_1,f9,g2_1,p,M,wq]
         ·linarith only[c,f10,oK,jW,b,f,f3,h,f6_1,f9,p,M]
         ·linarith only[oK,f,f8,A]
       ·obtain wr|wr:=lt_or_ge x4 0
        ·linarith only[c,f10,kI,b,e,f33_1,f3_1,h,f6_1,f9,A,p,wr]
        ·obtain ws|ws:=lt_or_ge x2 1
         ·linarith only[c,f10,f13,jW,f19,e,f3_1,f4,f9,gdv,p,ws]
         ·linarith only[c,f10,f11,f13,kI,b,f33,f3_1,f9,A,p,wr,ws]
      ·obtain q|q:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,A,q]
       ·obtain d|d|d|d|d|d|d|d|d|d:=d
        ·linarith only[c,f10,f13,jW,b,e,f4_1,f6_1,f9,d,q]
        ·obtain wt|wt:=lt_or_ge x1 2
         ·linarith only[c,f10,kI,b,f3,f35,f4_1,f6_1,f9,d,L,q,wt]
         ·obtain wu|wu:=lt_or_ge x2 2
          ·linarith only[f11_1,d,wu]
          ·linarith only[c,f10,f11,f13,kI,b,e,f35,f3_1,f6_1,f9,L,wt,wu]
        ·linarith only[d,q]
        ·obtain w0|w0:=lt_or_ge x1 3
         ·linarith only[c,f10,jW,kI,b,f3,e,f4_1,f6_1,f9,d,w0]
         ·obtain wv|wv:=lt_or_ge x5 2
          ·linarith only[f34_1,d,wv]
          ·linarith only[c,f10,f13,jW,kI,b,e,f34,f4_1,f6_1,f9,wv]
        ·obtain ww|ww:=lt_or_ge x4 0
         ·obtain wx|wx:=lt_or_ge xC 1
          ·linarith only[oK,kI,f19,f33_1,A,ww,wx]
          ·linarith only[c,f10,b,e,f3_1,h,f6_1,f9,d,g2_1,q,wx]
         ·linarith only[c,f10,jW,b,e,f33,f3_1,f6_1,f9,d,g2_1,q,ww]
        ·obtain S|S:=lt_or_ge t 3
         ·linarith only[f13,f6,d,S]
         ·obtain w1|w1:=lt_or_ge x1 3
          ·linarith only[c,f10,jW,kI,b,f3,e,f4_1,f6_1,f9,S,w1]
          ·obtain wy|wy:=lt_or_ge x5 2
           ·linarith only[f34_1,S,wy]
           ·linarith only[c,f10,f13,jW,kI,b,e,f34,f4_1,f6_1,f9,wy]
        ·linarith only[c,f10,f13,kI,b,h,f4_1,f6_1,f9,d,q]
        ·linarith only[c,f10,f13,jW,kI,f19,e,f4_1,f9,d]
        ·linarith only[f19,d]
        ·linarith only[b,d]
  ·obtain g|g|g|g|g|g|g|g:=g
   ·linarith only[c,f10,f13,jW,f19,e,g,f5,f7,f9]
   ·linarith only[f13,f19,g,f6,f7]
   ·obtain T|T:=lt_or_ge x7 0
    ·linarith only[f13,oK,f19,f37_1,h,g,f6,f7,T]
    ·obtain b|b:=b
     ·linarith only[c,f10,f13,jW,f19,b,e,f5,f7,f9]
     ·obtain f|f|f|⟨f,k⟩:=f
      ·linarith only[c,f10,f13,jW,f19,f,e,f5,f7,f9]
      ·obtain U|U:=lt_or_ge x0 1
       ·obtain wz|wz:=lt_or_ge a 1
        ·linarith only[c,f10,f13,jW,b,f,f35,f37,f6_1,f9,T,U,wz]
        ·linarith only[c,f10,f13,jW,f19,e,g,f9,U,wz]
       ·linarith only[c,f10,f13,jW,f19,e,g,f5,f9,U]
      ·obtain wA|wA:=lt_or_ge a 1
       ·linarith only[c,f10,f13,jW,b,f,e,f35,f37,f6_1,f9,T,wA]
       ·linarith only[c,f10,f13,jW,f19,f,e,g,f9,wA]
      ·linarith only[oK,f,g,f8]
   ·linarith only[oK,f19,g,f7,f8]
   ·linarith only[f13,f19_1,g,f6,f7,f8]
   ·linarith only[f13,oK,f19,g,f6,f7,f8]
   ·obtain b|b:=b
    ·linarith only[c,f10,f13,jW,f19,b,e,f5,f7,f9]
    ·obtain N|N:=lt_or_ge x7 0
     ·linarith only[f37_1,g,N]
     ·obtain B|B:=lt_or_ge a 3
      ·obtain r|r:=lt_or_ge x1 1
       ·obtain O|O:=lt_or_ge t 1
        ·linarith only[c,f10,f13,oK,jW,b,f35,f37,f5,f6,f9,N,O]
        ·obtain f|f|f|⟨f,k⟩:=f
         ·linarith only[c,f10,oK,jW,b,f,f4_1,f6_1,f9,g2_1,r,O]
         ·obtain wB|wB:=lt_or_ge x4 0
          ·linarith only[c,f10,jW,b,f,f33_1,f35,g,f4_1,f6_1,f9,g2_1,r,wB]
          ·linarith only[c,f10,jW,b,f,f33,f4_1,f6_1,f9,g2_1,r,O,wB]
         ·linarith only[c,f10,oK,jW,b,f,f3,f35,g,f6_1,f9,r,O]
         ·linarith only[oK,f,f8,B]
       ·obtain wC|wC:=lt_or_ge x4 0
        ·linarith only[c,f10,kI,b,e,f33_1,f35,f37,f3_1,f6_1,f9,N,B,r,wC]
        ·obtain wD|wD:=lt_or_ge x2 1
         ·linarith only[c,f10,f13,jW,f19,e,f3_1,f4,f9,gdv,r,wD]
         ·linarith only[c,f10,f11,f13,kI,b,f33,f3_1,f9,B,r,wC,wD]
      ·obtain s|s:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,B,s]
       ·obtain d|d|d|d|d|d|d|d|d|d:=d
        ·linarith only[c,f10,f13,jW,b,e,f4_1,f6_1,f9,d,s]
        ·obtain wE|wE:=lt_or_ge x1 2
         ·linarith only[c,f10,kI,b,f3,f35,g,f4_1,f6_1,f9,d,s,wE]
         ·obtain wF|wF:=lt_or_ge x2 2
          ·linarith only[f11_1,d,wF]
          ·linarith only[c,f10,f11,f13,kI,b,e,f35,f3_1,g,f6_1,f9,wE,wF]
        ·linarith only[d,s]
        ·obtain w2|w2:=lt_or_ge x1 3
         ·linarith only[c,f10,jW,kI,b,e,f4_1,f6_1,f9,d,g2_1,w2]
         ·obtain wG|wG:=lt_or_ge x5 2
          ·linarith only[f34_1,d,wG]
          ·linarith only[c,f10,f13,jW,kI,b,e,f34,f4_1,f6_1,f9,wG]
        ·obtain wH|wH:=lt_or_ge x4 0
         ·obtain wI|wI:=lt_or_ge xC 1
          ·linarith only[oK,kI,f19,f33_1,B,wH,wI]
          ·linarith only[c,f10,b,e,f35,f37,f3_1,f6_1,f9,d,g2_1,N,s,wI]
         ·linarith only[c,f10,jW,b,e,f33,f3_1,f6_1,f9,d,g2_1,s,wH]
        ·obtain V|V:=lt_or_ge t 3
         ·linarith only[f13,f6,d,V]
         ·obtain w3|w3:=lt_or_ge x1 3
          ·linarith only[c,f10,jW,kI,b,f3,e,f4_1,f6_1,f9,V,w3]
          ·obtain wJ|wJ:=lt_or_ge x5 2
           ·linarith only[f34_1,V,wJ]
           ·linarith only[c,f10,f13,jW,kI,b,e,f34,f4_1,f6_1,f9,wJ]
        ·linarith only[c,f10,f13,kI,b,f35,g,f4_1,f6_1,f9,d,s]
        ·linarith only[c,f10,f13,jW,kI,f19,e,f4_1,f9,d]
        ·linarith only[f19,d]
        ·linarith only[b,d]
   ·obtain u|u:=lt_or_ge x3 1
    ·obtain l|l:=lt_or_ge x4 (-1)
     ·obtain w4|w4:=lt_or_ge xC 1
      ·linarith only[oK,kI,f19,f33_1,f7,l,w4]
      ·obtain W|W:=lt_or_ge x2 2
       ·linarith only[f11_1,oK,f19,f33_1,f7,l,W]
       ·obtain j|j|j:=j
        ·linarith only[f11,j,W]
        ·linarith only[c,f10,f12_1,f13,kI,j,f19,e,f4_1,f9,u]
        ·linarith only[c,f10,f11,f12_1,f13,j,f19,e,f4_1,f9,u,W]
     ·obtain b|b:=b
      ·linarith only[c,f10,f13,jW,f19,b,e,f5,f7,f9]
      ·obtain v|v:=lt_or_ge a 2
       ·obtain P|P:=lt_or_ge t 1
        ·obtain wK|wK:=lt_or_ge x7 0
         ·linarith only[f13,f19,f33,h,g,f6,f7,l,wK]
         ·linarith only[c,f10,f13,jW,b,f35,f37,f5,f6,f9,g9,gC,P,wK]
        ·obtain f|f|f|⟨f,k⟩:=f
         ·linarith only[c,f10,oK,jW,b,f,f5,f6_1,f9,v,P]
         ·obtain wL|wL:=lt_or_ge x5 1
          ·linarith only[f34_1,P,wL]
          ·linarith only[c,f10,jW,b,f,f33,f34,f5,f6_1,f9,l,v,wL]
         ·obtain wM|wM:=lt_or_ge x1 1
          ·linarith only[c,f10,oK,jW,b,f,f3,f33,f6_1,f9,l,P,wM]
          ·linarith only[g2,v,wM]
         ·linarith only[oK,f,f8,v]
       ·obtain C|C:=lt_or_ge x1 1
        ·linarith only[g2_1,v,C]
        ·obtain w|w:=lt_or_ge x5 1
         ·linarith only[f13,f19,f34_1,f6,v,w]
         ·obtain d|d|d|d|d|d|d|d|d|d:=d
          ·linarith only[c,f10,f13,jW,b,e,f34,f4_1,f6_1,f9,d,w]
          ·obtain w5|w5:=lt_or_ge x1 2
           ·linarith only[c,f10,kI,b,f34,f4_1,f6_1,f9,d,g2_1,g5,l,w,w5]
           ·obtain wN|wN:=lt_or_ge x2 2
            ·linarith only[f11_1,d,wN]
            ·linarith only[c,f10,f11,f13,kI,b,e,f33,f4_1,f9,l,wN]
          ·linarith only[f34,d,w]
          ·obtain w6|w6:=lt_or_ge x1 3
           ·linarith only[c,f10,jW,kI,b,e,f4_1,f6_1,f9,d,g2_1,w6]
           ·obtain wO|wO:=lt_or_ge x5 2
            ·linarith only[f34_1,d,wO]
            ·linarith only[c,f10,f13,jW,kI,b,e,f34,f4_1,f6_1,f9,wO]
          ·obtain wP|wP:=lt_or_ge x3 0
           ·linarith only[c,f10,jW,f19,e,f3_1,f9,d,g4_1,g9,gC,C,wP]
           ·obtain wQ|wQ:=lt_or_ge x4 0
            ·obtain wR|wR:=lt_or_ge xC 1
             ·linarith only[c,f10,f113_1,kI,f19,e,f9,g1,v,C,wQ,wR]
             ·linarith only[c,f10,b,e,f33,f34,f3_1,f6_1,f9,d,l,C,w,wR]
            ·linarith only[c,f10,jW,b,f33,f34,f3_1,f6_1,f9,d,g4,C,w,wP,wQ]
          ·obtain F|F:=lt_or_ge t 3
           ·linarith only[f13,f6,d,F]
           ·obtain w7|w7:=lt_or_ge x1 3
            ·linarith only[c,f10,jW,kI,b,f3,e,f4_1,f6_1,f9,F,w7]
            ·obtain wS|wS:=lt_or_ge x5 2
             ·linarith only[f34_1,F,wS]
             ·linarith only[c,f10,f13,jW,kI,b,e,f34,f4_1,f6_1,f9,wS]
          ·linarith only[c,f10,f13,kI,b,f33,f34,f4_1,f6_1,f9,d,l,w]
          ·linarith only[c,f10,f13,jW,kI,f19,e,f4_1,f9,d]
          ·linarith only[f19,d]
          ·linarith only[b,d]
    ·obtain D|D:=lt_or_ge x2 3
     ·obtain b|b:=b
      ·linarith only[c,f10,f12,f13,jW,f19_1,b,f5,f7,f9,u]
      ·obtain j|j|j:=j
       ·obtain wa|wa:=lt_or_ge x2 2
        ·obtain wT|wT:=lt_or_ge x7 0
         ·linarith only[f11_1,f12,f13,f19,h,g,f6,f7,u,wa,wT]
         ·linarith only[c,f10,f11_1,f12,f13,jW,b,f35,f37,f4_1,f6_1,f9,u,wa,wT]
        ·linarith only[f11,j,wa]
       ·linarith only[f11_1,j,D]
       ·linarith only[c,f10,f11_1,f12,f13,j,b,f5,f7,f9,u,D]
     ·obtain wb|wb:=lt_or_ge x7 (-2)
      ·obtain x|x|x:=x
       ·linarith only[f13,oK,x,f19,h,g,f6,f7,wb]
       ·linarith only[c,f10,f13,kI,x,f19,e,f5,f7,f9]
       ·linarith only[c,f10,f13,x,f19,e,h,g,f5,f6,f7,f9,wb]
      ·obtain b|b:=b
       ·linarith only[f11,b,D]
       ·obtain wc|wc:=lt_or_ge t 1
        ·linarith only[c,f10,f11,f13,kI,b,f35,f37,f5,f6,f9,D,wb,wc]
        ·obtain w8|w8:=lt_or_ge x1 1
         ·linarith only[c,f10,f11,kI,b,e,f4_1,f6_1,f9,g2_1,D,wc,w8]
         ·obtain wU|wU:=lt_or_ge x5 1
          ·linarith only[f34_1,wc,wU]
          ·linarith only[c,f10,f12,f13,kI,b,e,f34,f4_1,f6_1,f9,u,wU]
 ·obtain b|b:=b
  ·obtain Q|Q:=lt_or_ge x5 1
   ·linarith only[c,f10,f111,f114_1,f13,oK,jW,f19,b,f5,f9,Q]
   ·obtain w9|w9:=lt_or_ge x7 1
    ·linarith only[c,f10,jW,f19,b,e,f34,f5,f6_1,f9,g8_1,Q,w9]
    ·obtain wd|wd:=lt_or_ge x3 0
     ·obtain E|E:=lt_or_ge x4 2
      ·linarith only[f12_1,f19,e,f33_1,f34,f6_1,f8,E,Q,wd]
      ·obtain G|G:=lt_or_ge x5 2
       ·linarith only[f12_1,f13,f33,f34_1,f6,f8,E,G,wd]
       ·linarith only[c,f10,f13,jW,f19_1,e,f34,f4_1,f6_1,f8,f9,G]
     ·linarith only[c,f10,f12,f13,jW,f19_1,b,f34,f4_1,f6_1,f9,Q,wd]
  ·obtain I|I:=lt_or_ge t 1
   ·linarith only[c,f10,f13,oK,jW,b,e,f5,f6,f9,I]
   ·linarith only[c,f10,f13,jW,b,e,f4_1,f6_1,f8,f9,I]
 ·obtain b|b:=b
  ·obtain J|J:=lt_or_ge x5 1
   ·linarith only[c,f10,f111,f114_1,f13,oK,jW,f19,b,f5,f9,J]
   ·linarith only[c,f10,f13,jW,f19_1,e,f34,f4_1,f6_1,f8,f9,J]
  ·linarith only[c,f10,f13,oK,jW,b,e,f5,f9,g9,gC]
lemma iwj{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=194756*((8*a+20*ρ-8*τ))+2441952*(H)-305243*(y)-2441934*(τ)+3220957*(Ce 2 τ)+5679*(i)+426875*(m)-314632*((a%2))+0:=by
 have e:=ivv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzq s d b c)
 linarith only[e]
lemma iKT{j:ℕ}(d:2<=j):
 a9E ⟨194756,2441952,0,-305243,-2441934,3220957,0⟩ bhT 2 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=iwf s c b d
  norm_num[bhT,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwg s c b d
  norm_num[bhT,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwh s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[bhT,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iwi s c b d
  norm_num[bhT,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwj s c b d
  norm_num[bhT,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma iK3{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(e:4*U<=W+n0+n1)
 (paid:bhT.total
  ((⟨194756,2441952,0,-305243,-2441934,3220957,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado bhT
   3999979 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[bhT,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,e]
