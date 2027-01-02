import ProximityPrize.SubmissionBinaryLower.BPRowsB378b
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bmw:tK:=⟨6220307,3110141,7092643,1038170,107903,728414,426875⟩
lemma ivc(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ)(hh:cuD H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=2040362*H+1959638*a+107903*i+426875*m-1038170*x0+2449287*xC-112325*y+5101380*ρ-3999981*τ+6220307:=by
 obtain⟨_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,_,f13,oK,jW,kI,l,⟨f19,f19_1⟩,f20,g,p,c,⟨f27,f27_1⟩,_,⟨f29,f29_1⟩,_,_,_,f,e,d,_,⟨_,f110_1⟩,_,f112,⟨f113,f113_1⟩,⟨f114,f114_1⟩,_,h,_,_,⟨gC,_⟩,⟨g1,g1_1⟩,_,_,_,_,_,_,⟨g8,_⟩,⟨_,g9_1⟩⟩:=hh
 by_contra! wb
 have b:0 <=-2040362*H-1959638*a-107903*i-426875*m+1038170*x0-2449287*xC+112325*y-5101380*ρ+3999981*τ-6220308:=by clear*-wb;omega
 obtain c|c|c:=c
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain p|p:=p
   ·linarith only[p,c]
   ·linarith only[b,f10,f13,oK,jW,f20_1,p,c,f4_1,f9]
  ·linarith only[f20,c]
 ·obtain f|f|f|f|f|f|f|f:=f
  ·linarith only[b,f10,f13,jW,f19_1,c,f,f4_1,f5,f9]
  ·linarith only[f13,f19,f,f6,f7]
  ·linarith only[b,f10,f13,jW,f19_1,c,f,f4_1,f5,f9]
  ·linarith only[f112,f19,c,f,f7]
  ·linarith only[b,f10,f13,jW,f19_1,c,f,f5,f6,f9,g8,gC]
  ·linarith only[f112,f13,f19,c,f,f6,f7]
  ·obtain e|e|e|e|e|e|e|e:=e
   ·linarith only[b,f10,f13,jW,f19_1,c,e,f4_1,f5,f9]
   ·linarith only[f13,f19,e,f6,f7]
   ·linarith only[b,f10,f13,jW,f19_1,c,e,f4_1,f5,f9]
   ·linarith only[f112,f19,c,e,f7]
   ·linarith only[b,f10,f13,jW,f19_1,c,e,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,c,f,e,f6,f7]
   ·obtain h1|h1:=lt_or_ge x4 0
    ·linarith only[f29_1,e,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[b,f10,f114_1,f13,jW,f19,c,f27,e,f5,f6,f9,h2]
     ·obtain h3|h3:=lt_or_ge x8 2
      ·linarith only[b,f10,f114,jW,kI,f19_1,c,f4_1,f6_1,f9,g1_1,h2,h3]
      ·obtain g|g|g|g:=g
       ·linarith only[b,f10,f13,jW,f19_1,g,c,f4_1,f9,g1,h3]
       ·linarith only[b,f10,f13,jW,kI,f19_1,g,f4_1,f9,g1,h3]
       ·linarith only[b,f10,f13,jW,f19_1,g,c,f4_1,f9,g1,h3]
       ·linarith only[b,f10,f13,jW,f19_1,g,c,f4_1,f9,g1,h3]
   ·obtain h4|h4:=lt_or_ge x3 0
    ·linarith only[f27_1,f,h4]
    ·obtain h5|h5:=lt_or_ge x6 1
     ·linarith only[b,f10,f114_1,f13,jW,f19,c,f,f5,f6,f9,h5]
     ·obtain h6|h6:=lt_or_ge x8 2
      ·linarith only[b,f10,f114,jW,kI,f19_1,c,f4_1,f6_1,f9,g1_1,h5,h6]
      ·obtain g|g|g|g:=g
       ·linarith only[b,f10,f13,jW,f19_1,g,c,f4_1,f9,g1,h6]
       ·linarith only[b,f10,f13,jW,kI,f19_1,g,f4_1,f9,g1,h6]
       ·linarith only[b,f10,f13,jW,f19_1,g,c,f4_1,f9,g1,h6]
       ·linarith only[b,f10,f13,jW,f19_1,g,c,f4_1,f9,g1,h6]
  ·obtain e|e|e|e|e|e|e|e:=e
   ·linarith only[b,f10,f13,jW,f19_1,c,e,f4_1,f5,f9]
   ·linarith only[f13,f19,e,f6,f7]
   ·linarith only[b,f10,f13,jW,f19_1,c,e,f4_1,f5,f9]
   ·linarith only[f112,f19,c,e,f7]
   ·linarith only[b,f10,f13,jW,f19_1,c,e,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,f19,c,e,f6,f7]
   ·obtain h7|h7:=lt_or_ge x4 0
    ·linarith only[f29_1,e,h7]
    ·obtain h8|h8:=lt_or_ge x6 1
     ·linarith only[b,f10,f114_1,f13,jW,f19,c,f27,f29,f5,f6,f9,h7,h8]
     ·obtain h9|h9:=lt_or_ge x8 2
      ·linarith only[b,f10,f114,jW,kI,f19_1,c,f4_1,f6_1,f9,g1_1,h8,h9]
      ·obtain g|g|g|g:=g
       ·linarith only[b,f10,f13,jW,f19_1,g,c,f4_1,f9,g1,h9]
       ·linarith only[b,f10,f13,jW,kI,f19_1,g,f4_1,f9,g1,h9]
       ·linarith only[b,f10,f13,jW,f19_1,g,c,f4_1,f9,g1,h9]
       ·linarith only[b,f10,f13,jW,f19_1,g,c,f4_1,f9,g1,h9]
   ·obtain r|r:=lt_or_ge t 1
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[b,f10,f13,jW,f19,f20,c,f5,f6,f9,r]
     ·linarith only[b,f10,f13,jW,kI,f20_1,c,f5,f6,f9,r]
    ·obtain w|w:=lt_or_ge x6 1
     ·linarith only[f114_1,r,w]
     ·obtain o|o:=lt_or_ge x8 2
      ·linarith only[b,f10,f114,jW,kI,f19_1,c,f4_1,f6_1,f9,g1_1,w,o]
      ·obtain g|g|g|g:=g
       ·linarith only[b,f10,f13,jW,f19_1,g,c,f4_1,f9,g1,o]
       ·linarith only[b,f10,f13,jW,kI,f19_1,g,f4_1,f9,g1,o]
       ·linarith only[b,f10,f13,jW,f19_1,g,c,f4_1,f9,g1,o]
       ·linarith only[b,f10,f13,jW,f19_1,g,c,f4_1,f9,g1,o]
 ·obtain f|f|f|f|f|f|f|f:=f
  ·linarith only[b,f10,f13,jW,f19_1,c,f,f4_1,f5,f9]
  ·linarith only[f13,f19,f,f6,f7]
  ·linarith only[b,f10,f13,jW,f19_1,c,f,f5,f7,f9]
  ·linarith only[b,f10,f13,oK,jW,f19,f,f5,f7,f9]
  ·linarith only[b,f10,f13,jW,f19_1,c,f,f5,f6,f7,f9]
  ·linarith only[b,f10,f13,jW,f19,c,f,f5,f6,f7,f9]
  ·obtain e|e|e|e|e|e|e|e:=e
   ·linarith only[b,f10,f13,jW,f19_1,c,e,f4_1,f5,f9]
   ·linarith only[f13,f19,e,f6,f7]
   ·linarith only[b,f10,f13,jW,f19_1,c,e,f5,f7,f9]
   ·linarith only[b,f10,f112,oK,jW,f19,f,e,f5,f6_1,f9]
   ·linarith only[b,f10,f13,jW,f19_1,c,e,f5,f6,f7,f9]
   ·linarith only[f112,f13,oK,f,e,f6,f7]
   ·obtain d|d|d|d|d|d|d|d|d|d:=d
    ·obtain x|x:=lt_or_ge x1 1
     ·linarith only[b,f10,f110_1,f13,jW,f19_1,c,f4_1,f5,f9,x]
     ·linarith only[f11,d,x]
    ·obtain z|z:=lt_or_ge x1 2
     ·linarith only[f11_1,d,z]
     ·linarith only[b,f10,f11,f13,kI,f19_1,c,f27,e,f4_1,f6_1,f9,z]
    ·obtain wc|wc:=lt_or_ge x4 0
     ·linarith only[f29_1,e,wc]
     ·obtain wd|wd:=lt_or_ge x5 0
      ·linarith only[f113_1,f,d,wd]
      ·obtain A|A:=lt_or_ge x6 1
       ·linarith only[b,f10,f114_1,f13,jW,f19_1,c,f,f5,f6,f9,A]
       ·linarith only[f114,d,A]
    ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,d]
    ·obtain we|we:=lt_or_ge x4 0
     ·linarith only[f29_1,e,we]
     ·obtain B|B:=lt_or_ge x5 0
      ·linarith only[b,f10,f113_1,oK,kI,f19_1,c,f,f4_1,f6_1,f9,B]
      ·obtain C|C:=lt_or_ge x6 1
       ·linarith only[b,f10,f114_1,f13,jW,f19_1,c,f,f5,f6,f9,C]
       ·linarith only[b,f10,f113,f114,jW,f19_1,c,f4_1,f6_1,f9,d,B,C]
    ·obtain D|D:=lt_or_ge x8 2
     ·linarith only[f19_1,d,g9_1,D]
     ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f9,g1,D]
    ·linarith only[b,f10,f13,jW,kI,f19_1,f,f4_1,f6_1,f9,d]
    ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f9,d]
    ·linarith only[f19,d]
    ·linarith only[f19_1,d]
   ·obtain d|d|d|d|d|d|d|d|d|d:=d
    ·obtain E|E:=lt_or_ge x1 1
     ·linarith only[b,f10,f110_1,f13,jW,f19_1,c,f4_1,f5,f9,E]
     ·linarith only[f11,d,E]
    ·obtain G|G:=lt_or_ge x1 2
     ·linarith only[f11_1,d,G]
     ·linarith only[b,f10,f11,f13,kI,f19_1,c,f,f4_1,f6_1,f9,G]
    ·obtain I|I:=lt_or_ge x3 0
     ·linarith only[f27_1,f,I]
     ·obtain wf|wf:=lt_or_ge x5 0
      ·linarith only[f113_1,f,d,wf]
      ·obtain J|J:=lt_or_ge x6 1
       ·linarith only[b,f10,f114_1,f13,jW,f19_1,c,f27,f5,f6,f9,I,J]
       ·linarith only[f114,d,J]
    ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,d]
    ·obtain s|s:=lt_or_ge x3 0
     ·linarith only[f27_1,f,s]
     ·obtain K|K:=lt_or_ge x5 0
      ·linarith only[b,f10,f113_1,oK,kI,f19_1,c,f27,f4_1,f6_1,f9,s,K]
      ·obtain L|L:=lt_or_ge x6 1
       ·linarith only[b,f10,f114_1,f13,jW,f19_1,c,f27,f5,f6,f9,s,L]
       ·linarith only[b,f10,f113,f114,jW,f19_1,c,f4_1,f6_1,f9,d,K,L]
    ·obtain M|M:=lt_or_ge x8 2
     ·linarith only[f19_1,d,g9_1,M]
     ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f9,g1,M]
    ·linarith only[b,f10,f13,jW,kI,f19_1,f,f4_1,f6_1,f9,d]
    ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f9,d]
    ·linarith only[f19,d]
    ·linarith only[f19_1,d]
  ·obtain e|e|e|e|e|e|e|e:=e
   ·linarith only[b,f10,f13,jW,f19_1,c,e,f4_1,f5,f9]
   ·linarith only[f13,f19,e,f6,f7]
   ·linarith only[b,f10,f13,jW,f19_1,c,e,f5,f7,f9]
   ·linarith only[b,f10,f13,oK,jW,f19,e,f5,f7,f9]
   ·linarith only[b,f10,f13,jW,f19_1,c,e,f5,f6,f7,f9]
   ·linarith only[b,f10,f13,jW,f19,c,e,f5,f6,f7,f9]
   ·obtain d|d|d|d|d|d|d|d|d|d:=d
    ·obtain N|N:=lt_or_ge x1 1
     ·linarith only[b,f10,f110_1,f13,jW,f19_1,c,f4_1,f5,f9,N]
     ·linarith only[f11,d,N]
    ·obtain O|O:=lt_or_ge x1 2
     ·linarith only[f11_1,d,O]
     ·linarith only[b,f10,f11,f13,kI,f19_1,c,f27,e,f4_1,f6_1,f9,O]
    ·obtain wg|wg:=lt_or_ge x4 0
     ·linarith only[f29_1,e,wg]
     ·obtain P|P:=lt_or_ge x5 0
      ·linarith only[f113_1,f27,e,d,P]
      ·obtain Q|Q:=lt_or_ge x3 1
       ·linarith only[b,f10,f113,f13,jW,f19_1,c,f,f5,f6,f9,P,Q]
       ·linarith only[b,f10,f13,jW,f19_1,c,f27,f4_1,f6,f9,d,Q]
    ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f6_1,f9,d]
    ·obtain wh|wh:=lt_or_ge x4 0
     ·linarith only[f29_1,e,wh]
     ·obtain R|R:=lt_or_ge x5 0
      ·linarith only[b,f10,f113_1,oK,kI,f19_1,c,f27,e,f4_1,f6_1,f9,R]
      ·obtain S|S:=lt_or_ge x3 1
       ·linarith only[b,f10,f113,f13,jW,f19_1,c,f,f5,f6,f9,R,S]
       ·linarith only[b,f10,f13,jW,f19_1,c,f27,f4_1,f6_1,f9,d,S]
    ·obtain T|T:=lt_or_ge x8 2
     ·linarith only[f19_1,d,g9_1,T]
     ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f9,g1,T]
    ·linarith only[b,f10,f13,jW,kI,f19_1,f27,e,f4_1,f6_1,f9,d]
    ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f9,d]
    ·linarith only[f19,d]
    ·linarith only[f19_1,d]
   ·obtain n|n:=lt_or_ge t 1
    ·obtain q|q:=lt_or_ge x3 (-1)
     ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·linarith only[f13,oK,f19,f20,f,f6,f7,q]
      ·obtain u|u:=lt_or_ge ρ 1
       ·linarith only[oK,f20_1,c,f,f6,q,u]
       ·obtain l|l|l:=l
        ·obtain U|U:=lt_or_ge x1 2
         ·linarith only[f11_1,f13,f20_1,f,f6,f7,q,u,U]
         ·linarith only[f11,l,U]
        ·obtain V|V:=lt_or_ge x1 3
         ·linarith only[f11_1,l,V]
         ·obtain W|W:=lt_or_ge x3 (-4)
          ·obtain v|v:=lt_or_ge x4 (-2)
           ·obtain h|h|h:=h
            ·linarith only[h,f13,oK,f20_1,f,e,f6,f7,v]
            ·linarith only[b,f10,h,f13,oK,kI,f20_1,f5,f6,f9,n]
            ·linarith only[b,f10,h,f13,oK,f20_1,f,e,f5,f6,f9,n,v]
           ·linarith only[f29,W,v]
          ·linarith only[b,f10,f11,f13,kI,f19_1,f27,f5,f6,f9,n,V,W]
        ·linarith only[b,f10,f13,oK,l,f20_1,f5,f6,f9,n,u]
     ·obtain F|F:=lt_or_ge x4 0
      ·linarith only[e,q,F]
      ·linarith only[b,f10,f13,jW,f19_1,c,f27,f29,f5,f6,f9,n,F]
    ·obtain j|j:=lt_or_ge x6 1
     ·linarith only[f114_1,n,j]
     ·obtain k|k:=lt_or_ge x8 2
      ·obtain d|d|d|d|d|d|d|d|d|d:=d
       ·linarith only[b,f10,f114,jW,f19_1,c,f4_1,f6_1,f9,d,g1_1,j,k]
       ·linarith only[b,f10,f114,kI,f19_1,c,f4_1,f6_1,f9,d,g1_1,j,k]
       ·linarith only[f114,d,j]
       ·linarith only[b,f10,oK,jW,kI,f19_1,f4_1,f6_1,f9,d,g1_1,k]
       ·obtain wa|wa:=lt_or_ge x8 1
        ·linarith only[b,f10,f114,oK,jW,kI,f19_1,f4_1,f6_1,f9,g1_1,j,wa]
        ·linarith only[b,f10,f114,jW,kI,f19_1,c,f6_1,f9,d,g1,j,wa]
       ·linarith only[f19_1,d,g9_1,k]
       ·linarith only[b,f10,f114,kI,f19_1,c,f4_1,f6_1,f9,d,g1_1,j,k]
       ·linarith only[b,f10,f114,jW,f19_1,c,f4_1,f6_1,f9,d,g1_1,j,k]
       ·linarith only[f19,d]
       ·linarith only[f19_1,d]
      ·linarith only[b,f10,f13,jW,kI,f19_1,c,f4_1,f9,g1,k]
lemma iv0{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=255069*((8*a+20*ρ-8*τ))+2040362*(H)-80914*(a)-112325*(y)-1959429*(τ)+2449287*(Ce 2 τ)+107903*(i)+426875*(m)-1038170*((a%2))+6220307:=by
 have e:=ivc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzm s d b c)
 linarith only[e]
lemma ivd(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ)(hh:cuE H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ):
 0<=2040362*H+1959638*a+107903*i+426875*m-1038170*x0+2449287*xC-112325*y+5101380*ρ-3999981*τ+3110141:=by
 obtain⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,h,v,⟨f19,f19_1⟩,f20,e,n,f,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,_,⟨f35,f35_1⟩,_,_,_,g,d,c,_,_,_,_,_,_,_,_,_,⟨gdv,_⟩,_,⟨g1,_⟩,⟨g2,g2_1⟩,_,_,_,_,⟨g7,g7_1⟩,_⟩:=hh
 by_contra! xR
 have b:0 <=-2040362*H-1959638*a-107903*i-426875*m+1038170*x0-2449287*xC+112325*y-5101380*ρ+3999981*τ-3110142:=by clear*-xR;omega
 obtain f|⟨f,k⟩:=f
 ·obtain e|e|e|e:=e
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain n|n:=n
    ·linarith only[e,n]
    ·obtain h1|h1:=lt_or_ge x1 2
     ·obtain h2|h2:=lt_or_ge x4 1
      ·obtain h3|h3:=lt_or_ge x5 0
       ·linarith only[f13,f19,e,f,f33_1,f6,f7,h3]
       ·obtain h4|h4:=lt_or_ge x6 0
        ·linarith only[f35_1,h3,h4]
        ·obtain h5|h5:=lt_or_ge ρ 0
         ·linarith only[f13,f19,f,f32_1,f6,f8,h2,h5]
         ·linarith only[b,f10,f13,jW,f20_1,e,f33,f5,f6_1,f9,h3,h5]
      ·linarith only[b,f10,jW,f20_1,e,f,f32,f4_1,f6_1,f9,g2_1,h1,h2]
     ·obtain h6|h6:=lt_or_ge x6 1
      ·linarith only[f13,f19,e,f,f6,g2,g7_1,h1,h6]
      ·obtain h7|h7:=lt_or_ge x3 2
       ·linarith only[f19,e,f,f31_1,g2,h1,h7]
       ·obtain h8|h8:=lt_or_ge x4 2
        ·linarith only[b,f10,f13,jW,f20_1,f31,f32_1,f4_1,f6,f8,f9,h7,h8]
        ·obtain h9|h9:=lt_or_ge x6 2
         ·linarith only[f31,f32,g7_1,h7,h8,h9]
         ·obtain wX|wX:=lt_or_ge x3 3
          ·linarith only[b,f10,jW,f19,e,n,f31_1,f4_1,f6_1,f9,g7,wX,h9]
          ·obtain wY|wY:=lt_or_ge x1 5
           ·linarith only[b,f10,f13,jW,f20_1,f3,f31,f4_1,f8,f9,wX,wY]
           ·obtain wG|wG:=lt_or_ge x4 3
            ·linarith only[f13,f19,f32_1,f6,g2,wY,wG]
            ·obtain xS|xS:=lt_or_ge x5 7
             ·linarith only[b,f10,jW,f19,e,n,f32,f33_1,f4_1,f6_1,f9,wG,xS]
             ·obtain wH|wH:=lt_or_ge ρ (-5)
              ·obtain xT|xT:=lt_or_ge x6 4
               ·linarith only[f13,f19,e,n,f6,g7_1,wH,xT]
               ·obtain wZ|wZ:=lt_or_ge a 16
                ·linarith only[n,f8,wH,wZ]
                ·linarith only[b,f10,f13,jW,f20_1,e,n,f4_1,f9,wZ]
              ·linarith only[b,f10,f13,jW,f20_1,e,f32,f4_1,f6_1,f9,wG,wH]
   ·linarith only[f20,e]
  ·obtain g|g|g|g|g|g|g|g:=g
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain w0|w0:=lt_or_ge ρ 0
     ·linarith only[b,f10,f13,jW,f20_1,e,g,f4_1,f9,w0]
     ·linarith only[b,f10,f13,jW,f20_1,g,f5,f7,f9,w0]
    ·linarith only[f20,g]
   ·linarith only[f13,f19,g,f6,f7]
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain w1|w1:=lt_or_ge ρ 0
     ·linarith only[b,f10,jW,f20_1,e,g,f4_1,f8,f9,w1]
     ·linarith only[b,f10,f13,jW,f20,f20_1,f5,f7,f9,w1]
    ·linarith only[f20,f,g,f7]
   ·linarith only[f19,f,g,f7,f8]
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[f13,f20_1,g,f6,f7,f8]
    ·linarith only[f13,f19_1,f20,g,f6,f7]
   ·linarith only[f13,f19,f,g,f6,f7,f8]
   ·obtain d|d|d|d|d|d|d|d:=d
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain w2|w2:=lt_or_ge ρ 0
      ·linarith only[b,f10,f13,jW,f20_1,e,d,f4_1,f9,w2]
      ·linarith only[b,f10,f13,jW,f20_1,g,d,f5,f6_1,f9,w2]
     ·linarith only[f20,d]
    ·linarith only[f13,f19,d,f6,f7]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain w3|w3:=lt_or_ge ρ 0
      ·linarith only[b,f10,jW,f20_1,e,d,f4_1,f8,f9,w3]
      ·linarith only[b,f10,f13,jW,f20,f20_1,g,f5,f6_1,f9,w3]
     ·linarith only[f20,f,d,f7]
    ·linarith only[f19,f,d,f7,f8]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f20_1,d,f6,f7,f8]
     ·linarith only[f13,f19_1,f20,d,f6,f7]
    ·linarith only[f13,f,g,d,f6,f7,f8]
    ·obtain o|o:=lt_or_ge x1 1
     ·obtain xU|xU:=lt_or_ge x6 0
      ·linarith only[f35_1,d,xU]
      ·obtain wx|wx:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain w4|w4:=lt_or_ge ρ 0
         ·linarith only[f19,e,f6,f8,wx,w4]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,d,f5,f6_1,f9,w4]
        ·linarith only[b,f10,f13,jW,f19_1,f20,g,f5,f6,f9,wx]
       ·obtain w5|w5:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,f,f3,f31_1,f33,d,f4_1,f6_1,f9,o,w5]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,f,f4_1,f6_1,f9,g2_1,o,wx]
         ·obtain w6|w6:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,w6]
          ·linarith only[b,f10,f11,kI,f19_1,f31,f4_1,f6_1,f9,g2_1,o,wx,w5,w6]
     ·obtain c|c|c|c|c|c|c|c|c|c:=c
      ·obtain w7|w7:=lt_or_ge x2 1
       ·linarith only[b,f10,f13,jW,f19_1,e,f3_1,f4_1,f9,gdv,o,w7]
       ·linarith only[f11,c,w7]
      ·obtain wI|wI:=lt_or_ge x2 2
       ·linarith only[f11_1,c,wI]
       ·obtain h|h|h:=h
        ·linarith only[f11,h,wI]
        ·linarith only[b,f10,f13,kI,h,f19_1,e,g,f4_1,f6_1,f9]
        ·linarith only[b,f10,f11,f13,h,f19_1,e,g,f4_1,f6_1,f9,wI]
      ·obtain xV|xV:=lt_or_ge x3 0
       ·linarith only[f31_1,g,c,xV]
       ·obtain w8|w8:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,o,w8]
        ·linarith only[f32,c,w8]
      ·obtain w9|w9:=lt_or_ge x1 3
       ·obtain xa|xa:=lt_or_ge x4 2
        ·linarith only[f32_1,c,xa]
        ·linarith only[b,f10,jW,kI,f19_1,e,f3,f32,f4_1,f6_1,f9,w9,xa]
       ·linarith only[b,f10,f13,jW,kI,f19_1,e,f3_1,f4_1,f9,w9]
      ·obtain wy|wy:=lt_or_ge x3 0
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[f19,f20,f,f31_1,g2,o,wy]
        ·obtain xW|xW:=lt_or_ge x6 0
         ·linarith only[f35_1,d,xW]
         ·obtain xb|xb:=lt_or_ge xC 1
          ·linarith only[kI,f20_1,f,f31_1,g2,o,wy,xb]
          ·linarith only[b,f10,f20_1,f,f31_1,f33,f3_1,d,f6_1,f9,c,o,wy,xb]
       ·obtain xc|xc:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,o,xc]
        ·linarith only[b,f10,jW,e,f,f31,f32,f3_1,f6_1,f9,c,o,wy,xc]
      ·obtain wz|wz:=lt_or_ge x1 2
       ·linarith only[f19_1,c,g2_1,wz]
       ·obtain wJ|wJ:=lt_or_ge t 3
        ·obtain xd|xd:=lt_or_ge ρ 0
         ·linarith only[b,f10,f13,jW,e,f3_1,f4_1,f6,f9,wz,wJ,xd]
         ·obtain xX|xX:=lt_or_ge x6 0
          ·linarith only[f35_1,d,xX]
          ·obtain xe|xe:=lt_or_ge x2 2
           ·linarith only[b,f10,f11_1,f13,jW,f19_1,f3_1,f9,c,wz,xd,xe]
           ·linarith only[b,f10,f11,f13,kI,f19_1,f33,f3_1,d,f6,f9,wz,wJ,xe]
        ·obtain xf|xf:=lt_or_ge x1 3
         ·obtain xg|xg:=lt_or_ge x4 2
          ·linarith only[f32_1,wJ,xg]
          ·linarith only[b,f10,jW,kI,f19_1,e,f32,f3_1,f6_1,f9,g2_1,xf,xg]
         ·linarith only[b,f10,f13,jW,kI,f19_1,e,f3_1,f4_1,f9,xf]
      ·linarith only[b,f10,f13,kI,f19_1,f3_1,g,f4_1,f6_1,f9,c,o]
      ·linarith only[b,f10,f13,jW,kI,f19_1,e,f4_1,f9,c]
      ·linarith only[f19,c]
      ·linarith only[f19_1,c]
    ·obtain p|p:=lt_or_ge x1 1
     ·obtain wK|wK:=lt_or_ge x5 0
      ·linarith only[f33_1,g,wK]
      ·obtain wA|wA:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain xh|xh:=lt_or_ge ρ 0
         ·linarith only[f19,e,f6,f8,wA,xh]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f5,f6_1,f9,wK,xh]
        ·linarith only[b,f10,f13,jW,f19_1,f20,f33,f5,f6,f9,wK,wA]
       ·obtain xi|xi:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,f,f31_1,g,f4_1,f6_1,f9,g2_1,p,xi]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,f,f4_1,f6_1,f9,g2_1,p,wA]
         ·obtain xj|xj:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,xj]
          ·linarith only[b,f10,f11,kI,f19_1,f3,f31,f4_1,f6_1,f9,p,wA,xi,xj]
     ·obtain c|c|c|c|c|c|c|c|c|c:=c
      ·obtain xk|xk:=lt_or_ge x2 1
       ·linarith only[b,f10,f13,jW,f19_1,e,f3_1,f4_1,f9,gdv,p,xk]
       ·linarith only[f11,c,xk]
      ·obtain wL|wL:=lt_or_ge x2 2
       ·linarith only[f11_1,c,wL]
       ·obtain h|h|h:=h
        ·linarith only[f11,h,wL]
        ·linarith only[b,f10,f13,kI,h,f19_1,e,g,f4_1,f6_1,f9]
        ·linarith only[b,f10,f11,f13,h,f19_1,e,g,f4_1,f6_1,f9,wL]
      ·obtain xY|xY:=lt_or_ge x3 0
       ·linarith only[f31_1,g,c,xY]
       ·obtain xl|xl:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,p,xl]
        ·linarith only[f32,c,xl]
      ·obtain xm|xm:=lt_or_ge x1 3
       ·obtain xn|xn:=lt_or_ge x4 2
        ·linarith only[f32_1,c,xn]
        ·linarith only[b,f10,jW,kI,f19_1,e,f3,f32,f4_1,f6_1,f9,xm,xn]
       ·linarith only[b,f10,f13,jW,kI,f19_1,e,f3_1,f4_1,f9,xm]
      ·obtain wB|wB:=lt_or_ge x3 0
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[f19,f20,f,f31_1,g2,p,wB]
        ·obtain xZ|xZ:=lt_or_ge x5 0
         ·linarith only[f33_1,g,xZ]
         ·obtain xo|xo:=lt_or_ge xC 1
          ·linarith only[kI,f20_1,f,f31_1,g2,p,wB,xo]
          ·linarith only[b,f10,f20_1,f,f31_1,f3_1,g,f6_1,f9,c,p,wB,xo]
       ·obtain xp|xp:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,p,xp]
        ·linarith only[b,f10,jW,e,f,f31,f32,f3_1,f6_1,f9,c,p,wB,xp]
      ·obtain wM|wM:=lt_or_ge x1 2
       ·linarith only[f19_1,c,g2_1,wM]
       ·obtain wN|wN:=lt_or_ge t 3
        ·obtain wO|wO:=lt_or_ge x6 1
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[f13,f19,f20,e,f33_1,d,f6,c,wO]
          ·obtain xq|xq:=lt_or_ge x2 2
           ·linarith only[f11_1,f13,f20_1,e,f33_1,d,f6,c,wO,xq]
           ·linarith only[b,f10,f11,f13,kI,f19_1,g,f6,f9,g1,wM,wN,xq]
         ·linarith only[b,f10,f13,jW,f19_1,e,f33,f35,f3_1,f6,f9,wM,wN,wO]
        ·obtain xr|xr:=lt_or_ge x1 3
         ·obtain xs|xs:=lt_or_ge x4 2
          ·linarith only[f32_1,wN,xs]
          ·linarith only[b,f10,jW,kI,f19_1,e,f32,f3_1,f6_1,f9,g2_1,xr,xs]
         ·linarith only[b,f10,f13,jW,kI,f19_1,e,f3_1,f4_1,f9,xr]
      ·linarith only[b,f10,f13,kI,f19_1,f3_1,g,f4_1,f6_1,f9,c,p]
      ·linarith only[b,f10,f13,jW,kI,f19_1,e,f4_1,f9,c]
      ·linarith only[f19,c]
      ·linarith only[f19_1,c]
   ·obtain d|d|d|d|d|d|d|d:=d
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain xt|xt:=lt_or_ge x6 0
      ·linarith only[f13,f19,f,f35_1,g,d,f6,f7,xt]
      ·obtain xu|xu:=lt_or_ge ρ 0
       ·linarith only[b,f10,f13,jW,f20_1,e,d,f4_1,f9,xu]
       ·linarith only[b,f10,f13,jW,f20_1,d,f5,f6_1,f9,g7,xt,xu]
     ·linarith only[f20,d]
    ·linarith only[f13,f19,d,f6,f7]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain xv|xv:=lt_or_ge ρ 0
      ·linarith only[b,f10,jW,f20_1,e,d,f4_1,f8,f9,xv]
      ·linarith only[b,f10,f13,jW,f20,f20_1,f5,f7,f9,xv]
     ·linarith only[f20,f,d,f7]
    ·linarith only[f19,f,d,f7,f8]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f20_1,d,f6,f7,f8]
     ·linarith only[f13,f19_1,f20,d,f6,f7]
    ·linarith only[f13,f19,f,d,f6,f7,f8]
    ·obtain q|q:=lt_or_ge x1 1
     ·obtain x8|x8:=lt_or_ge x6 0
      ·linarith only[f35_1,d,x8]
      ·obtain wC|wC:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain xw|xw:=lt_or_ge ρ 0
         ·linarith only[f19,e,f6,f8,wC,xw]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,d,f5,f6_1,f9,xw]
        ·linarith only[b,f10,f13,jW,f19_1,f20,f33,d,f5,f6,f9,wC]
       ·obtain xx|xx:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,f,f31_1,f33,d,f4_1,f6_1,f9,g2_1,q,xx]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,f,f3,f4_1,f6_1,f9,q,wC]
         ·obtain xy|xy:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,xy]
          ·linarith only[b,f10,f11,kI,f19_1,f31,f4_1,f6_1,f9,g2_1,q,wC,xx,xy]
     ·obtain c|c|c|c|c|c|c|c|c|c:=c
      ·obtain xz|xz:=lt_or_ge x2 1
       ·linarith only[b,f10,f13,jW,f19_1,e,f3_1,f4_1,f9,gdv,q,xz]
       ·linarith only[f11,c,xz]
      ·obtain wP|wP:=lt_or_ge x2 2
       ·linarith only[f11_1,c,wP]
       ·obtain h|h|h:=h
        ·linarith only[f11,h,wP]
        ·linarith only[b,f10,f13,kI,h,f19_1,e,f33,d,f4_1,f6_1,f9]
        ·linarith only[b,f10,f11,f13,h,f19_1,e,f33,d,f4_1,f6_1,f9,wP]
      ·obtain x9|x9:=lt_or_ge x3 0
       ·linarith only[f31_1,f33,d,c,x9]
       ·obtain xA|xA:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,q,xA]
        ·linarith only[f32,c,xA]
      ·obtain xB|xB:=lt_or_ge x1 3
       ·obtain xD|xD:=lt_or_ge x4 2
        ·linarith only[f32_1,c,xD]
        ·linarith only[b,f10,jW,kI,f19_1,e,f3,f32,f4_1,f6_1,f9,xB,xD]
       ·linarith only[b,f10,f13,jW,kI,f19_1,e,f3_1,f4_1,f9,xB]
      ·obtain wD|wD:=lt_or_ge x3 0
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[f19,f20,f,f31_1,g2,q,wD]
        ·obtain xE|xE:=lt_or_ge x6 0
         ·linarith only[f35_1,d,xE]
         ·obtain xF|xF:=lt_or_ge xC 1
          ·linarith only[kI,f20_1,f,f31_1,g2,q,wD,xF]
          ·linarith only[b,f10,f20_1,f,f31_1,f33,f35,f3_1,f6_1,f9,c,q,wD,xE,xF]
       ·obtain xG|xG:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,q,xG]
        ·linarith only[b,f10,jW,e,f,f31,f32,f3_1,f6_1,f9,c,q,wD,xG]
      ·obtain wE|wE:=lt_or_ge x1 2
       ·linarith only[f19_1,c,g2_1,wE]
       ·obtain wQ|wQ:=lt_or_ge t 3
        ·obtain xH|xH:=lt_or_ge ρ 0
         ·linarith only[b,f10,f13,jW,e,f3_1,f4_1,f6,f9,wE,wQ,xH]
         ·obtain xI|xI:=lt_or_ge x2 2
          ·linarith only[b,f10,f11_1,f13,jW,f19_1,f3_1,f9,c,wE,xH,xI]
          ·linarith only[b,f10,f11,f13,kI,f19_1,f33,f3_1,d,f6,f9,wE,wQ,xI]
        ·obtain xJ|xJ:=lt_or_ge x1 3
         ·obtain xK|xK:=lt_or_ge x4 2
          ·linarith only[f32_1,wQ,xK]
          ·linarith only[b,f10,jW,kI,f19_1,e,f32,f3_1,f6_1,f9,g2_1,xJ,xK]
         ·linarith only[b,f10,f13,jW,kI,f19_1,e,f3_1,f4_1,f9,xJ]
      ·linarith only[b,f10,f13,kI,f19_1,f33,f3_1,d,f4_1,f6_1,f9,c,q]
      ·linarith only[b,f10,f13,jW,kI,f19_1,e,f4_1,f9,c]
      ·linarith only[f19,c]
      ·linarith only[f19_1,c]
    ·obtain l|l:=lt_or_ge t 1
     ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·obtain xL|xL:=lt_or_ge ρ 0
       ·linarith only[f19,e,f6,f8,l,xL]
       ·linarith only[b,f10,f13,jW,f20,f20_1,f4,f5,f9,xL]
      ·obtain wF|wF:=lt_or_ge ρ 1
       ·linarith only[f13,f20,f20_1,f,f6,l,wF]
       ·obtain h|h|h:=h
        ·obtain xM|xM:=lt_or_ge x2 2
         ·obtain xN|xN:=lt_or_ge x6 0
          ·linarith only[f11_1,f13,f20_1,g,d,f6,f7,wF,xM,xN]
          ·linarith only[b,f10,f13,jW,f19_1,f5,f6,f9,g7,l,wF,xN]
         ·linarith only[f11,h,xM]
        ·obtain xO|xO:=lt_or_ge x2 3
         ·linarith only[f11_1,h,xO]
         ·obtain xP|xP:=lt_or_ge x3 (-4)
          ·obtain wR|wR:=lt_or_ge x6 (-2)
           ·obtain v|v|v:=v
            ·linarith only[f13,v,f20_1,f,g,d,f6,f7,wR]
            ·obtain xQ|xQ:=lt_or_ge x2 5
             ·linarith only[f11_1,v,xQ]
             ·obtain J|J:=lt_or_ge ρ 4
              ·linarith only[f11,f20_1,e,f6,J,l,xQ]
              ·obtain K|K:=lt_or_ge x2 6
               ·linarith only[b,f10,f13,kI,f19_1,f5,f7,f9,gdv,J,K]
               ·linarith only[b,f10,f11,f13,kI,f20_1,f,f5,f6,f9,K,l]
            ·linarith only[b,f10,f13,v,f20_1,f,g,d,f5,f6,f9,l,wR]
           ·linarith only[f31_1,g7,l,xP,wR]
          ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f5,f6,f9,l,xO,xP]
        ·linarith only[b,f10,f13,h,f20_1,f,f5,f6,f9,l,wF]
     ·obtain j|j:=lt_or_ge x1 1
      ·obtain L|L:=lt_or_ge x4 1
       ·linarith only[f32_1,L,l]
       ·linarith only[b,f10,jW,kI,f19_1,f,f3,f32,f4_1,f6_1,f9,j,L]
      ·obtain c|c|c|c|c|c|c|c|c|c:=c
       ·obtain M|M:=lt_or_ge x2 1
        ·linarith only[b,f10,f13,jW,f19_1,e,f3_1,f4_1,f9,gdv,j,M]
        ·linarith only[f11,c,M]
       ·obtain w|w:=lt_or_ge x2 2
        ·linarith only[f11_1,c,w]
        ·obtain h|h|h:=h
         ·linarith only[f11,h,w]
         ·obtain x|x:=lt_or_ge x2 3
          ·linarith only[f11_1,h,x]
          ·obtain z|z:=lt_or_ge t 2
           ·obtain N|N:=lt_or_ge x4 1
            ·linarith only[f32_1,N,l]
            ·linarith only[f32,z,N]
           ·obtain O|O:=lt_or_ge x1 2
            ·obtain P|P:=lt_or_ge x3 (-3)
             ·linarith only[b,f10,kI,f19_1,e,f31_1,f3_1,f6_1,f9,g2_1,j,z,P]
             ·linarith only[b,f10,f11,kI,f19_1,f31,f3_1,f6_1,f9,g2_1,x,z,O,P]
            ·linarith only[b,f10,f11,f13,kI,f19_1,e,f3_1,f4_1,f9,x,O]
         ·linarith only[b,f10,f11,f13,h,f19_1,e,f3_1,f4_1,f9,j,w]
       ·obtain wS|wS:=lt_or_ge x3 0
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,f,f31_1,g2,j,wS]
         ·obtain Q|Q:=lt_or_ge x4 1
          ·linarith only[f32_1,Q,l]
          ·linarith only[f32,c,Q]
        ·obtain R|R:=lt_or_ge x4 1
         ·linarith only[f32_1,R,l]
         ·linarith only[f32,c,R]
       ·obtain S|S:=lt_or_ge x1 3
        ·obtain T|T:=lt_or_ge x4 2
         ·linarith only[f32_1,c,T]
         ·linarith only[b,f10,jW,kI,f19_1,e,f3,f32,f4_1,f6_1,f9,S,T]
        ·linarith only[b,f10,f13,jW,kI,f19_1,e,f3_1,f4_1,f9,S]
       ·obtain s|s:=lt_or_ge x3 0
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,f,f31_1,g2,j,s]
         ·obtain U|U:=lt_or_ge x4 1
          ·linarith only[f32_1,U,l]
          ·obtain wT|wT:=lt_or_ge xC 1
           ·linarith only[kI,f20_1,f,f31_1,g2,j,s,wT]
           ·obtain V|V:=lt_or_ge x2 2
            ·linarith only[f11_1,f20_1,f,f31_1,g2,j,s,V]
            ·linarith only[b,f10,f11,kI,f20_1,f,f32,f3_1,f6_1,f9,c,j,U,V]
        ·obtain W|W:=lt_or_ge x4 1
         ·linarith only[f32_1,W,l]
         ·linarith only[b,f10,jW,e,f,f31,f32,f3_1,f6_1,f9,c,j,s,W]
       ·obtain r|r:=lt_or_ge x1 2
        ·linarith only[f19_1,c,g2_1,r]
        ·obtain u|u:=lt_or_ge t 3
         ·obtain F|F:=lt_or_ge ρ 0
          ·linarith only[b,f10,f13,jW,e,f3_1,f4_1,f6,f9,r,u,F]
          ·obtain A|A:=lt_or_ge x2 2
           ·linarith only[b,f10,f11_1,f13,jW,f19_1,f3_1,f9,c,r,F,A]
           ·obtain h|h|h:=h
            ·linarith only[f11,h,A]
            ·linarith only[b,f10,f13,kI,h,f19_1,e,f3_1,f6,f9,r,u]
            ·linarith only[b,f10,f11,f13,h,e,f3_1,f4,f6,f9,r,u,A]
         ·obtain wa|wa:=lt_or_ge x1 3
          ·obtain wb|wb:=lt_or_ge x4 2
           ·linarith only[f32_1,u,wb]
           ·linarith only[b,f10,jW,kI,f19_1,e,f32,f3_1,f6_1,f9,g2_1,wa,wb]
          ·linarith only[b,f10,f13,jW,kI,f19_1,e,f3_1,f4_1,f9,wa]
       ·obtain h|h|h:=h
        ·linarith only[b,f10,f13,kI,h,f19_1,f3_1,f4,f9,c,j]
        ·obtain B|B:=lt_or_ge x2 3
         ·linarith only[f11_1,h,B]
         ·obtain C|C:=lt_or_ge t 2
          ·obtain wc|wc:=lt_or_ge x4 1
           ·linarith only[f32_1,wc,l]
           ·linarith only[f32,C,wc]
          ·obtain wd|wd:=lt_or_ge x1 2
           ·obtain we|we:=lt_or_ge x3 (-3)
            ·linarith only[b,f10,kI,f19_1,e,f31_1,f3_1,f6_1,f9,g2_1,j,C,we]
            ·linarith only[b,f10,f11,kI,f19_1,f31,f3_1,f6_1,f9,g2_1,B,C,wd,we]
           ·linarith only[b,f10,f11,f13,kI,f19_1,e,f3_1,f9,c,B,wd]
        ·linarith only[b,f10,f13,h,f19_1,e,f3_1,f4,f9,c,j]
       ·linarith only[b,f10,f13,jW,kI,f19_1,e,f4_1,f9,c]
       ·linarith only[f19,c]
       ·linarith only[f19_1,c]
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain n|n:=n
    ·linarith only[f20,n]
    ·obtain D|D:=lt_or_ge x1 2
     ·obtain wf|wf:=lt_or_ge x4 1
      ·obtain E|E:=lt_or_ge x5 0
       ·linarith only[f13,f19,f20,f,f33_1,f6,f7,E]
       ·obtain wU|wU:=lt_or_ge x6 0
        ·linarith only[f35_1,E,wU]
        ·obtain wg|wg:=lt_or_ge ρ 0
         ·linarith only[f13,f19,f,f32_1,f6,f8,wf,wg]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f5,f6_1,f9,E,wg]
      ·linarith only[b,f10,jW,f20_1,e,f3,f32,f4_1,f6_1,f8,f9,D,wf]
     ·obtain wV|wV:=lt_or_ge x6 1
      ·linarith only[f13,f19,f20,f,f6,g2,g7_1,D,wV]
      ·obtain G|G:=lt_or_ge x3 2
       ·linarith only[f19,f20,f,f31_1,g2,D,G]
       ·obtain wh|wh:=lt_or_ge x4 2
        ·linarith only[b,f10,f13,jW,f20_1,f31,f32_1,f4_1,f6,f8,f9,G,wh]
        ·obtain wi|wi:=lt_or_ge x6 2
         ·linarith only[f31,f32,g7_1,G,wh,wi]
         ·obtain wj|wj:=lt_or_ge x3 3
          ·linarith only[b,f10,jW,f19,f20,e,f31_1,f4_1,f6_1,f9,g7,wi,wj]
          ·obtain wk|wk:=lt_or_ge x1 5
           ·linarith only[b,f10,f13,jW,f20_1,f3,f31,f4_1,f8,f9,wj,wk]
           ·obtain wl|wl:=lt_or_ge x4 3
            ·linarith only[f13,f19,f32_1,f6,g2,wk,wl]
            ·obtain wm|wm:=lt_or_ge x5 7
             ·linarith only[b,f10,jW,f19,f20,e,f32,f33_1,f4_1,f6_1,f9,wl,wm]
             ·obtain I|I:=lt_or_ge ρ (-5)
              ·obtain wW|wW:=lt_or_ge x6 4
               ·linarith only[f13,f19,f20,n,f6,g7_1,I,wW]
               ·obtain wn|wn:=lt_or_ge a 16
                ·linarith only[n,f8,I,wn]
                ·linarith only[b,f10,f13,jW,f20,f20_1,n,f4_1,f9,wn]
              ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f4_1,f6_1,f9,wm,I]
   ·obtain d|d|d|d|d|d|d|d:=d
    ·linarith only[f20,d]
    ·linarith only[f13,f20_1,d,f6,f7]
    ·linarith only[f13,f20,e,d,f7]
    ·linarith only[f13,f20,f20_1,e,d,f7]
    ·linarith only[f13,f19_1,f20,d,f6,f7]
    ·linarith only[f13,f20,f20_1,e,d,f6,f7]
    ·obtain wo|wo:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,wo]
     ·linarith only[b,f10,f11,f13,kI,f19_1,e,f33,d,f4_1,f6_1,f9,wo]
    ·obtain wp|wp:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,wp]
     ·linarith only[b,f10,f11,f13,kI,f19_1,e,f4_1,f5,f9,wp]
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain wq|wq:=lt_or_ge x5 1
    ·obtain wr|wr:=lt_or_ge x6 0
     ·linarith only[f13,f19,f20,f,f6,f7,g7_1,wr]
     ·obtain ws|ws:=lt_or_ge x1 1
      ·obtain wt|wt:=lt_or_ge ρ 0
       ·linarith only[f,f8,g2_1,ws,wt]
       ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f35,f5,f6_1,f9,wr,wt]
      ·linarith only[f13,f19,f20,f,f33_1,f6,g2,wq,ws]
    ·obtain wu|wu:=lt_or_ge x4 1
     ·linarith only[b,f10,f13,jW,f20_1,f32_1,f33,f5,f6,f8,f9,wq,wu]
     ·obtain wv|wv:=lt_or_ge x3 2
      ·linarith only[b,f10,jW,f20_1,e,f31_1,f32,f4_1,f6_1,f8,f9,wu,wv]
      ·linarith only[b,f10,f13,jW,f20_1,e,f31,f4_1,f8,f9,wv]
   ·linarith only[b,f10,f13,jW,f19_1,f20,e,f4_1,f5,f9]
 ·obtain d|d|d|d|d|d|d|d:=d
  ·linarith only[k,d]
  ·linarith only[f19,f,d,f6,f7]
  ·linarith only[oK,k,d,f7]
  ·linarith only[oK,f19,k,d,f7]
  ·linarith only[f19_1,f,k,d,f6,f7]
  ·linarith only[oK,f19,f,k,d,f6,f7]
  ·linarith only[b,f10,oK,jW,f19_1,f,f33,d,f4_1,f5,f6_1,f9]
  ·obtain g|g|g|g|g|g|g|g:=g
   ·linarith only[k,g]
   ·linarith only[f19,f,g,f6,f7]
   ·linarith only[oK,k,g,f7]
   ·linarith only[oK,f19,k,g,f7]
   ·linarith only[f19_1,f,k,g,f6,f7]
   ·linarith only[oK,f19,f,k,g,f6,f7]
   ·linarith only[b,f10,oK,jW,f19_1,f,g,f4_1,f5,f6_1,f9]
   ·obtain ww|ww:=lt_or_ge x4 1
    ·linarith only[f19,f,f32_1,f6,f7,ww]
    ·linarith only[b,f10,oK,jW,kI,f19_1,f,f32,f5,f6_1,f9,ww]
lemma iv1{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=255069*((8*a+20*ρ-8*τ))+2040362*(H)-80914*(a)-112325*(y)-1959429*(τ)+2449287*(Ce 2 τ)+107903*(i)+426875*(m)-1038170*((a%2))+3110141:=by
 have e:=ivd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzn s d b c)
 linarith only[e]
lemma ive(H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ)(hh:cuF H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ):
 0<=2040362*H+1959638*a+107903*i+426875*m-1038170*x0-728414*xA+2449287*xC-112325*y+5101380*ρ-3999981*τ:=by
 obtain⟨_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,_,jW,kI,e,⟨f19,f19_1⟩,f20,c,d,f26,f27,⟨f36,f36_1⟩,f,_,⟨f110,f110_1⟩,⟨f111,_⟩,f112,_,⟨_,f114_1⟩,_,_,_,_,_,_,_,⟨_,g2_1⟩,_,_,_,_⟩:=hh
 by_contra! R
 have b:0 <=-2040362*H-1959638*a-107903*i-426875*m+1038170*x0+728414*xA-2449287*xC+112325*y-5101380*ρ+3999981*τ-1:=by clear*-R;omega
 obtain c|c|c|c:=c
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain d|d:=d
   ·linarith only[c,d]
   ·obtain V|V:=lt_or_ge t 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[b,f10,f13,jW,f20_1,c,d,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,V]
    ·obtain h2|h2:=lt_or_ge x1 1
     ·linarith only[b,f10,jW,f20_1,c,d,f27,f4_1,f6_1,f9,g2_1,V,h2]
     ·obtain W|W:=lt_or_ge t 2
      ·obtain F|F:=lt_or_ge x2 1
       ·linarith only[f36_1,V,F]
       ·linarith only[f36,W,F]
      ·obtain h5|h5:=lt_or_ge x1 2
       ·linarith only[b,f10,jW,f20_1,c,d,f27,f3_1,f6_1,f9,g2_1,W,h5]
       ·obtain h6|h6:=lt_or_ge t 3
        ·obtain h7|h7:=lt_or_ge ρ (-1)
         ·linarith only[f112,f13,f19,d,f6,h6,h7]
         ·linarith only[b,f10,f13,jW,f20_1,c,f27,f3_1,f4,f9,h5,h7]
        ·obtain h8|h8:=lt_or_ge x1 3
         ·linarith only[b,f10,jW,f20_1,c,d,f27,f3_1,f6_1,f9,g2_1,h6,h8]
         ·obtain h9|h9:=lt_or_ge t 4
          ·linarith only[b,f10,f111,f13,jW,f19,c,d,f27,f3_1,f9,h8,h9]
          ·obtain p|p:=lt_or_ge x1 4
           ·linarith only[b,f10,jW,f20_1,c,d,f27,f3_1,f6_1,f9,g2_1,p,h9]
           ·obtain q|q:=lt_or_ge t 5
            ·linarith only[b,f10,f111,f13,jW,f19,c,d,f27,f3_1,f9,p,q]
            ·obtain r|r:=lt_or_ge x1 5
             ·linarith only[b,f10,jW,f20_1,c,d,f27,f3_1,f6_1,f9,g2_1,q,r]
             ·linarith only[b,f10,f13,jW,f20_1,c,d,f27,f3_1,f4_1,f9,r]
  ·linarith only[f20,c]
 ·obtain g|g:=lt_or_ge x2 1
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·linarith only[b,f10,f114_1,f13,jW,f20,f20_1,c,f27,f5,f6,f9,g]
   ·linarith only[f13,f20_1,f36_1,f6,f7,g]
  ·obtain f|f|f|f|f|f|f|f|f|f:=f
   ·linarith only[b,f10,f13,jW,f19_1,c,f27,f36,f4_1,f6_1,f9,f,g]
   ·obtain j|j:=lt_or_ge x3 2
    ·linarith only[f110_1,f,j]
    ·obtain e|e|e:=e
     ·linarith only[f110,e,j]
     ·obtain s|s:=lt_or_ge x3 3
      ·linarith only[f110_1,e,s]
      ·linarith only[b,f10,f110,f13,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,g,s]
     ·linarith only[b,f10,f110,f13,e,f19_1,c,f27,f36,f4_1,f6_1,f9,g,j]
   ·linarith only[f36,f,g]
   ·obtain u|u:=lt_or_ge x2 2
    ·linarith only[f36_1,f,u]
    ·linarith only[b,f10,f13,jW,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,u]
   ·obtain h|h:=lt_or_ge x1 1
    ·obtain k|k:=lt_or_ge ρ 1
     ·linarith only[b,f10,jW,f19_1,c,f27,f3,f36,f4_1,f6_1,f9,g,h,k]
     ·obtain e|e|e:=e
      ·obtain v|v:=lt_or_ge x3 2
       ·linarith only[b,f10,f110_1,jW,f19_1,f27,f36,f4_1,f6_1,f9,g2_1,g,h,k,v]
       ·linarith only[f110,e,v]
      ·obtain w|w:=lt_or_ge x3 3
       ·linarith only[f110_1,e,w]
       ·linarith only[b,f10,f110,kI,f19_1,c,f27,f3,f36,f4_1,f6_1,f9,g,h,w]
      ·linarith only[b,f10,e,f19_1,c,f27,f3,f36,f4_1,f6_1,f9,g,h,k]
    ·obtain l|l:=lt_or_ge ρ 1
     ·linarith only[b,f10,jW,c,f27,f36,f3_1,f4_1,f6_1,f9,f,g,h,l]
     ·obtain e|e|e:=e
      ·linarith only[b,f10,kI,e,f19_1,f27,f36,f3_1,f6_1,f9,f,g,h,l]
      ·linarith only[b,f10,kI,e,f19_1,c,f27,f36,f3_1,f6_1,f9,f,g,h]
      ·linarith only[b,f10,e,f19_1,c,f27,f36,f3_1,f6_1,f9,f,g,h,l]
   ·obtain S|S:=lt_or_ge x1 2
    ·linarith only[f19_1,f,g2_1,S]
    ·obtain x|x:=lt_or_ge x2 2
     ·linarith only[f13,f36_1,f6,f,x]
     ·linarith only[b,f10,f13,jW,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,x]
   ·obtain e|e|e:=e
    ·obtain z|z:=lt_or_ge x3 2
     ·linarith only[b,f10,f110_1,f13,jW,f19_1,f27,f36,f4_1,f6_1,f9,f,g,z]
     ·linarith only[f110,e,z]
    ·obtain A|A:=lt_or_ge x3 3
     ·linarith only[f110_1,e,A]
     ·linarith only[b,f10,f110,f13,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,g,A]
    ·linarith only[b,f10,f13,e,f19_1,c,f27,f36,f4_1,f6_1,f9,f,g]
   ·linarith only[b,f10,f13,jW,kI,f19_1,c,f27,f4_1,f9,f]
   ·linarith only[f19,f]
   ·linarith only[f19_1,f]
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain d|d:=d
   ·linarith only[f20,d]
   ·obtain n|n:=lt_or_ge t 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[b,f10,f13,jW,f20,f20_1,d,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,n]
    ·obtain T|T:=lt_or_ge x1 1
     ·linarith only[b,f10,f112,jW,f20_1,c,f27,f3,f4_1,f6_1,f9,n,T]
     ·obtain B|B:=lt_or_ge t 2
      ·obtain C|C:=lt_or_ge x2 1
       ·linarith only[f36_1,n,C]
       ·linarith only[f36,B,C]
      ·obtain D|D:=lt_or_ge x1 2
       ·linarith only[b,f10,jW,f20,f20_1,d,f27,f3_1,f6_1,f9,g2_1,B,D]
       ·obtain E|E:=lt_or_ge t 3
        ·obtain G|G:=lt_or_ge ρ (-1)
         ·linarith only[f112,f13,f19,d,f6,E,G]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f27,f3_1,f4,f9,D,G]
        ·obtain I|I:=lt_or_ge x1 3
         ·linarith only[b,f10,jW,f20,f20_1,d,f27,f3_1,f6_1,f9,g2_1,E,I]
         ·obtain J|J:=lt_or_ge t 4
          ·linarith only[b,f10,f111,f13,jW,f19,f20,d,f27,f3_1,f9,I,J]
          ·obtain K|K:=lt_or_ge x1 4
           ·linarith only[b,f10,jW,f20,f20_1,d,f27,f3_1,f6_1,f9,g2_1,J,K]
           ·obtain L|L:=lt_or_ge t 5
            ·linarith only[b,f10,f111,f13,jW,f19,f20,d,f27,f3_1,f9,K,L]
            ·obtain M|M:=lt_or_ge x1 5
             ·linarith only[b,f10,jW,f20,f20_1,d,f27,f3_1,f6_1,f9,g2_1,L,M]
             ·linarith only[b,f10,f13,jW,f20,f20_1,d,f27,f3_1,f4_1,f9,M]
  ·obtain N|N:=lt_or_ge x2 1
   ·linarith only[f13,f20_1,f36_1,f6,f7,N]
   ·linarith only[b,f10,f13,jW,f19_1,f20,c,f27,f36,f4_1,f6_1,f9,N]
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain d|d:=d
   ·linarith only[f20,d]
   ·obtain o|o:=lt_or_ge t 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[b,f10,f13,jW,f20,f20_1,d,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,o]
    ·obtain U|U:=lt_or_ge x1 1
     ·linarith only[b,f10,jW,f20,f20_1,d,f27,f3,f4_1,f6_1,f9,o,U]
     ·obtain O|O:=lt_or_ge t 2
      ·obtain P|P:=lt_or_ge x2 1
       ·linarith only[f36_1,o,P]
       ·linarith only[f36,O,P]
      ·obtain Q|Q:=lt_or_ge x1 2
       ·linarith only[b,f10,f112,jW,f20_1,c,f27,f3_1,f6_1,f9,g2_1,O,Q]
       ·linarith only[b,f10,f112,f13,jW,f20_1,c,f27,f3_1,f4_1,f9,Q]
  ·linarith only[b,f10,f13,jW,f19_1,f20,c,f27,f4_1,f5,f9]
lemma iv2{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=255069*((8*a+20*ρ-8*τ))+2040362*(H)-80914*(a)-112325*(y)-1959429*(τ)+2449287*(Ce 2 τ)+107903*(i)+426875*(m)-1038170*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have e:=ive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzo s d b c)
 linarith only[e]
lemma ivf(H a i m t x0 x1 x2 x3 x4 x5 n y ρ τ φ:ℤ)(s:cuG H a i m t x0 x1 x2 x3 x4 x5 n y ρ τ φ):
 0<=2040362*H+1959638*a+107903*i+426875*m-1038170*x0+2449287*n-112325*y+5101380*ρ-3999981*τ-7092643:=by
 obtain⟨_,_,_,⟨f6,f6_1⟩,_,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,f20,⟨f22,f22_1⟩,⟨f25,f25_1⟩,_,_,_,_,_,⟨f113,f113_1⟩,_,_,_,_,_,⟨gC,gC_1⟩,⟨g1,_⟩,_,_,_,_,⟨_,g6_1⟩⟩:=s
 by_contra! g
 have b:0 <=-2040362*H-1959638*a-107903*i-426875*m+1038170*x0-2449287*n+112325*y-5101380*ρ+3999981*τ+7092642:=by clear*-g;omega
 obtain c|c:=lt_or_ge x2 1
 ·linarith only[f13,f19,f22,f25_1,f6,c]
 ·obtain j|j:=lt_or_ge x3 0
  ·obtain k|k:=lt_or_ge ρ 2
   ·linarith only[f113_1,oK,f19,f22_1,j,k]
   ·obtain l|l:=lt_or_ge x4 1
    ·linarith only[f113_1,kI,f19,f22,gC,j,k,l]
    ·obtain h|h:=lt_or_ge x3 (-3)
     ·obtain o|o:=lt_or_ge n 5
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[f113_1,f19,f20,f22,k,h]
       ·linarith only[f113_1,oK,kI,f20_1,f22,h,o]
      ·obtain p|p:=lt_or_ge x1 4
       ·linarith only[b,f10,f113_1,f11_1,oK,f22_1,f25,f6_1,f9,g1,g6_1,c,h,o,p]
       ·obtain q|q:=lt_or_ge x4 2
        ·linarith only[f11,kI,gC,p,q]
        ·obtain r|r:=lt_or_ge ρ 5
         ·linarith only[b,f10,oK,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,gC_1,c,q,r]
         ·linarith only[b,f10,oK,kI,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,c,r]
     ·obtain d|d:=lt_or_ge ρ 3
      ·linarith only[b,f10,oK,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,gC_1,c,d,l]
      ·linarith only[b,f10,f113,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,gC_1,c,d,l,h]
  ·obtain e|e:=lt_or_ge τ 2
   ·obtain f|f:=lt_or_ge x1 1
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[b,f10,oK,jW,f20,f20_1,f22_1,f25,f6_1,f9,g1,g6_1,c]
     ·linarith only[f11_1,f20,f]
    ·linarith only[f11,e,f]
   ·linarith only[b,f10,f113,kI,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,c,e,j]
lemma iv3{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=255069*((8*a+20*ρ-8*τ))+2040362*(H)-80914*(a)-112325*(y)-1959429*(τ)+2449287*(Ce 2 τ)+107903*(i)+426875*(m)-1038170*((a%2))-7092643:=by
 have e:=ivf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzp s d b c)
 linarith only[e]
lemma ivg(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ)(hh:cuH H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=2040362*H+1959638*a+107903*i+426875*m-1038170*x0+2449287*xC-112325*y+5101380*ρ-3999981*τ:=by
 obtain⟨_,_,_,⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,j,s,⟨f19,f19_1⟩,c,_,f,e,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f37,f37_1⟩,_,_,_,h,g,d,_,_,⟨f111,_⟩,_,⟨_,f113_1⟩,⟨_,f114_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,_⟩,_,⟨g2,g2_1⟩,_,_,_,_,_,⟨g8,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! w2
 have b:0 <=-2040362*H-1959638*a-107903*i-426875*m+1038170*x0-2449287*xC+112325*y-5101380*ρ+3999981*τ-1:=by clear*-w2;omega
 obtain e|e|e:=e
 ·obtain h|h|h|h|h|h|h|h:=h
  ·obtain h1|h1:=lt_or_ge t 1
   ·linarith only[b,f10,f13,oK,jW,f19,h,f5,f6,f9,h1]
   ·linarith only[b,f10,f13,jW,e,h,f4_1,f5,f6_1,f9,h1]
  ·linarith only[f13,f19,h,f6,f7]
  ·obtain h2|h2:=lt_or_ge x6 0
   ·linarith only[f13,oK,f19,f35_1,h,f6,f7,h2]
   ·obtain f|f|f|⟨f,k⟩:=f
    ·obtain h3|h3:=lt_or_ge t 1
     ·linarith only[b,f10,f13,oK,jW,f19,f,f5,f6,f9,h3]
     ·linarith only[b,f10,f13,jW,f19_1,f,e,f4_1,f6_1,f9,h3]
    ·obtain h4|h4:=lt_or_ge x7 0
     ·linarith only[f37_1,h2,h4]
     ·obtain h5|h5:=lt_or_ge x0 1
      ·obtain c|c:=c
       ·linarith only[b,f10,f13,jW,c,f,e,f7,f9,h5]
       ·obtain h6|h6:=lt_or_ge a 1
        ·linarith only[b,f10,f13,jW,c,f,f35,f6_1,f9,h2,h5,h6]
        ·linarith only[b,f10,f13,jW,f19,e,h,f9,h5,h6]
      ·obtain h7|h7:=lt_or_ge t 1
       ·linarith only[f13,f19,f5,f6,h5,h7]
       ·linarith only[b,f10,jW,f,e,h,f4_1,f5,f6_1,f9,h7]
    ·obtain c|c:=c
     ·linarith only[b,f10,f13,jW,f19,c,f,e,f7,f9]
     ·obtain h8|h8:=lt_or_ge x7 0
      ·linarith only[f37_1,h2,h8]
      ·obtain h9|h9:=lt_or_ge a 1
       ·linarith only[b,f10,f13,jW,c,f,e,f35,f6_1,f9,h2,h9]
       ·linarith only[b,f10,f13,jW,f19,f,e,h,f9,h9]
    ·linarith only[oK,f,h,f8]
  ·linarith only[oK,f19,h,f7,f8]
  ·linarith only[f13,f19_1,h,f6,f7,f8]
  ·linarith only[f13,oK,f19,h,f6,f7,f8]
  ·obtain c|c:=c
   ·obtain wf|wf:=lt_or_ge t 1
    ·linarith only[b,f10,f13,oK,jW,f19,c,f5,f6,f9,wf]
    ·linarith only[b,f10,f13,jW,c,e,f4_1,f5,f6_1,f9,wf]
   ·obtain g|g|g|g|g|g|g|g:=g
    ·obtain wg|wg:=lt_or_ge t 1
     ·linarith only[b,f10,f13,jW,f19,e,g,f5,f6,f9,wg]
     ·linarith only[b,f10,f13,jW,c,e,g,f4_1,f6_1,f9,wg]
    ·linarith only[f13,f19,g,f6,f7]
    ·obtain f|f|f|⟨f,k⟩:=f
     ·obtain wh|wh:=lt_or_ge t 1
      ·linarith only[b,f10,f13,jW,f19,f,e,f5,f6,f9,wh]
      ·linarith only[b,f10,jW,c,f,e,g,f4_1,f6_1,f9,wh]
     ·obtain wi|wi:=lt_or_ge x6 0
      ·linarith only[f35_1,h,wi]
      ·obtain w3|w3:=lt_or_ge x7 0
       ·linarith only[f37_1,wi,w3]
       ·obtain N|N:=lt_or_ge x0 1
        ·obtain wj|wj:=lt_or_ge a 1
         ·linarith only[b,f10,f13,jW,c,f,h,f6_1,f9,N,wj]
         ·linarith only[b,f10,f13,jW,f19,e,g,f9,N,wj]
        ·obtain wk|wk:=lt_or_ge t 1
         ·linarith only[f13,f19,f5,f6,N,wk]
         ·linarith only[b,f10,jW,c,f,e,g,f4_1,f6_1,f9,wk]
     ·obtain wl|wl:=lt_or_ge x6 0
      ·linarith only[f35_1,h,wl]
      ·obtain w4|w4:=lt_or_ge x7 0
       ·linarith only[f37_1,wl,w4]
       ·obtain wm|wm:=lt_or_ge a 1
        ·linarith only[b,f10,f13,oK,jW,c,f,h,f6_1,f9,wm]
        ·linarith only[b,f10,f13,jW,f19,f,e,g,f9,wm]
     ·linarith only[oK,f,g,f8]
    ·linarith only[oK,f19,g,f7,f8]
    ·linarith only[f13,c,g,f6,f7,f8]
    ·linarith only[f13,oK,h,g,f6,f7,f8]
    ·obtain w5|w5:=lt_or_ge x7 0
     ·linarith only[f37_1,g,w5]
     ·obtain u|u:=lt_or_ge a 3
      ·obtain p|p:=lt_or_ge x1 1
       ·obtain G|G:=lt_or_ge t 1
        ·linarith only[b,f10,f13,jW,c,h,f5,f6,f9,g9,gC,G]
        ·obtain f|f|f|⟨f,k⟩:=f
         ·linarith only[b,f10,oK,jW,c,f,f4_1,f6_1,f9,g2_1,p,G]
         ·obtain wn|wn:=lt_or_ge x4 0
          ·linarith only[b,f10,jW,c,f,f3,f33_1,h,f4_1,f6_1,f9,p,wn]
          ·linarith only[b,f10,jW,c,f,f33,f4_1,f6_1,f9,g2_1,p,G,wn]
         ·linarith only[b,f10,oK,jW,c,f,f3,f35,g,f6_1,f9,p,G]
         ·linarith only[oK,f,f8,u]
       ·obtain wo|wo:=lt_or_ge x4 0
        ·linarith only[b,f10,kI,f19,e,f33_1,f35,f3_1,g,f6_1,f9,u,p,wo]
        ·obtain wp|wp:=lt_or_ge x2 1
         ·linarith only[b,f10,f13,jW,f19,e,f3_1,f9,gdv,u,p,wp]
         ·linarith only[b,f10,f11,f13,kI,c,f33,f3_1,f9,u,p,wo,wp]
      ·obtain v|v:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,u,v]
       ·obtain d|d|d|d|d|d|d|d|d|d:=d
        ·linarith only[b,f10,f13,jW,c,e,f4_1,f6_1,f9,d,v]
        ·obtain wq|wq:=lt_or_ge x1 2
         ·linarith only[b,f10,oK,kI,c,f3,h,f4_1,f6_1,f9,d,wq]
         ·linarith only[b,f10,f13,kI,f19,e,f3_1,f4_1,f9,d,wq]
        ·linarith only[d,v]
        ·linarith only[b,f10,f13,jW,kI,c,e,f4_1,f6_1,f9,d]
        ·obtain wr|wr:=lt_or_ge x4 0
         ·obtain ws|ws:=lt_or_ge xC 1
          ·linarith only[oK,kI,f19,f33_1,u,wr,ws]
          ·linarith only[b,f10,c,e,f35,f3_1,g,f6_1,f9,d,g2_1,v,ws]
         ·linarith only[b,f10,jW,c,e,f33,f3_1,f6_1,f9,d,g2_1,v,wr]
        ·obtain wt|wt:=lt_or_ge t 3
         ·linarith only[f13,f6,d,wt]
         ·linarith only[b,f10,f13,jW,kI,c,e,f4_1,f6_1,f9,wt]
        ·linarith only[b,f10,f13,kI,c,f35,g,f4_1,f6_1,f9,d,v]
        ·linarith only[b,f10,f13,jW,kI,f19,e,f4_1,f9,d]
        ·linarith only[f19,d]
        ·linarith only[c,d]
    ·obtain O|O:=lt_or_ge x6 0
     ·linarith only[f35_1,h,O]
     ·obtain w|w:=lt_or_ge a 3
      ·obtain q|q:=lt_or_ge x1 1
       ·obtain I|I:=lt_or_ge t 1
        ·linarith only[b,f10,f13,jW,c,h,f5,f6,f9,g9,gC,I]
        ·obtain f|f|f|⟨f,k⟩:=f
         ·linarith only[b,f10,jW,c,f,f3,e,f4_1,f6_1,f9,q,I]
         ·obtain wu|wu:=lt_or_ge x4 0
          ·linarith only[b,f10,jW,c,f,f33_1,f35,f4_1,f6_1,f9,g2_1,O,q,wu]
          ·linarith only[b,f10,jW,c,f,f33,f4_1,f6_1,f9,g2_1,q,I,wu]
         ·linarith only[b,f10,oK,jW,c,f,f3,h,f6_1,f9,q,I]
         ·linarith only[oK,f,f8,w]
       ·obtain wv|wv:=lt_or_ge x4 0
        ·linarith only[b,f10,kI,f19,e,f33_1,f3_1,h,f6_1,f9,w,q,wv]
        ·obtain ww|ww:=lt_or_ge x2 1
         ·linarith only[b,f10,f13,jW,f19,e,f3_1,f9,gdv,w,q,ww]
         ·linarith only[b,f10,f11,f13,kI,c,f33,f3_1,f9,w,q,wv,ww]
      ·obtain x|x:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,w,x]
       ·obtain d|d|d|d|d|d|d|d|d|d:=d
        ·linarith only[b,f10,f13,jW,c,e,f4_1,f6_1,f9,d,x]
        ·obtain wx|wx:=lt_or_ge x1 2
         ·linarith only[b,f10,oK,kI,c,f3,f35,f4_1,f6_1,f9,d,O,wx]
         ·linarith only[b,f10,f13,kI,f19,e,f3_1,f4_1,f9,d,wx]
        ·linarith only[d,x]
        ·linarith only[b,f10,f13,jW,kI,c,e,f4_1,f6_1,f9,d]
        ·obtain wy|wy:=lt_or_ge x4 0
         ·obtain wz|wz:=lt_or_ge xC 1
          ·linarith only[oK,kI,f19,f33_1,w,wy,wz]
          ·linarith only[b,f10,c,e,f3_1,h,f6_1,f9,d,g2_1,x,wz]
         ·linarith only[b,f10,jW,c,e,f33,f3_1,f6_1,f9,d,g2_1,x,wy]
        ·obtain wA|wA:=lt_or_ge t 3
         ·linarith only[f13,f6,d,wA]
         ·linarith only[b,f10,f13,jW,kI,c,e,f4_1,f6_1,f9,wA]
        ·linarith only[b,f10,f13,kI,c,h,f4_1,f6_1,f9,d,x]
        ·linarith only[b,f10,f13,jW,kI,f19,e,f4_1,f9,d]
        ·linarith only[f19,d]
        ·linarith only[c,d]
  ·obtain g|g|g|g|g|g|g|g:=g
   ·obtain wB|wB:=lt_or_ge t 1
    ·linarith only[b,f10,f13,oK,jW,f19,g,f5,f6,f9,wB]
    ·linarith only[b,f10,f13,jW,e,g,f4_1,f5,f6_1,f9,wB]
   ·linarith only[f13,f19,g,f6,f7]
   ·obtain P|P:=lt_or_ge x7 0
    ·linarith only[f13,oK,f19,f37_1,h,g,f6,f7,P]
    ·obtain f|f|f|⟨f,k⟩:=f
     ·obtain wC|wC:=lt_or_ge t 1
      ·linarith only[b,f10,f13,oK,jW,f19,f,f5,f6,f9,wC]
      ·linarith only[b,f10,f13,jW,f19_1,f,e,f4_1,f6_1,f9,wC]
     ·obtain J|J:=lt_or_ge x0 1
      ·obtain c|c:=c
       ·linarith only[b,f10,f13,jW,c,f,e,f7,f9,J]
       ·obtain wD|wD:=lt_or_ge a 1
        ·linarith only[b,f10,f13,jW,c,f,f35,f37,f6_1,f9,P,J,wD]
        ·linarith only[b,f10,f13,jW,f19,e,g,f9,J,wD]
      ·obtain wE|wE:=lt_or_ge t 1
       ·linarith only[f13,f19,f5,f6,J,wE]
       ·linarith only[b,f10,jW,f,e,g,f4_1,f5,f6_1,f9,wE]
     ·obtain c|c:=c
      ·linarith only[b,f10,f13,jW,f19,c,f,e,f7,f9]
      ·obtain wF|wF:=lt_or_ge a 1
       ·linarith only[b,f10,f13,jW,c,f,e,f35,f37,f6_1,f9,P,wF]
       ·linarith only[b,f10,f13,jW,f19,f,e,g,f9,wF]
     ·linarith only[oK,f,g,f8]
   ·linarith only[oK,f19,g,f7,f8]
   ·linarith only[f13,f19_1,g,f6,f7,f8]
   ·linarith only[f13,oK,f19,g,f6,f7,f8]
   ·obtain c|c:=c
    ·obtain wG|wG:=lt_or_ge t 1
     ·linarith only[b,f10,f13,oK,jW,f19,c,f5,f6,f9,wG]
     ·linarith only[b,f10,f13,jW,c,e,f4_1,f5,f6_1,f9,wG]
    ·obtain K|K:=lt_or_ge x7 0
     ·linarith only[f37_1,g,K]
     ·obtain z|z:=lt_or_ge a 3
      ·obtain r|r:=lt_or_ge x1 1
       ·obtain L|L:=lt_or_ge t 1
        ·linarith only[b,f10,f13,oK,jW,f19,f35,f37,f5,f6,f9,K,L]
        ·obtain f|f|f|⟨f,k⟩:=f
         ·linarith only[b,f10,oK,jW,c,f,f4_1,f6_1,f9,g2_1,r,L]
         ·obtain wH|wH:=lt_or_ge x4 0
          ·linarith only[b,f10,jW,c,f,f33_1,f35,g,f4_1,f6_1,f9,g2_1,r,wH]
          ·linarith only[b,f10,jW,c,f,f33,f4_1,f6_1,f9,g2_1,r,L,wH]
         ·linarith only[b,f10,oK,jW,c,f,f3,f35,g,f6_1,f9,r,L]
         ·linarith only[oK,f,f8,z]
       ·obtain wI|wI:=lt_or_ge x4 0
        ·linarith only[b,f10,kI,f19,e,f33_1,f35,f37,f3_1,f6_1,f9,K,z,r,wI]
        ·obtain wJ|wJ:=lt_or_ge x2 1
         ·linarith only[b,f10,f13,jW,f19,e,f3_1,f9,gdv,z,r,wJ]
         ·linarith only[b,f10,f11,f13,kI,c,f33,f3_1,f9,z,r,wI,wJ]
      ·obtain A|A:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,z,A]
       ·obtain d|d|d|d|d|d|d|d|d|d:=d
        ·linarith only[b,f10,f13,jW,c,e,f4_1,f6_1,f9,d,A]
        ·obtain wK|wK:=lt_or_ge x1 2
         ·linarith only[b,f10,oK,kI,c,f3,f35,g,f4_1,f6_1,f9,d,wK]
         ·linarith only[b,f10,f13,kI,f19,e,f3_1,f4_1,f9,d,wK]
        ·linarith only[d,A]
        ·linarith only[b,f10,f13,jW,kI,c,e,f4_1,f6_1,f9,d]
        ·obtain wL|wL:=lt_or_ge x4 0
         ·obtain wM|wM:=lt_or_ge xC 1
          ·linarith only[oK,kI,f19,f33_1,z,wL,wM]
          ·linarith only[b,f10,c,e,f35,f37,f3_1,f6_1,f9,d,g2_1,K,A,wM]
         ·linarith only[b,f10,jW,c,e,f33,f3_1,f6_1,f9,d,g2_1,A,wL]
        ·obtain wN|wN:=lt_or_ge t 3
         ·linarith only[f13,f6,d,wN]
         ·linarith only[b,f10,f13,jW,kI,c,e,f4_1,f6_1,f9,wN]
        ·linarith only[b,f10,f13,kI,c,f35,g,f4_1,f6_1,f9,d,A]
        ·linarith only[b,f10,f13,jW,kI,f19,e,f4_1,f9,d]
        ·linarith only[f19,d]
        ·linarith only[c,d]
   ·obtain l|l:=lt_or_ge t 1
    ·obtain Q|Q:=lt_or_ge x3 1
     ·obtain R|R:=lt_or_ge x4 (-1)
      ·obtain w6|w6:=lt_or_ge xC 1
       ·linarith only[oK,kI,f19,f33_1,f7,R,w6]
       ·obtain wO|wO:=lt_or_ge τ 3
        ·linarith only[oK,f19,f33_1,f7,R,wO]
        ·linarith only[f12_1,f19,e,f6,l,Q,wO]
      ·obtain wP|wP:=lt_or_ge x7 0
       ·linarith only[f13,f19,f33,h,g,f6,f7,R,wP]
       ·linarith only[b,f10,f13,jW,f35,f37,f5,f6,f7,f9,g9,gC,l,wP]
     ·obtain S|S:=lt_or_ge x2 3
      ·obtain j|j|j:=j
       ·linarith only[b,f10,f12,f13,kI,j,f5,f6,f7,f9,l,Q]
       ·linarith only[f11_1,j,S]
       ·linarith only[b,f10,f11_1,f12,f13,j,f5,f6,f7,f9,l,Q,S]
      ·obtain T|T:=lt_or_ge x7 (-2)
       ·obtain s|s|s:=s
        ·linarith only[f13,oK,s,f19,h,g,f6,f7,T]
        ·obtain wQ|wQ:=lt_or_ge x2 5
         ·linarith only[f11_1,s,wQ]
         ·linarith only[b,f10,f11,f13,oK,kI,f19,f5,f6,f9,l,wQ]
        ·linarith only[b,f10,f13,oK,s,f19,h,g,f5,f6,f9,l,T]
       ·linarith only[b,f10,f11,f13,kI,f35,f37,f5,f6,f7,f9,l,S,T]
    ·obtain c|c:=c
     ·linarith only[b,f10,f13,jW,f19_1,c,e,f4_1,f6_1,f9,l]
     ·obtain n|n:=lt_or_ge x1 1
      ·obtain f|f|f|⟨f,k⟩:=f
       ·linarith only[b,f10,jW,c,f,f3,e,f4_1,f6_1,f9,l,n]
       ·obtain wR|wR:=lt_or_ge x5 1
        ·linarith only[f34_1,l,wR]
        ·linarith only[b,f10,jW,kI,c,f,f34,f4_1,f6_1,f9,g2_1,n,wR]
       ·linarith only[b,f10,oK,jW,kI,c,f,f3,f6_1,f9,l,n]
       ·linarith only[oK,f,f8,g2_1,n]
      ·obtain o|o:=lt_or_ge t 2
       ·obtain wS|wS:=lt_or_ge x5 1
        ·linarith only[f34_1,l,wS]
        ·linarith only[f34,o,wS]
       ·obtain d|d|d|d|d|d|d|d|d|d:=d
        ·linarith only[b,f10,f13,jW,c,e,f4_1,f6_1,f9,d,o]
        ·obtain U|U:=lt_or_ge x1 2
         ·obtain V|V:=lt_or_ge x2 2
          ·linarith only[f11_1,d,V]
          ·obtain j|j|j:=j
           ·linarith only[f11,j,V]
           ·linarith only[b,f10,kI,j,c,e,f3_1,f6_1,f9,g2_1,o,U]
           ·linarith only[b,f10,f11,j,c,e,f3_1,f6_1,f9,g2_1,o,U,V]
         ·linarith only[b,f10,f13,kI,f19,e,f3_1,f4_1,f9,d,U]
        ·linarith only[d,o]
        ·linarith only[b,f10,f13,jW,kI,c,e,f4_1,f6_1,f9,d]
        ·obtain W|W:=lt_or_ge x4 0
         ·obtain wT|wT:=lt_or_ge xC 1
          ·linarith only[b,f10,kI,f19,e,f33_1,f3_1,f9,g2,n,W,wT]
          ·obtain F|F:=lt_or_ge x2 2
           ·linarith only[b,f10,f11_1,f19,e,f33_1,f3_1,f9,g2,n,W,wT,F]
           ·obtain j|j|j:=j
            ·linarith only[f11,j,F]
            ·linarith only[b,f10,kI,j,f19,e,f3_1,f6_1,f9,d,n,o]
            ·linarith only[b,f10,f11,j,f19,e,f3_1,f6_1,f9,d,n,o,F]
         ·linarith only[b,f10,jW,f19,e,f33,f3_1,f6_1,f9,d,n,o,W]
        ·obtain wU|wU:=lt_or_ge t 3
         ·linarith only[f13,f6,d,wU]
         ·linarith only[b,f10,f13,jW,kI,c,e,f4_1,f6_1,f9,wU]
        ·linarith only[b,f10,f13,kI,c,e,f4_1,f6_1,f9,d,o]
        ·linarith only[b,f10,f13,jW,kI,f19,e,f4_1,f9,d]
        ·linarith only[f19,d]
        ·linarith only[c,d]
 ·obtain c|c:=c
  ·obtain wa|wa:=lt_or_ge x7 1
   ·obtain wb|wb:=lt_or_ge ρ 0
    ·linarith only[f13,f19,e,f6,f8,g8_1,wa,wb]
    ·obtain wV|wV:=lt_or_ge x4 1
     ·linarith only[b,f10,f113_1,f13,jW,c,f5,f7,f9,wb,wV]
     ·linarith only[b,f10,f13,jW,f19_1,c,f33,f4_1,f9,wb,wV]
   ·obtain wc|wc:=lt_or_ge x3 0
    ·obtain wd|wd:=lt_or_ge x4 2
     ·linarith only[f12_1,f19,e,f33_1,f6_1,f8,g8,wa,wc,wd]
     ·obtain we|we:=lt_or_ge x5 2
      ·linarith only[f12_1,f13,f33,f34_1,f6,f8,wc,wd,we]
      ·obtain w7|w7:=lt_or_ge x7 2
       ·linarith only[f33,f34,g8_1,wd,we,w7]
       ·obtain M|M:=lt_or_ge ρ (-2)
        ·obtain w8|w8:=lt_or_ge x3 (-1)
         ·obtain w9|w9:=lt_or_ge x1 4
          ·linarith only[f13,f19_1,e,f8,g2_1,M,w9]
          ·obtain wW|wW:=lt_or_ge x5 3
           ·linarith only[f13,f19,e,f34_1,f6,f8,M,wW]
           ·linarith only[b,f10,f13,jW,f19_1,e,f34,f4_1,f6_1,f8,f9,wW]
         ·linarith only[f12,M,w8]
        ·linarith only[b,f10,f13,jW,f19_1,c,f34,f4_1,f6_1,f9,we,M]
    ·linarith only[b,f10,f12,f13,jW,f19_1,c,f4_1,f6_1,f9,g8,wa,wc]
  ·obtain wX|wX:=lt_or_ge t 1
   ·linarith only[b,f10,f13,oK,jW,f19,e,f5,f6,f9,wX]
   ·obtain wY|wY:=lt_or_ge x1 1
    ·linarith only[b,f10,jW,c,f3,e,f4_1,f6_1,f8,f9,wX,wY]
    ·obtain wZ|wZ:=lt_or_ge t 2
     ·linarith only[b,f10,f13,jW,c,e,f3_1,f6,f9,g9,gC,wY,wZ]
     ·obtain w0|w0:=lt_or_ge x1 2
      ·linarith only[b,f10,jW,c,e,f3_1,f6_1,f9,g2_1,g9,gC,wZ,w0]
      ·obtain w1|w1:=lt_or_ge t 3
       ·linarith only[b,f10,f111,f13,jW,c,e,f3_1,f9,g9,gC,w0,w1]
       ·linarith only[b,f10,f13,jW,c,e,f4_1,f6_1,f8,f9,w1]
 ·obtain c|c:=c
  ·obtain B|B:=lt_or_ge x5 1
   ·linarith only[b,f10,f111,f114_1,f13,oK,jW,f19,c,f5,f9,B]
   ·obtain C|C:=lt_or_ge x3 0
    ·obtain D|D:=lt_or_ge x4 2
     ·linarith only[f12_1,e,f33_1,f8,C,D]
     ·linarith only[b,f10,f13,jW,f19_1,e,f33,f4_1,f8,f9,D]
    ·linarith only[b,f10,f12,f13,jW,f19_1,c,f34,f4_1,f6_1,f9,B,C]
  ·obtain E|E:=lt_or_ge t 1
   ·linarith only[b,f10,f13,oK,jW,e,f5,f6,f9,g9,gC,E]
   ·linarith only[b,f10,f13,jW,c,e,f4_1,f6_1,f9,g9,gC,E]
lemma iv4{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=255069*((8*a+20*ρ-8*τ))+2040362*(H)-80914*(a)-112325*(y)-1959429*(τ)+2449287*(Ce 2 τ)+107903*(i)+426875*(m)-1038170*((a%2))+0:=by
 have e:=ivg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzq s d b c)
 linarith only[e]
lemma iKQ{j:ℕ}(d:2<=j):
 a9E ⟨255069,2040362,-80914,-112325,-1959429,2449287,0⟩ bmw 2 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=iv0 s c b d
  norm_num[bmw,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iv1 s c b d
  norm_num[bmw,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iv2 s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[bmw,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iv3 s c b d
  norm_num[bmw,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iv4 s c b d
  norm_num[bmw,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma iK0{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(e:4*U<=W+n0+n1)
 (paid:bmw.total
  ((⟨255069,2040362,-80914,-112325,-1959429,2449287,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado bmw
   3999978 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[bmw,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,e]
def bmx:tK:=⟨5816317,2909609,4364467,1088896,107903,38338,426875⟩
lemma ivh(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ)(hh:cuD H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=2545184*H+1454816*a+107903*i+426875*m-1088896*x0+3463630*xC-365911*y+3637040*ρ-3999982*τ+5816317:=by
 obtain⟨_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,f,⟨f19,f19_1⟩,f20,h,_,d,⟨f27,f27_1⟩,_,⟨f29,f29_1⟩,_,_,_,g,e,c,_,⟨_,f110_1⟩,_,f112,⟨f113,f113_1⟩,⟨f114,f114_1⟩,_,_,_,_,⟨gC,_⟩,⟨g1,g1_1⟩,_,_,_,_,_,_,⟨g8,_⟩,⟨g9,g9_1⟩⟩:=hh
 by_contra! xc
 have b:0 <=-2545184*H-1454816*a-107903*i-426875*m+1088896*x0-3463630*xC+365911*y-3637040*ρ+3999982*τ-5816318:=by clear*-xc;omega
 obtain d|d|d:=d
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·linarith only[b,f10,f13,oK,jW,f20_1,d,f4_1,f9]
  ·linarith only[f20,d]
 ·obtain g|g|g|g|g|g|g|g:=g
  ·linarith only[b,f10,f13,jW,f19_1,d,g,f4_1,f5,f9]
  ·linarith only[f13,f19,g,f6,f7]
  ·linarith only[b,f10,f13,jW,f19_1,d,g,f4_1,f5,f9]
  ·linarith only[f112,f19,d,g,f7]
  ·linarith only[b,f10,f13,jW,f19_1,d,g,f5,f6,f9,g8,gC]
  ·linarith only[f112,f13,f19,d,g,f6,f7]
  ·obtain e|e|e|e|e|e|e|e:=e
   ·linarith only[b,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[f13,f19,e,f6,f7]
   ·linarith only[b,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[f112,f19,d,e,f7]
   ·linarith only[b,f10,f13,jW,f19_1,d,e,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,d,g,e,f6,f7]
   ·obtain h1|h1:=lt_or_ge x4 0
    ·linarith only[f29_1,e,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[b,f10,f114_1,f13,jW,f19_1,d,f27,e,f5,f6,f9,h2]
     ·obtain z|z:=lt_or_ge x8 2
      ·obtain c|c|c|c|c|c|c|c|c|c:=c
       ·linarith only[b,f10,f114,jW,f19_1,d,f4_1,f6_1,f9,c,g1_1,h2,z]
       ·linarith only[b,f10,f114,kI,f19_1,d,f4_1,f6_1,f9,c,g1_1,h2,z]
       ·linarith only[f114,c,h2]
       ·linarith only[b,f10,jW,kI,f19_1,d,f4_1,f6_1,f9,c,g1_1,z]
       ·linarith only[b,f10,f114,jW,kI,f19_1,d,f4_1,f6_1,f9,c,h2]
       ·linarith only[f19_1,c,g9_1,z]
       ·linarith only[b,f10,f114,kI,f19_1,g,f4_1,f6_1,f9,c,g1_1,h2,z]
       ·linarith only[b,f10,f114,jW,f19_1,d,f4_1,f6_1,f9,c,g1_1,h2,z]
       ·linarith only[f19,c]
       ·linarith only[f19_1,c]
      ·obtain h|h|h|h:=h
       ·linarith only[b,f10,f13,jW,f19_1,h,d,f4_1,f9,g1,z]
       ·obtain h4|h4:=lt_or_ge t 3
        ·obtain h5|h5:=lt_or_ge ρ 0
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[b,f10,f13,jW,f20,f20_1,h,f6,f9,g1,z,h4]
          ·linarith only[b,f10,f13,jW,f20_1,h,f6,f9,g1,z,h4,h5]
         ·obtain f|f|f:=f
          ·linarith only[b,f10,f13,kI,f,f19_1,f4,f9,g1,z,h5]
          ·linarith only[b,f10,f13,kI,f,f19_1,g,f6,f9,g1,z,h4]
          ·linarith only[b,f10,f13,f,f19_1,g,f4,f9,g1,z,h4,h5]
        ·obtain h6|h6:=lt_or_ge x4 1
         ·linarith only[b,f10,f13,kI,f19_1,h,f27_1,f29_1,f4_1,f6_1,f9,h4,h6]
         ·obtain h7|h7:=lt_or_ge x6 2
          ·linarith only[f114_1,h4,h7]
          ·linarith only[b,f10,f114,f13,jW,kI,f19_1,h,f4_1,f6_1,f9,h7]
       ·linarith only[b,f10,f13,jW,f19_1,h,d,f4_1,f9,g1,z]
       ·linarith only[b,f10,f13,jW,f19_1,h,d,f4_1,f9,g1,z]
   ·obtain h8|h8:=lt_or_ge x3 0
    ·linarith only[f27_1,g,h8]
    ·obtain h9|h9:=lt_or_ge x6 1
     ·linarith only[b,f10,f114_1,f13,jW,f19_1,d,g,f5,f6,f9,h9]
     ·obtain o|o:=lt_or_ge x8 2
      ·obtain c|c|c|c|c|c|c|c|c|c:=c
       ·linarith only[b,f10,f114,jW,f19_1,d,f4_1,f6_1,f9,c,g1_1,o,h9]
       ·linarith only[b,f10,f114,kI,f19_1,d,f4_1,f6_1,f9,c,g1_1,o,h9]
       ·linarith only[f114,c,h9]
       ·linarith only[b,f10,jW,kI,f19_1,d,f4_1,f6_1,f9,c,g1_1,o]
       ·linarith only[b,f10,f114,jW,kI,f19_1,d,f4_1,f6_1,f9,c,h9]
       ·linarith only[f19_1,c,g9_1,o]
       ·linarith only[b,f10,f114,kI,f19_1,g,f4_1,f6_1,f9,c,g1_1,o,h9]
       ·linarith only[b,f10,f114,jW,f19_1,d,f4_1,f6_1,f9,c,g1_1,o,h9]
       ·linarith only[f19,c]
       ·linarith only[f19_1,c]
      ·obtain h|h|h|h:=h
       ·linarith only[b,f10,f13,jW,f19_1,h,d,f4_1,f9,g1,o]
       ·obtain P|P:=lt_or_ge t 3
        ·obtain we|we:=lt_or_ge ρ 0
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[b,f10,f114,f13,jW,f20,f20_1,h,f4_1,f6_1,f9,h9]
          ·linarith only[b,f10,f13,jW,f20_1,h,f6,f9,g1,o,P,we]
         ·obtain f|f|f:=f
          ·linarith only[b,f10,f13,kI,f,f19_1,f4,f9,g1,o,we]
          ·linarith only[b,f10,f13,kI,f,f19_1,g,f6,f9,g1,o,P]
          ·linarith only[b,f10,f13,f,f19_1,f27,f4,f9,g1,o,P,we,h8]
        ·obtain wy|wy:=lt_or_ge x6 2
         ·linarith only[f114_1,P,wy]
         ·linarith only[b,f10,f114,f13,jW,kI,f19_1,h,f4_1,f6_1,f9,wy]
       ·linarith only[b,f10,f13,jW,f19_1,h,d,f4_1,f9,g1,o]
       ·linarith only[b,f10,f13,jW,f19_1,h,d,f4_1,f9,g1,o]
  ·obtain e|e|e|e|e|e|e|e:=e
   ·linarith only[b,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[f13,f19,e,f6,f7]
   ·linarith only[b,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[f112,f19,d,e,f7]
   ·linarith only[b,f10,f13,jW,f19_1,d,e,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,f19,d,e,f6,f7]
   ·obtain wz|wz:=lt_or_ge x4 0
    ·linarith only[f29_1,e,wz]
    ·obtain w|w:=lt_or_ge x6 1
     ·linarith only[b,f10,f114_1,f13,jW,f19_1,d,f27,f29,f5,f6,f9,wz,w]
     ·obtain l|l:=lt_or_ge x8 2
      ·obtain c|c|c|c|c|c|c|c|c|c:=c
       ·linarith only[b,f10,f114,jW,f19_1,d,f4_1,f6_1,f9,c,g1_1,w,l]
       ·linarith only[b,f10,f114,kI,f19_1,d,f4_1,f6_1,f9,c,g1_1,w,l]
       ·linarith only[f114,c,w]
       ·linarith only[b,f10,jW,kI,f19_1,d,f4_1,f6_1,f9,c,g1_1,l]
       ·linarith only[b,f10,f114,jW,kI,f19_1,d,f4_1,f6_1,f9,c,w]
       ·linarith only[f19_1,c,g9_1,l]
       ·linarith only[b,f10,f114,kI,f19_1,f27,e,f4_1,f6_1,f9,c,g1_1,w,l]
       ·linarith only[b,f10,f114,jW,f19_1,d,f4_1,f6_1,f9,c,g1_1,w,l]
       ·linarith only[f19,c]
       ·linarith only[f19_1,c]
      ·obtain h|h|h|h:=h
       ·linarith only[b,f10,f13,jW,f19_1,h,d,f4_1,f9,g1,l]
       ·obtain x|x:=lt_or_ge t 3
        ·obtain wf|wf:=lt_or_ge ρ 0
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[b,f10,f13,jW,f20,f20_1,h,f6,f9,g1,l,x]
          ·linarith only[b,f10,f13,jW,f20_1,h,f6,f9,g1,l,x,wf]
         ·obtain f|f|f:=f
          ·linarith only[b,f10,f13,kI,f,f19_1,f4,f9,g1,l,wf]
          ·linarith only[b,f10,f13,kI,f,f19_1,f27,e,f6,f9,g1,l,x]
          ·linarith only[b,f10,f13,f,f19_1,f27,e,f4,f9,g1,l,x,wf]
        ·obtain wg|wg:=lt_or_ge x3 3
         ·obtain wA|wA:=lt_or_ge x4 1
          ·linarith only[b,f10,f13,kI,f19_1,h,f29_1,g,f4_1,f6_1,f9,x,wA]
          ·obtain wB|wB:=lt_or_ge x5 1
           ·linarith only[b,f10,f113_1,f13,kI,f19_1,h,f27,f29,f4_1,f6_1,f9,wA,wB]
           ·linarith only[f113,g,x,wg,wB]
         ·obtain xd|xd:=lt_or_ge x2 0
          ·obtain wC|wC:=lt_or_ge x4 2
           ·obtain wD|wD:=lt_or_ge t 4
            ·linarith only[b,f10,f13,jW,f19_1,h,f27,f4_1,f6,f9,wg,wD]
            ·linarith only[b,f10,f13,kI,f19_1,h,f29_1,g,f4_1,f6_1,f9,wC,wD]
           ·linarith only[b,f10,f13,jW,kI,f19_1,h,f27,f29,f4_1,f6_1,f9,wC]
          ·linarith only[b,f10,f12,f13,jW,kI,f19_1,f27,f4_1,f6_1,f9,wg,xd]
       ·linarith only[b,f10,f13,jW,f19_1,h,d,f4_1,f9,g1,l]
       ·linarith only[b,f10,f13,jW,f19_1,h,d,f4_1,f9,g1,l]
   ·obtain I|I:=lt_or_ge t 1
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[b,f10,f13,jW,f19,f20,d,f5,f6,f9,I]
     ·obtain wh|wh:=lt_or_ge x4 0
      ·obtain f|f|f:=f
       ·linarith only[f13,f,f20_1,d,g,e,f6,f7,wh]
       ·linarith only[b,f10,f13,kI,f,f20_1,d,f5,f6,f9,I]
       ·linarith only[b,f10,f13,f,f20_1,d,g,e,f5,f6,f9,I,wh]
      ·linarith only[b,f10,f13,jW,f19_1,f20,f27,f29,f5,f6,f9,I,wh]
    ·obtain q|q:=lt_or_ge x6 1
     ·linarith only[f114_1,I,q]
     ·obtain n|n:=lt_or_ge x8 2
      ·obtain c|c|c|c|c|c|c|c|c|c:=c
       ·linarith only[b,f10,f114,jW,f19_1,d,f4_1,f6_1,f9,c,g1_1,q,n]
       ·linarith only[b,f10,f114,kI,f19_1,d,f4_1,f6_1,f9,c,g1_1,q,n]
       ·linarith only[f114,c,q]
       ·linarith only[b,f10,jW,kI,f19_1,d,f4_1,f6_1,f9,c,g1_1,n]
       ·linarith only[b,f10,f114,jW,kI,f19_1,d,f4_1,f6_1,f9,c,q]
       ·linarith only[f19_1,c,g9_1,n]
       ·linarith only[b,f10,f114,kI,f19_1,d,f4_1,f6_1,f9,c,g1_1,q,n]
       ·linarith only[b,f10,f114,jW,f19_1,d,f4_1,f6_1,f9,c,g1_1,q,n]
       ·linarith only[f19,c]
       ·linarith only[f19_1,c]
      ·obtain h|h|h|h:=h
       ·linarith only[b,f10,f13,jW,f19_1,h,d,f4_1,f9,g1,n]
       ·obtain J|J:=lt_or_ge t 3
        ·obtain wb|wb:=lt_or_ge x4 1
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[f114,f19,f20,d,g,e,g9,q,n,wb]
          ·obtain f|f|f:=f
           ·linarith only[f13,f,f20_1,d,g,e,f6,g9,n,wb]
           ·linarith only[b,f10,f13,kI,f,f20_1,d,f6,f9,g1,n,J]
           ·linarith only[b,f10,f13,f,f20_1,d,g,e,f6,f9,g1,n,J,wb]
         ·linarith only[b,f10,f13,jW,f19_1,h,f27,f29,f6,f9,g1,n,J,wb]
        ·obtain wE|wE:=lt_or_ge x3 3
         ·obtain wF|wF:=lt_or_ge x5 1
          ·linarith only[b,f10,f113_1,f13,kI,f19_1,h,f4_1,f6_1,f9,J,wF]
          ·linarith only[f113,g,J,wE,wF]
         ·obtain wG|wG:=lt_or_ge x4 2
          ·linarith only[e,wE,wG]
          ·linarith only[b,f10,f13,jW,kI,f19_1,h,f27,f29,f4_1,f6_1,f9,wG]
       ·linarith only[b,f10,f13,jW,f19_1,h,d,f4_1,f9,g1,n]
       ·linarith only[b,f10,f13,jW,f19_1,h,d,f4_1,f9,g1,n]
 ·obtain g|g|g|g|g|g|g|g:=g
  ·linarith only[b,f10,f13,jW,f19_1,d,g,f4_1,f5,f9]
  ·linarith only[f13,f19,g,f6,f7]
  ·linarith only[b,f10,f13,jW,f19_1,d,g,f4_1,f5,f9]
  ·linarith only[b,f10,f13,oK,jW,f19,g,f4,f5,f9]
  ·linarith only[b,f10,f13,jW,f19_1,d,g,f5,f6,f9,g8,gC]
  ·linarith only[b,f10,f13,jW,f19,d,g,f5,f6,f7,f9]
  ·obtain e|e|e|e|e|e|e|e:=e
   ·linarith only[b,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[f13,f19,e,f6,f7]
   ·linarith only[b,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[b,f10,f112,oK,jW,f19,g,e,f5,f6_1,f9]
   ·linarith only[b,f10,f13,jW,f19_1,d,e,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,oK,g,e,f6,f7]
   ·obtain c|c|c|c|c|c|c|c|c|c:=c
    ·obtain wH|wH:=lt_or_ge x1 1
     ·linarith only[b,f10,f110_1,f13,jW,f19_1,d,f4_1,f5,f9,wH]
     ·linarith only[f11,c,wH]
    ·obtain wi|wi:=lt_or_ge x1 2
     ·linarith only[f11_1,c,wi]
     ·obtain f|f|f:=f
      ·linarith only[f11,f,wi]
      ·linarith only[b,f10,f13,kI,f,f19_1,d,f27,e,f4_1,f6_1,f9]
      ·linarith only[b,f10,f11,f13,f,f19_1,d,f27,e,f4_1,f6_1,f9,wi]
    ·obtain xe|xe:=lt_or_ge x4 0
     ·linarith only[f29_1,e,xe]
     ·obtain xf|xf:=lt_or_ge x5 0
      ·linarith only[f113_1,g,c,xf]
      ·obtain wI|wI:=lt_or_ge x6 1
       ·linarith only[b,f10,f114_1,f13,jW,f19_1,d,g,f5,f6,f9,wI]
       ·linarith only[f114,c,wI]
    ·obtain xg|xg:=lt_or_ge x4 1
     ·linarith only[b,f10,f13,kI,f19_1,d,f27_1,f29_1,f4_1,f6_1,f9,c,xg]
     ·obtain wJ|wJ:=lt_or_ge x6 2
      ·linarith only[f114_1,c,wJ]
      ·linarith only[b,f10,f114,f13,jW,kI,f19_1,d,f4_1,f6_1,f9,wJ]
    ·obtain xh|xh:=lt_or_ge x4 0
     ·linarith only[f29_1,e,xh]
     ·obtain wj|wj:=lt_or_ge x5 0
      ·obtain wK|wK:=lt_or_ge x8 1
       ·linarith only[b,f10,f113_1,oK,jW,f19_1,g,f4_1,f6_1,f9,g1_1,wj,wK]
       ·linarith only[b,f10,f113_1,kI,f19,d,g,f6_1,f9,c,g1,wj,wK]
      ·obtain wL|wL:=lt_or_ge x6 1
       ·linarith only[b,f10,f114_1,f13,jW,f19_1,d,g,f5,f6,f9,wL]
       ·linarith only[b,f10,f113,f114,jW,f19_1,d,f4_1,f6_1,f9,c,wj,wL]
    ·obtain A|A:=lt_or_ge x8 2
     ·linarith only[f19_1,c,g9_1,A]
     ·obtain B|B:=lt_or_ge t 3
      ·obtain wk|wk:=lt_or_ge ρ 0
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,d,f6,f9,g1,A,B]
        ·linarith only[b,f10,f13,jW,f20_1,d,f6,f9,g1,A,B,wk]
       ·obtain f|f|f:=f
        ·linarith only[b,f10,f13,kI,f,f19_1,f9,c,g1,A,wk]
        ·linarith only[b,f10,f13,kI,f,f19_1,f27,e,f6,f9,g1,A,B]
        ·linarith only[b,f10,f13,f,f19_1,g,f9,c,g1,A,B,wk]
      ·obtain xi|xi:=lt_or_ge x4 1
       ·linarith only[b,f10,f13,kI,f19_1,d,f27_1,f29_1,f4_1,f6_1,f9,B,xi]
       ·obtain wM|wM:=lt_or_ge x6 2
        ·linarith only[f114_1,B,wM]
        ·linarith only[b,f10,f114,f13,jW,kI,f19_1,d,f4_1,f6_1,f9,wM]
    ·obtain xj|xj:=lt_or_ge x2 1
     ·obtain xk|xk:=lt_or_ge x4 0
      ·linarith only[f29_1,e,xk]
      ·obtain wN|wN:=lt_or_ge x5 0
       ·linarith only[b,f10,f113_1,f13,kI,f19_1,f27,e,f4_1,f6_1,f9,c,wN]
       ·linarith only[b,f10,f113,f13,jW,kI,f19_1,f4_1,f9,c,wN]
     ·linarith only[b,f10,f12,f13,kI,f19_1,g,f4_1,f5,f6_1,f9,xj]
    ·obtain wc|wc:=lt_or_ge x2 0
     ·obtain wO|wO:=lt_or_ge x6 2
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[b,f10,f12_1,f13,jW,f20,f20_1,d,f4_1,f9,wc]
       ·obtain wP|wP:=lt_or_ge x8 2
        ·linarith only[b,f10,f12_1,jW,f19_1,f20,d,f4_1,f9,g1_1,wc,wP]
        ·linarith only[b,f10,f114_1,f12_1,f13,jW,f20_1,d,f6,f9,g1,wc,wO,wP]
      ·linarith only[b,f10,f114,f13,jW,kI,f19_1,d,f4_1,f6_1,f9,wO]
     ·linarith only[f12,c,wc]
    ·linarith only[f19,c]
    ·linarith only[f19_1,c]
   ·obtain c|c|c|c|c|c|c|c|c|c:=c
    ·obtain wQ|wQ:=lt_or_ge x1 1
     ·linarith only[b,f10,f110_1,f13,jW,f19_1,d,f4_1,f5,f9,wQ]
     ·linarith only[f11,c,wQ]
    ·obtain wl|wl:=lt_or_ge x1 2
     ·linarith only[f11_1,c,wl]
     ·obtain f|f|f:=f
      ·linarith only[f11,f,wl]
      ·linarith only[b,f10,f13,kI,f,f19_1,d,g,f4_1,f6_1,f9]
      ·linarith only[b,f10,f11,f13,f,f19_1,d,g,f4_1,f6_1,f9,wl]
    ·obtain wR|wR:=lt_or_ge x3 0
     ·linarith only[f27_1,g,wR]
     ·obtain xl|xl:=lt_or_ge x5 0
      ·linarith only[f113_1,g,c,xl]
      ·obtain wS|wS:=lt_or_ge x6 1
       ·linarith only[b,f10,f114_1,f13,jW,f19_1,d,f27,f5,f6,f9,wR,wS]
       ·linarith only[f114,c,wS]
    ·obtain wT|wT:=lt_or_ge x6 2
     ·linarith only[f114_1,c,wT]
     ·linarith only[b,f10,f114,f13,jW,kI,f19_1,d,f4_1,f6_1,f9,wT]
    ·obtain wm|wm:=lt_or_ge x3 0
     ·linarith only[f27_1,g,wm]
     ·obtain wn|wn:=lt_or_ge x5 0
      ·obtain wU|wU:=lt_or_ge x8 1
       ·linarith only[b,f10,f113_1,oK,jW,f19_1,g,f4_1,f6_1,f9,g1_1,wn,wU]
       ·linarith only[b,f10,f113_1,kI,f19,d,f27,f6_1,f9,c,g1,wm,wn,wU]
      ·obtain wV|wV:=lt_or_ge x6 1
       ·linarith only[b,f10,f114_1,f13,jW,f19_1,d,f27,f5,f6,f9,wm,wV]
       ·linarith only[b,f10,f113,f114,jW,f19_1,d,f4_1,f6_1,f9,c,wn,wV]
    ·obtain C|C:=lt_or_ge x8 2
     ·linarith only[f19_1,c,g9_1,C]
     ·obtain K|K:=lt_or_ge t 3
      ·obtain wo|wo:=lt_or_ge ρ 0
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,d,f6,f9,g1,C,K]
        ·linarith only[b,f10,f13,jW,f20_1,d,f6,f9,g1,C,K,wo]
       ·obtain f|f|f:=f
        ·linarith only[b,f10,f13,kI,f,f19_1,f9,c,g1,C,wo]
        ·linarith only[b,f10,f13,kI,f,f19_1,g,f6,f9,g1,C,K]
        ·linarith only[b,f10,f13,f,f19_1,g,f9,c,g1,C,K,wo]
      ·obtain wW|wW:=lt_or_ge x6 2
       ·linarith only[f114_1,K,wW]
       ·linarith only[b,f10,f114,f13,jW,kI,f19_1,d,f4_1,f6_1,f9,wW]
    ·obtain xm|xm:=lt_or_ge x2 1
     ·obtain wX|wX:=lt_or_ge x3 0
      ·linarith only[f27_1,g,wX]
      ·obtain wY|wY:=lt_or_ge x5 0
       ·linarith only[b,f10,f113_1,f13,kI,f19_1,f27,f4_1,f6_1,f9,c,wX,wY]
       ·linarith only[b,f10,f113,f13,jW,kI,f19_1,f4_1,f9,c,wY]
     ·linarith only[b,f10,f12,f13,kI,f19_1,g,f4_1,f5,f6_1,f9,xm]
    ·obtain wd|wd:=lt_or_ge x2 0
     ·obtain wZ|wZ:=lt_or_ge x6 2
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[b,f10,f12_1,f13,jW,f20,f20_1,d,f4_1,f9,wd]
       ·obtain w0|w0:=lt_or_ge x8 2
        ·linarith only[b,f10,f12_1,jW,f19_1,f20,d,f9,g1,g9_1,wd,w0]
        ·linarith only[b,f10,f114_1,f12_1,f13,jW,f20_1,d,f6,f9,g1,wd,wZ,w0]
      ·linarith only[b,f10,f114,f13,jW,kI,f19_1,d,f4_1,f6_1,f9,wZ]
     ·linarith only[f12,c,wd]
    ·linarith only[f19,c]
    ·linarith only[f19_1,c]
  ·obtain e|e|e|e|e|e|e|e:=e
   ·linarith only[b,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[f13,f19,e,f6,f7]
   ·linarith only[b,f10,f13,jW,f19_1,d,e,f4_1,f5,f9]
   ·linarith only[b,f10,f13,oK,jW,f19,e,f4,f5,f9]
   ·linarith only[b,f10,f13,jW,f19_1,d,e,f5,f6,f9,g8,gC]
   ·linarith only[b,f10,f13,jW,f19,d,e,f5,f6,f7,f9]
   ·obtain c|c|c|c|c|c|c|c|c|c:=c
    ·obtain w1|w1:=lt_or_ge x1 1
     ·linarith only[b,f10,f110_1,f13,jW,f19_1,d,f4_1,f5,f9,w1]
     ·linarith only[f11,c,w1]
    ·obtain wp|wp:=lt_or_ge x1 2
     ·linarith only[f11_1,c,wp]
     ·obtain f|f|f:=f
      ·linarith only[f11,f,wp]
      ·linarith only[b,f10,f13,kI,f,f19_1,d,f27,e,f4_1,f6_1,f9]
      ·linarith only[b,f10,f11,f13,f,f19_1,d,f27,e,f4_1,f6_1,f9,wp]
    ·obtain xn|xn:=lt_or_ge x4 0
     ·linarith only[f29_1,e,xn]
     ·obtain w2|w2:=lt_or_ge x5 0
      ·linarith only[f113_1,f27,e,c,w2]
      ·obtain wq|wq:=lt_or_ge x3 1
       ·linarith only[b,f10,f113,f13,jW,f19_1,d,g,f5,f6,f9,w2,wq]
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,d,f27,f4_1,f6_1,f9,wq]
        ·linarith only[b,f10,f13,jW,f19_1,f20,f27,f4_1,f6,f9,c,wq]
    ·obtain wr|wr:=lt_or_ge x3 3
     ·obtain w3|w3:=lt_or_ge x4 1
      ·linarith only[b,f10,f13,kI,f19_1,d,f29_1,g,f4_1,f6_1,f9,c,w3]
      ·obtain w4|w4:=lt_or_ge x5 1
       ·linarith only[b,f10,f113_1,f13,kI,f19_1,d,f27,f29,f4_1,f6_1,f9,w3,w4]
       ·linarith only[f113,g,c,wr,w4]
     ·obtain xo|xo:=lt_or_ge x2 0
      ·obtain w5|w5:=lt_or_ge x4 2
       ·obtain w6|w6:=lt_or_ge t 4
        ·linarith only[b,f10,f13,jW,f19_1,d,f27,f4_1,f6,f9,wr,w6]
        ·linarith only[b,f10,f13,kI,f19_1,d,f29_1,g,f4_1,f6_1,f9,w5,w6]
       ·linarith only[b,f10,f13,jW,kI,f19_1,d,f27,f29,f4_1,f6_1,f9,w5]
      ·linarith only[b,f10,f12,f13,jW,kI,f19_1,f27,f4_1,f6_1,f9,wr,xo]
    ·obtain xp|xp:=lt_or_ge x4 0
     ·linarith only[f29_1,e,xp]
     ·obtain ws|ws:=lt_or_ge x5 0
      ·obtain w7|w7:=lt_or_ge x8 1
       ·linarith only[b,f10,f113_1,oK,jW,f19_1,f27,e,f4_1,f6_1,f9,g1_1,ws,w7]
       ·linarith only[b,f10,f113_1,kI,f19,d,f27,e,f6_1,f9,c,g1,ws,w7]
      ·obtain wt|wt:=lt_or_ge x3 1
       ·linarith only[b,f10,f113,f13,jW,f19_1,d,g,f5,f6,f9,ws,wt]
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,d,f27,f4_1,f6_1,f9,wt]
        ·linarith only[b,f10,f13,jW,f19_1,f20,f27,f4_1,f6_1,f9,c,wt]
    ·obtain D|D:=lt_or_ge x8 2
     ·linarith only[f19_1,c,g9_1,D]
     ·obtain E|E:=lt_or_ge t 3
      ·obtain wu|wu:=lt_or_ge ρ 0
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,d,f6,f9,g1,D,E]
        ·linarith only[b,f10,f13,jW,f20_1,d,f6,f9,g1,D,E,wu]
       ·obtain f|f|f:=f
        ·linarith only[b,f10,f13,kI,f,f19_1,f9,c,g1,D,wu]
        ·linarith only[b,f10,f13,kI,f,f19_1,f27,e,f6,f9,g1,D,E]
        ·linarith only[b,f10,f13,f,f19_1,f27,e,f9,c,g1,D,E,wu]
      ·obtain wv|wv:=lt_or_ge x3 3
       ·obtain w8|w8:=lt_or_ge x4 1
        ·linarith only[b,f10,f13,kI,f19_1,d,f29_1,g,f4_1,f6_1,f9,E,w8]
        ·obtain w9|w9:=lt_or_ge x5 1
         ·linarith only[b,f10,f113_1,f13,kI,f19_1,d,f27,f29,f4_1,f6_1,f9,w8,w9]
         ·linarith only[f113,g,E,wv,w9]
       ·obtain xq|xq:=lt_or_ge x2 0
        ·obtain xa|xa:=lt_or_ge x4 2
         ·obtain xb|xb:=lt_or_ge t 4
          ·linarith only[b,f10,f13,jW,f19_1,d,f27,f4_1,f6,f9,wv,xb]
          ·linarith only[b,f10,f13,kI,f19_1,d,f29_1,g,f4_1,f6_1,f9,xa,xb]
         ·linarith only[b,f10,f13,jW,kI,f19_1,d,f27,f29,f4_1,f6_1,f9,xa]
        ·linarith only[b,f10,f12,f13,jW,kI,f19_1,f27,f4_1,f6_1,f9,wv,xq]
    ·obtain ww|ww:=lt_or_ge x2 1
     ·obtain wx|wx:=lt_or_ge x4 0
      ·linarith only[f29_1,e,wx]
      ·obtain L|L:=lt_or_ge x5 0
       ·linarith only[b,f10,f113_1,f13,kI,f19_1,f27,e,f4_1,f6_1,f9,c,L]
       ·linarith only[b,f10,f113,f13,jW,kI,f19_1,f4_1,f9,c,L]
     ·linarith only[b,f10,f12,f13,kI,f19_1,f27,e,f4_1,f5,f6_1,f9,ww]
    ·obtain r|r:=lt_or_ge x2 0
     ·obtain M|M:=lt_or_ge x6 2
      ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[b,f10,f12_1,f13,jW,f20,f20_1,d,f4_1,f9,r]
       ·obtain N|N:=lt_or_ge x8 2
        ·linarith only[b,f10,f12_1,jW,f19_1,f20,d,f4_1,f9,g9_1,r,N]
        ·linarith only[b,f10,f114_1,f12_1,f13,jW,f20_1,d,f6,f9,g1,r,M,N]
      ·linarith only[b,f10,f114,f13,jW,kI,f19_1,d,f4_1,f6_1,f9,M]
     ·linarith only[f12,c,r]
    ·linarith only[f19,c]
    ·linarith only[f19_1,c]
   ·obtain p|p:=lt_or_ge t 1
    ·obtain s|s:=lt_or_ge x3 (-1)
     ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·linarith only[f13,oK,f19,f20,g,f6,f7,s]
      ·obtain G|G:=lt_or_ge ρ 1
       ·linarith only[oK,f20_1,d,g,f6,s,G]
       ·obtain f|f|f:=f
        ·obtain O|O:=lt_or_ge x1 2
         ·linarith only[f11_1,f13,f20_1,g,f6,f7,s,G,O]
         ·linarith only[f11,f,O]
        ·obtain Q|Q:=lt_or_ge x1 3
         ·linarith only[f11_1,f,Q]
         ·obtain R|R:=lt_or_ge x3 (-4)
          ·obtain S|S:=lt_or_ge x4 (-2)
           ·linarith only[b,f10,f13,oK,kI,f20_1,g,e,f5,f6,f9,p,S]
           ·linarith only[f29,R,S]
          ·linarith only[b,f10,f11,f13,kI,f19_1,f27,f5,f6,f9,p,Q,R]
        ·linarith only[b,f10,f13,oK,f,f19_1,f5,f6,f9,p,G]
     ·obtain T|T:=lt_or_ge x4 0
      ·linarith only[e,s,T]
      ·linarith only[b,f10,f13,jW,f19_1,d,f27,f29,f5,f6,f9,p,T]
    ·obtain k|k:=lt_or_ge x6 1
     ·linarith only[f114_1,p,k]
     ·obtain j|j:=lt_or_ge x8 2
      ·obtain c|c|c|c|c|c|c|c|c|c:=c
       ·linarith only[b,f10,f114,jW,f19_1,d,f4_1,f6_1,f9,c,g1_1,k,j]
       ·obtain U|U:=lt_or_ge x1 2
        ·linarith only[f11_1,c,U]
        ·linarith only[b,f10,f11,f114,kI,f19_1,d,f4_1,f6_1,f9,g1_1,k,j,U]
       ·linarith only[f114,c,k]
       ·linarith only[b,f10,oK,jW,kI,f19_1,f4_1,f6_1,f9,c,g1_1,j]
       ·obtain V|V:=lt_or_ge x8 1
        ·linarith only[b,f10,f114,oK,jW,kI,f19_1,f4_1,f6_1,f9,g1_1,k,V]
        ·linarith only[b,f10,f114,jW,kI,f19_1,d,f6_1,f9,c,g1,k,V]
       ·linarith only[f19_1,c,g9_1,j]
       ·linarith only[b,f10,f114,kI,f19_1,d,f4_1,f6_1,f9,c,g1_1,k,j]
       ·linarith only[b,f10,f114,jW,f19_1,d,f4_1,f6_1,f9,c,g1_1,k,j]
       ·linarith only[f19,c]
       ·linarith only[f19_1,c]
      ·obtain u|u:=lt_or_ge t 3
       ·obtain v|v:=lt_or_ge x4 1
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f114,f19,f20,d,g,e,f6,g9,k,j,v]
         ·obtain f|f|f:=f
          ·linarith only[f13,f,f20_1,d,g,e,f6,g9,j,v]
          ·linarith only[b,f10,f13,kI,f,f19_1,d,f6,f9,g1,j,u]
          ·linarith only[b,f10,f114,f13,f,f20_1,d,g,e,f9,g1,g9,k,j,v]
        ·linarith only[b,f10,f13,jW,f19_1,d,f27,f29,f6,f9,g1,j,u,v]
       ·obtain W|W:=lt_or_ge x3 3
        ·obtain F|F:=lt_or_ge x5 1
         ·linarith only[b,f10,f113_1,f13,kI,f19_1,d,f4_1,f6_1,f9,u,F]
         ·linarith only[f113,g,u,W,F]
        ·obtain wa|wa:=lt_or_ge x4 2
         ·linarith only[e,W,wa]
         ·linarith only[b,f10,f13,jW,kI,f19_1,d,f27,f29,f4_1,f6_1,f9,wa]
lemma iv5{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=181852*((8*a+20*ρ-8*τ))+2545184*(H)-365911*(y)-2545166*(τ)+3463630*(Ce 2 τ)+107903*(i)+426875*(m)-1088896*((a%2))+5816317:=by
 have e:=ivh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzm s d b c)
 linarith only[e]
lemma ivi(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ)(hh:cuE H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ):
 0<=2545184*H+1454816*a+107903*i+426875*m-1088896*x0+3463630*xC-365911*y+3637040*ρ-3999982*τ+2909609:=by
 obtain⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,e,wh,⟨f19,f19_1⟩,f20,c,v,j,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,_,⟨f35,f35_1⟩,_,_,_,h,g,d,_,_,⟨f111,_⟩,_,_,⟨_,f114_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g3,_⟩,⟨g4,_⟩,_,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have b:0 <=-2545184*H-1454816*a-107903*i-426875*m+1088896*x0-3463630*xC+365911*y-3637040*ρ+3999982*τ-2909610:=by clear*-bad0;omega
 obtain j|⟨j,n⟩:=j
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
         ·obtain v|v:=v
          ·linarith only[c,v]
          ·obtain h7|h7:=lt_or_ge x6 1
           ·linarith only[b,f10,jW,f19,c,j,f32,f33_1,f35_1,f3_1,f6_1,f9,h5,h6,h7]
           ·obtain h8|h8:=lt_or_ge x3 2
            ·linarith only[b,f10,jW,f19,c,j,f31_1,f33,f35,f4_1,f6_1,f9,h7,h8]
            ·obtain h9|h9:=lt_or_ge x4 2
             ·linarith only[b,f10,f111,f114_1,f13,jW,f20_1,f3_1,f8,f9,g2_1,g4,h8,h9]
             ·obtain zy|zy:=lt_or_ge x6 2
              ·linarith only[f31,f32,g7_1,zy,h8,h9]
              ·obtain zz|zz:=lt_or_ge x3 3
               ·linarith only[b,f10,jW,f19,c,v,f31_1,f4_1,f6_1,f9,g7,zy,zz]
               ·obtain zA|zA:=lt_or_ge x1 5
                ·linarith only[b,f10,f13,jW,f20_1,f3,f31,f4_1,f8,f9,zz,zA]
                ·obtain v4|v4:=lt_or_ge x4 3
                 ·linarith only[f13,f19,f32_1,f6,g2,zA,v4]
                 ·obtain BO|BO:=lt_or_ge x5 7
                  ·linarith only[b,f10,jW,f19,c,v,f32,f33_1,f4_1,f6_1,f9,v4,BO]
                  ·obtain zB|zB:=lt_or_ge ρ (-5)
                   ·linarith only[b,f10,f13,jW,f20_1,c,v,f4_1,f9,zB]
                   ·linarith only[b,f10,f13,jW,f20_1,c,f32,f4_1,f6_1,f9,v4,zB]
      ·linarith only[b,f10,f13,jW,f20_1,c,f5,f6_1,f9,g7,h2,h3]
   ·linarith only[f20,c]
  ·obtain h|h|h|h|h|h|h|h:=h
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain zC|zC:=lt_or_ge ρ 0
     ·linarith only[b,f10,f13,jW,f20_1,c,h,f4_1,f9,zC]
     ·linarith only[b,f10,f13,jW,f20_1,h,f5,f7,f9,zC]
    ·linarith only[f20,h]
   ·linarith only[f13,f19,h,f6,f7]
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain zD|zD:=lt_or_ge ρ 0
     ·linarith only[b,f10,jW,f20_1,c,h,f4_1,f8,f9,zD]
     ·linarith only[b,f10,f13,jW,f20,f20_1,f5,f7,f9,zD]
    ·linarith only[f20,j,h,f7]
   ·linarith only[f19,j,h,f7,f8]
   ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[f13,f20_1,h,f6,f7,f8]
    ·linarith only[f13,f19_1,f20,h,f6,f7]
   ·linarith only[f13,f19,j,h,f6,f7,f8]
   ·obtain g|g|g|g|g|g|g|g:=g
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain zE|zE:=lt_or_ge ρ 0
      ·linarith only[b,f10,f13,jW,f20_1,c,g,f4_1,f9,zE]
      ·linarith only[b,f10,f13,jW,f20_1,h,g,f5,f6_1,f9,zE]
     ·linarith only[f20,g]
    ·linarith only[f13,f19,g,f6,f7]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain zF|zF:=lt_or_ge ρ 0
      ·linarith only[b,f10,jW,f20_1,c,g,f4_1,f8,f9,zF]
      ·linarith only[b,f10,f13,jW,f20,f20_1,h,f5,f6_1,f9,zF]
     ·linarith only[f20,j,g,f7]
    ·linarith only[f19,j,g,f7,f8]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f20_1,g,f6,f7,f8]
     ·linarith only[f13,f19_1,f20,g,f6,f7]
    ·linarith only[f13,j,h,g,f6,f7,f8]
    ·obtain r|r:=lt_or_ge x1 1
     ·obtain lJ|lJ:=lt_or_ge x6 0
      ·linarith only[f35_1,g,lJ]
      ·obtain yD|yD:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain zG|zG:=lt_or_ge ρ 0
         ·linarith only[f19,c,f6,f8,yD,zG]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,g,f5,f6_1,f9,zG]
        ·obtain zH|zH:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,zH]
         ·linarith only[b,f10,f11,f13,kI,f19_1,f33,g,f5,f6,f9,yD,zH]
       ·obtain zI|zI:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,j,f3,f31_1,f33,g,f4_1,f6_1,f9,r,zI]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,j,f4_1,f6_1,f9,g2_1,r,yD]
         ·obtain zJ|zJ:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,zJ]
          ·linarith only[b,f10,f11,kI,f19_1,f31,f4_1,f6_1,f9,g2_1,r,yD,zI,zJ]
     ·obtain d|d|d|d|d|d|d|d|d|d:=d
      ·obtain zK|zK:=lt_or_ge x2 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f4_1,f9,r]
        ·linarith only[f11_1,f20,zK]
       ·linarith only[f11,d,zK]
      ·obtain v5|v5:=lt_or_ge x2 2
       ·linarith only[f11_1,d,v5]
       ·obtain e|e|e:=e
        ·linarith only[f11,e,v5]
        ·obtain zL|zL:=lt_or_ge x2 3
         ·linarith only[f11_1,e,zL]
         ·linarith only[b,f10,f11,f13,kI,f19_1,c,h,f4_1,f6_1,f9,zL]
        ·linarith only[b,f10,f11,f13,e,f19_1,c,h,f4_1,f6_1,f9,v5]
      ·obtain Ki|Ki:=lt_or_ge x3 0
       ·linarith only[f31_1,h,d,Ki]
       ·obtain zM|zM:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,r,zM]
        ·linarith only[f32,d,zM]
      ·obtain xc|xc:=lt_or_ge x1 3
       ·obtain zN|zN:=lt_or_ge x4 2
        ·linarith only[f32_1,d,zN]
        ·linarith only[b,f10,jW,kI,f19_1,c,f3,f32,f4_1,f6_1,f9,xc,zN]
       ·obtain xd|xd:=lt_or_ge x3 2
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,j,f31_1,g2,xc,xd]
         ·obtain uZ|uZ:=lt_or_ge x4 2
          ·linarith only[f32_1,d,uZ]
          ·obtain e|e|e:=e
           ·obtain zO|zO:=lt_or_ge x2 2
            ·linarith only[b,f10,f11_1,jW,f20_1,c,f31_1,f32,f3_1,f6_1,f9,xc,xd,uZ,zO]
            ·linarith only[f11,e,zO]
           ·linarith only[b,f10,f13,kI,e,f19_1,c,f32,f4_1,f6_1,f9,uZ]
           ·linarith only[b,f10,f13,e,f19_1,c,f31_1,f32,f4_1,f6_1,f9,xd,uZ]
        ·obtain vg|vg:=lt_or_ge x5 4
         ·linarith only[b,f10,f13,jW,f19_1,c,f31,f33_1,f3_1,f6,f9,xc,xd,vg]
         ·obtain h38|h38:=lt_or_ge x6 2
          ·linarith only[f35_1,vg,h38]
          ·obtain v6|v6:=lt_or_ge x1 4
           ·obtain zP|zP:=lt_or_ge t 4
            ·linarith only[b,f10,f13,jW,f19_1,c,f33,f3_1,f6,f9,xc,vg,zP]
            ·linarith only[b,f10,jW,f19_1,c,f31,f3_1,f6_1,f9,g2_1,xd,v6,zP]
           ·obtain v7|v7:=lt_or_ge t 5
            ·obtain zQ|zQ:=lt_or_ge ρ (-1)
             ·linarith only[b,f10,f13,jW,f19,c,f3_1,f6,f9,v6,v7,zQ]
             ·linarith only[b,f10,f13,jW,f19_1,f33,f3_1,f6,f9,vg,v6,v7,zQ]
            ·obtain zR|zR:=lt_or_ge x1 5
             ·linarith only[b,f10,jW,kI,f19_1,c,f3_1,f6_1,f9,g2_1,v7,zR]
             ·linarith only[b,f10,f13,jW,kI,f19_1,c,f3_1,f4_1,f9,zR]
      ·obtain vY|vY:=lt_or_ge x3 0
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[f19,f20,j,f31_1,g2,r,vY]
        ·obtain h45|h45:=lt_or_ge x6 0
         ·linarith only[f35_1,g,h45]
         ·obtain zS|zS:=lt_or_ge xC 1
          ·linarith only[kI,f20_1,j,f31_1,g2,r,vY,zS]
          ·linarith only[b,f10,f20_1,j,f31_1,f33,f3_1,g,f6_1,f9,d,r,vY,zS]
       ·obtain zT|zT:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,r,zT]
        ·linarith only[b,f10,jW,c,j,f31,f32,f3_1,f6_1,f9,d,r,vY,zT]
      ·obtain xe|xe:=lt_or_ge x1 2
       ·linarith only[f19_1,d,g2_1,xe]
       ·obtain wi|wi:=lt_or_ge t 3
        ·obtain v8|v8:=lt_or_ge ρ 0
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f6,f9,xe,wi]
          ·linarith only[f20,f20_1,c,f6,wi,v8]
         ·obtain h51|h51:=lt_or_ge x6 0
          ·linarith only[f35_1,g,h51]
          ·obtain zU|zU:=lt_or_ge x2 2
           ·obtain v9|v9:=lt_or_ge x3 1
            ·linarith only[f11_1,f31_1,d,v8,zU,v9]
            ·obtain zV|zV:=lt_or_ge x5 2
             ·linarith only[f13,f31,f33_1,f6,d,v9,zV]
             ·obtain h55|h55:=lt_or_ge x6 1
              ·linarith only[f35_1,zV,h55]
              ·obtain zW|zW:=lt_or_ge τ 2
               ·linarith only[b,f10,f13,jW,f19_1,f3_1,f9,d,xe,v8,zW]
               ·linarith only[b,f10,f13,jW,f19_1,f31,f3_1,f6,f9,xe,wi,v9,zW]
           ·linarith only[b,f10,f11,f13,kI,f19_1,f33,f3_1,g,f6,f9,xe,wi,zU]
        ·obtain xf|xf:=lt_or_ge x1 3
         ·obtain zX|zX:=lt_or_ge x4 2
          ·linarith only[f32_1,wi,zX]
          ·linarith only[b,f10,jW,kI,f19_1,c,f32,f3_1,f6_1,f9,g2_1,xf,zX]
         ·obtain xg|xg:=lt_or_ge x3 2
          ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[f19,f20,j,f31_1,g2,xf,xg]
           ·obtain vZ|vZ:=lt_or_ge x4 2
            ·linarith only[f32_1,wi,vZ]
            ·obtain e|e|e:=e
             ·obtain zY|zY:=lt_or_ge x2 2
              ·linarith only[b,f10,f11_1,jW,f20_1,c,f31_1,f32,f3_1,f6_1,f9,xf,xg,vZ,zY]
              ·linarith only[f11,e,zY]
             ·linarith only[b,f10,f13,kI,e,f19_1,c,f32,f4_1,f6_1,f9,vZ]
             ·linarith only[b,f10,f13,e,f19_1,c,f31_1,f32,f4_1,f6_1,f9,xg,vZ]
          ·obtain v0|v0:=lt_or_ge x5 4
           ·linarith only[b,f10,f13,jW,f19_1,c,f31,f33_1,f3_1,f6,f9,xf,xg,v0]
           ·obtain h63|h63:=lt_or_ge x6 2
            ·linarith only[f35_1,v0,h63]
            ·obtain za|za:=lt_or_ge x1 4
             ·obtain zZ|zZ:=lt_or_ge t 4
              ·linarith only[b,f10,f13,jW,f19_1,c,f33,f3_1,f6,f9,xf,v0,zZ]
              ·linarith only[b,f10,jW,f19_1,c,f31,f3_1,f6_1,f9,g2_1,xg,za,zZ]
             ·obtain zb|zb:=lt_or_ge t 5
              ·obtain z0|z0:=lt_or_ge ρ (-1)
               ·linarith only[b,f10,f13,jW,f19,c,f3_1,f6,f9,za,zb,z0]
               ·linarith only[b,f10,f13,jW,f19_1,f33,f3_1,f6,f9,v0,za,zb,z0]
              ·obtain z1|z1:=lt_or_ge x1 5
               ·linarith only[b,f10,jW,kI,f19_1,c,f3_1,f6_1,f9,g2_1,zb,z1]
               ·linarith only[b,f10,f13,jW,kI,f19_1,c,f3_1,f4_1,f9,z1]
      ·obtain e|e|e:=e
       ·obtain z2|z2:=lt_or_ge x2 2
        ·obtain z3|z3:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,g2,r,z3]
         ·linarith only[b,f10,f11_1,f13,jW,f19_1,f32,f4_1,f6_1,f9,d,z2,z3]
        ·linarith only[f11,e,z2]
       ·linarith only[b,f10,f13,kI,e,f19_1,f33,g,f4_1,f6_1,f9,d]
       ·linarith only[b,f10,f13,e,f19_1,f3_1,h,f4_1,f6_1,f9,d,r]
      ·obtain wg|wg:=lt_or_ge x3 2
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,f4_1,f9,d]
        ·obtain v1|v1:=lt_or_ge x1 3
         ·obtain z4|z4:=lt_or_ge x4 2
          ·linarith only[f20,f20_1,c,f32_1,f6,d,z4]
          ·linarith only[b,f10,jW,kI,f19_1,c,f32,f4_1,f6_1,f9,g2_1,v1,z4]
         ·obtain zc|zc:=lt_or_ge t 4
          ·linarith only[f20_1,c,f31_1,f6,d,g2,wg,v1,zc]
          ·obtain h75|h75:=lt_or_ge x5 3
           ·linarith only[b,f10,kI,f20_1,c,f33_1,f3_1,f6_1,f9,d,v1,zc,h75]
           ·obtain z5|z5:=lt_or_ge xC 1
            ·linarith only[b,f10,kI,f20_1,c,f31_1,f3_1,f6_1,f9,wg,v1,zc,z5]
            ·linarith only[b,f10,kI,f20_1,c,f31_1,f4_1,f9,d,wg,z5]
       ·obtain zd|zd:=lt_or_ge x5 4
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f20,f20_1,c,f31,f4_1,f9,wg]
         ·linarith only[b,f10,f13,jW,f19_1,f20,f31,f33_1,f4_1,f6,f9,wg,zd]
        ·obtain h78|h78:=lt_or_ge x6 2
         ·linarith only[f35_1,zd,h78]
         ·obtain ze|ze:=lt_or_ge x1 4
          ·obtain z6|z6:=lt_or_ge t 4
           ·linarith only[b,f10,f13,jW,f19_1,c,f33,f4_1,f6,f9,zd,z6]
           ·linarith only[b,f10,jW,f19_1,c,f3,f31,f4_1,f6_1,f9,wg,ze,z6]
          ·obtain zf|zf:=lt_or_ge t 5
           ·obtain z7|z7:=lt_or_ge ρ (-1)
            ·linarith only[b,f10,f13,jW,f19,c,f3_1,f6,f9,ze,zf,z7]
            ·linarith only[b,f10,f13,jW,f19_1,f31,f3_1,f6,f9,wg,ze,zf,z7]
           ·obtain z8|z8:=lt_or_ge x1 5
            ·linarith only[b,f10,jW,kI,f19_1,c,f3_1,f6_1,f9,g2_1,zf,z8]
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f3_1,f4_1,f9,z8]
      ·linarith only[f19,d]
      ·linarith only[f19_1,d]
    ·obtain q|q:=lt_or_ge x1 1
     ·obtain z9|z9:=lt_or_ge x5 0
      ·linarith only[f33_1,h,z9]
      ·obtain v2|v2:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h87|h87:=lt_or_ge ρ 0
         ·linarith only[f19,c,f6,f8,v2,h87]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f5,f6_1,f9,z9,h87]
        ·obtain h88|h88:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,h88]
         ·linarith only[b,f10,f11,f13,kI,f19_1,h,f5,f6,f9,v2,h88]
       ·obtain h89|h89:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,j,f31_1,h,f4_1,f6_1,f9,g2_1,q,h89]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,j,f4_1,f6_1,f9,g2_1,q,v2]
         ·obtain h90|h90:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,h90]
          ·linarith only[b,f10,f11,kI,f19_1,f3,f31,f4_1,f6_1,f9,q,v2,h89,h90]
     ·obtain d|d|d|d|d|d|d|d|d|d:=d
      ·obtain h91|h91:=lt_or_ge x2 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f4_1,f9,q]
        ·linarith only[f11_1,f20,h91]
       ·linarith only[f11,d,h91]
      ·obtain zg|zg:=lt_or_ge x2 2
       ·linarith only[f11_1,d,zg]
       ·obtain e|e|e:=e
        ·linarith only[f11,e,zg]
        ·obtain h93|h93:=lt_or_ge x2 3
         ·linarith only[f11_1,e,h93]
         ·linarith only[b,f10,f11,f13,kI,f19_1,c,h,f4_1,f6_1,f9,h93]
        ·linarith only[b,f10,f11,f13,e,f19_1,c,h,f4_1,f6_1,f9,zg]
      ·obtain h94|h94:=lt_or_ge x3 0
       ·linarith only[f31_1,h,d,h94]
       ·obtain h95|h95:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,q,h95]
        ·linarith only[f32,d,h95]
      ·obtain xh|xh:=lt_or_ge x1 3
       ·obtain h97|h97:=lt_or_ge x4 2
        ·linarith only[f32_1,d,h97]
        ·linarith only[b,f10,jW,kI,f19_1,c,f3,f32,f4_1,f6_1,f9,xh,h97]
       ·obtain xi|xi:=lt_or_ge x3 2
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,j,f31_1,g2,xh,xi]
         ·obtain v3|v3:=lt_or_ge x4 2
          ·linarith only[f32_1,d,v3]
          ·obtain e|e|e:=e
           ·obtain xj|xj:=lt_or_ge x2 2
            ·linarith only[b,f10,f11_1,jW,f20_1,c,f31_1,f32,f3_1,f6_1,f9,xj,xh,xi,v3]
            ·linarith only[f11,e,xj]
           ·linarith only[b,f10,f13,kI,e,f19_1,c,f32,f4_1,f6_1,f9,v3]
           ·linarith only[b,f10,f13,e,f19_1,c,f31_1,f32,f4_1,f6_1,f9,xi,v3]
        ·obtain wj|wj:=lt_or_ge x5 4
         ·linarith only[b,f10,f13,jW,f19_1,c,f31,f33_1,f3_1,f6,f9,wj,xh,xi]
         ·obtain wk|wk:=lt_or_ge x1 4
          ·obtain xk|xk:=lt_or_ge t 4
           ·linarith only[b,f10,f13,jW,f19_1,c,f33,f3_1,f6,f9,wj,xk,xh]
           ·linarith only[b,f10,jW,f19_1,c,f31,f3_1,f6_1,f9,g2_1,wk,xk,xi]
          ·obtain wl|wl:=lt_or_ge t 5
           ·obtain xl|xl:=lt_or_ge ρ (-1)
            ·linarith only[b,f10,f13,jW,f19,c,f3_1,f6,f9,wk,wl,xl]
            ·linarith only[b,f10,f13,jW,f19_1,f33,f3_1,f6,f9,wj,wk,wl,xl]
           ·obtain xm|xm:=lt_or_ge x1 5
            ·linarith only[b,f10,jW,kI,f19_1,c,f3_1,f6_1,f9,g2_1,wl,xm]
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f3_1,f4_1,f9,xm]
      ·obtain O|O:=lt_or_ge x3 0
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[f19,f20,j,f31_1,g2,O,q]
        ·obtain zh|zh:=lt_or_ge x5 0
         ·linarith only[f33_1,h,zh]
         ·obtain xn|xn:=lt_or_ge xC 1
          ·linarith only[kI,f20_1,j,f31_1,g2,O,xn,q]
          ·linarith only[b,f10,f20_1,j,f31_1,f3_1,h,f6_1,f9,d,O,xn,q]
       ·obtain xo|xo:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,xo,q]
        ·linarith only[b,f10,jW,c,j,f31,f32,f3_1,f6_1,f9,d,O,xo,q]
      ·obtain P|P:=lt_or_ge x1 2
       ·linarith only[f19_1,d,g2_1,P]
       ·obtain G|G:=lt_or_ge t 3
        ·obtain wm|wm:=lt_or_ge x6 1
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[f13,f19,f20,c,f33_1,g,f6,d,wm]
          ·obtain xp|xp:=lt_or_ge x2 2
           ·linarith only[f11_1,f13,f20_1,c,f33_1,g,f6,d,wm,xp]
           ·linarith only[b,f10,f11,f13,kI,f19_1,h,f6,f9,g1,P,G,xp]
         ·obtain xq|xq:=lt_or_ge x2 1
          ·linarith only[b,f10,f13,jW,f19_1,c,f3_1,f6,f9,gdv,P,G,xq]
          ·linarith only[b,f10,f11,f13,kI,f19_1,f33,f35,f3_1,f6,f9,P,G,wm,xq]
        ·obtain I|I:=lt_or_ge x1 3
         ·obtain xr|xr:=lt_or_ge x4 2
          ·linarith only[f32_1,G,xr]
          ·linarith only[b,f10,jW,kI,f19_1,c,f32,f3_1,f6_1,f9,g2_1,I,xr]
         ·obtain J|J:=lt_or_ge x3 2
          ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[f19,f20,j,f31_1,g2,I,J]
           ·obtain Q|Q:=lt_or_ge x4 2
            ·linarith only[f32_1,G,Q]
            ·obtain e|e|e:=e
             ·obtain xs|xs:=lt_or_ge x2 2
              ·linarith only[b,f10,f11_1,jW,f20_1,c,f31_1,f32,f3_1,f6_1,f9,I,J,Q,xs]
              ·linarith only[f11,e,xs]
             ·linarith only[b,f10,f13,kI,e,f19_1,c,f32,f4_1,f6_1,f9,Q]
             ·linarith only[b,f10,f13,e,f19_1,c,f31_1,f32,f4_1,f6_1,f9,J,Q]
          ·obtain wn|wn:=lt_or_ge x5 4
           ·linarith only[b,f10,f13,jW,f19_1,c,f31,f33_1,f3_1,f6,f9,I,J,wn]
           ·obtain wo|wo:=lt_or_ge x1 4
            ·obtain xt|xt:=lt_or_ge t 4
             ·linarith only[b,f10,f13,jW,f19_1,c,f33,f3_1,f6,f9,I,wn,xt]
             ·linarith only[b,f10,jW,f19_1,c,f31,f3_1,f6_1,f9,g2_1,J,wo,xt]
            ·obtain wp|wp:=lt_or_ge t 5
             ·obtain xu|xu:=lt_or_ge ρ (-1)
              ·linarith only[b,f10,f13,jW,f19,c,f3_1,f6,f9,wo,wp,xu]
              ·linarith only[b,f10,f13,jW,f19_1,f33,f3_1,f6,f9,wn,wo,wp,xu]
             ·obtain xv|xv:=lt_or_ge x1 5
              ·linarith only[b,f10,jW,kI,f19_1,c,f3_1,f6_1,f9,g2_1,wp,xv]
              ·linarith only[b,f10,f13,jW,kI,f19_1,c,f3_1,f4_1,f9,xv]
      ·obtain e|e|e:=e
       ·obtain xw|xw:=lt_or_ge x2 2
        ·obtain xx|xx:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,g2,xx,q]
         ·linarith only[b,f10,f11_1,f13,jW,f19_1,f32,f4_1,f6_1,f9,d,xw,xx]
        ·linarith only[f11,e,xw]
       ·linarith only[b,f10,f13,kI,e,f19_1,h,f4_1,f6_1,f9,d]
       ·linarith only[b,f10,f13,e,f19_1,f3_1,h,f4_1,f6_1,f9,d,q]
      ·obtain w|w:=lt_or_ge x3 2
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f4_1,f9,q]
        ·obtain wq|wq:=lt_or_ge x1 3
         ·obtain xy|xy:=lt_or_ge x4 2
          ·linarith only[f20,f20_1,c,f32_1,f6,d,xy]
          ·linarith only[b,f10,jW,kI,f19_1,c,f32,f4_1,f6_1,f9,g2_1,wq,xy]
         ·obtain xz|xz:=lt_or_ge t 4
          ·linarith only[f20_1,c,f31_1,f6,d,g2,w,wq,xz]
          ·obtain xA|xA:=lt_or_ge x5 3
           ·linarith only[b,f10,kI,f20_1,c,f33_1,f3_1,f6_1,f9,d,wq,xz,xA]
           ·obtain xB|xB:=lt_or_ge x6 2
            ·linarith only[g,xA,xB]
            ·linarith only[b,f10,kI,f19_1,c,f31_1,f33,f35,f4_1,f6_1,f9,d,w,xB]
       ·obtain xD|xD:=lt_or_ge x5 4
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f20,f20_1,c,f31,f4_1,f9,w]
         ·linarith only[b,f10,f13,jW,f19_1,f20,f31,f33_1,f4_1,f6,f9,w,xD]
        ·obtain wr|wr:=lt_or_ge x1 4
         ·obtain xE|xE:=lt_or_ge t 4
          ·linarith only[b,f10,f13,jW,f19_1,c,f33,f4_1,f6,f9,xD,xE]
          ·linarith only[b,f10,jW,f19_1,c,f3,f31,f4_1,f6_1,f9,w,wr,xE]
         ·obtain ws|ws:=lt_or_ge t 5
          ·obtain xF|xF:=lt_or_ge ρ (-1)
           ·linarith only[b,f10,f13,jW,f19,c,f3_1,f6,f9,wr,ws,xF]
           ·linarith only[b,f10,f13,jW,f19_1,f31,f3_1,f6,f9,w,wr,ws,xF]
          ·obtain xG|xG:=lt_or_ge x1 5
           ·linarith only[b,f10,jW,kI,f19_1,c,f3_1,f6_1,f9,g2_1,ws,xG]
           ·linarith only[b,f10,f13,jW,kI,f19_1,c,f3_1,f4_1,f9,xG]
      ·linarith only[f19,d]
      ·linarith only[f19_1,d]
   ·obtain g|g|g|g|g|g|g|g:=g
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain xH|xH:=lt_or_ge x6 0
      ·linarith only[f13,f19,j,f35_1,h,g,f6,f7,xH]
      ·obtain xI|xI:=lt_or_ge ρ 0
       ·linarith only[b,f10,f13,jW,f20_1,c,g,f4_1,f9,xI]
       ·linarith only[b,f10,f13,jW,f20_1,g,f5,f6_1,f9,g7,xH,xI]
     ·linarith only[f20,g]
    ·linarith only[f13,f19,g,f6,f7]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain xJ|xJ:=lt_or_ge ρ 0
      ·linarith only[b,f10,jW,f20_1,c,g,f4_1,f8,f9,xJ]
      ·linarith only[b,f10,f13,jW,f20,f20_1,f5,f7,f9,xJ]
     ·linarith only[f20,j,g,f7]
    ·linarith only[f19,j,g,f7,f8]
    ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f20_1,g,f6,f7,f8]
     ·linarith only[f13,f19_1,f20,g,f6,f7]
    ·linarith only[f13,f19,j,g,f6,f7,f8]
    ·obtain o|o:=lt_or_ge x1 1
     ·obtain zi|zi:=lt_or_ge x6 0
      ·linarith only[f35_1,g,zi]
      ·obtain R|R:=lt_or_ge t 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain xK|xK:=lt_or_ge ρ 0
         ·linarith only[f19,c,f6,f8,R,xK]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f33,g,f5,f6_1,f9,xK]
        ·obtain xL|xL:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,xL]
         ·linarith only[b,f10,f11,f13,kI,f19_1,f33,g,f5,f6,f9,R,xL]
       ·obtain xM|xM:=lt_or_ge x3 0
        ·linarith only[b,f10,kI,f19_1,j,f31_1,f33,g,f4_1,f6_1,f9,g2_1,o,xM]
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,jW,f20,f20_1,j,f3,f4_1,f6_1,f9,o,R]
         ·obtain xN|xN:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,xN]
          ·linarith only[b,f10,f11,kI,f19_1,f31,f4_1,f6_1,f9,g2_1,o,R,xM,xN]
     ·obtain d|d|d|d|d|d|d|d|d|d:=d
      ·obtain xO|xO:=lt_or_ge x2 1
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f4_1,f9,o]
        ·linarith only[f11_1,f20,xO]
       ·linarith only[f11,d,xO]
      ·obtain wt|wt:=lt_or_ge x2 2
       ·linarith only[f11_1,d,wt]
       ·obtain e|e|e:=e
        ·linarith only[f11,e,wt]
        ·obtain xP|xP:=lt_or_ge x2 3
         ·linarith only[f11_1,e,xP]
         ·linarith only[b,f10,f11,f13,kI,f19_1,c,f33,g,f4_1,f6_1,f9,xP]
        ·linarith only[b,f10,f11,f13,e,f19_1,c,f33,g,f4_1,f6_1,f9,wt]
      ·obtain zj|zj:=lt_or_ge x3 0
       ·linarith only[f31_1,f33,g,d,zj]
       ·obtain xQ|xQ:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,o,xQ]
        ·linarith only[f32,d,xQ]
      ·obtain S|S:=lt_or_ge x1 3
       ·obtain xR|xR:=lt_or_ge x4 2
        ·linarith only[f32_1,d,xR]
        ·linarith only[b,f10,jW,kI,f19_1,c,f3,f32,f4_1,f6_1,f9,S,xR]
       ·obtain x|x:=lt_or_ge x3 2
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,j,f31_1,g2,S,x]
         ·obtain T|T:=lt_or_ge x4 2
          ·linarith only[f32_1,d,T]
          ·obtain e|e|e:=e
           ·obtain xS|xS:=lt_or_ge x2 2
            ·linarith only[b,f10,f11_1,jW,f20_1,c,f31_1,f32,f3_1,f6_1,f9,S,x,T,xS]
            ·linarith only[f11,e,xS]
           ·linarith only[b,f10,f13,kI,e,f19_1,c,f32,f4_1,f6_1,f9,T]
           ·linarith only[b,f10,f13,e,f19_1,c,f31_1,f32,f4_1,f6_1,f9,x,T]
        ·obtain xT|xT:=lt_or_ge x6 2
         ·linarith only[f31,f35_1,h,d,x,xT]
         ·obtain wu|wu:=lt_or_ge x1 4
          ·obtain xU|xU:=lt_or_ge t 4
           ·linarith only[b,f10,f13,jW,f19_1,c,f33,f35,f3_1,f6,f9,S,xT,xU]
           ·linarith only[b,f10,jW,f19_1,c,f31,f3_1,f6_1,f9,g2_1,x,wu,xU]
          ·obtain xV|xV:=lt_or_ge t 5
           ·obtain xW|xW:=lt_or_ge ρ (-1)
            ·linarith only[b,f10,f13,jW,f19,c,f3_1,f6,f9,wu,xV,xW]
            ·linarith only[b,f10,f13,kI,f19_1,f31,f3_1,f4,f9,x,wu,xW]
           ·obtain xX|xX:=lt_or_ge x1 5
            ·linarith only[b,f10,jW,kI,f19_1,c,f3_1,f6_1,f9,g2_1,xV,xX]
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f3_1,f4_1,f9,xX]
      ·obtain U|U:=lt_or_ge x3 0
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[f19,f20,j,f31_1,g2,o,U]
        ·obtain xY|xY:=lt_or_ge x6 0
         ·linarith only[f35_1,g,xY]
         ·obtain xZ|xZ:=lt_or_ge xC 1
          ·linarith only[kI,f20_1,j,f31_1,g2,o,U,xZ]
          ·linarith only[b,f10,f20_1,j,f31_1,f33,f35,f3_1,f6_1,f9,d,o,U,xY,xZ]
       ·obtain x8|x8:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,o,x8]
        ·linarith only[b,f10,jW,c,j,f31,f32,f3_1,f6_1,f9,d,o,U,x8]
      ·obtain K|K:=lt_or_ge x1 2
       ·linarith only[f19_1,d,g2_1,K]
       ·obtain s|s:=lt_or_ge t 3
        ·obtain wv|wv:=lt_or_ge ρ 0
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f6,f9,K,s]
          ·linarith only[f20,f20_1,c,f6,s,wv]
         ·obtain x9|x9:=lt_or_ge x2 2
          ·obtain ww|ww:=lt_or_ge x3 1
           ·linarith only[f11_1,f31_1,d,wv,x9,ww]
           ·obtain zk|zk:=lt_or_ge x6 1
            ·linarith only[f13,f31,f35_1,h,f6,d,ww,zk]
            ·obtain ya|ya:=lt_or_ge τ 2
             ·linarith only[b,f10,f13,jW,f19_1,f3_1,f9,d,K,wv,ya]
             ·linarith only[b,f10,f13,jW,f19_1,f31,f3_1,f6,f9,K,s,ww,ya]
          ·linarith only[b,f10,f11,f13,kI,f19_1,f33,f3_1,g,f6,f9,K,s,x9]
        ·obtain V|V:=lt_or_ge x1 3
         ·obtain yb|yb:=lt_or_ge x4 2
          ·linarith only[f32_1,s,yb]
          ·linarith only[b,f10,jW,kI,f19_1,c,f32,f3_1,f6_1,f9,g2_1,V,yb]
         ·obtain z|z:=lt_or_ge x3 2
          ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[f19,f20,j,f31_1,g2,V,z]
           ·obtain W|W:=lt_or_ge x4 2
            ·linarith only[f32_1,s,W]
            ·obtain e|e|e:=e
             ·obtain yc|yc:=lt_or_ge x2 2
              ·linarith only[b,f10,f11_1,jW,f20_1,c,f31_1,f32,f3_1,f6_1,f9,V,z,W,yc]
              ·linarith only[f11,e,yc]
             ·linarith only[b,f10,f13,kI,e,f19_1,c,f32,f4_1,f6_1,f9,W]
             ·linarith only[b,f10,f13,e,f19_1,c,f31_1,f32,f4_1,f6_1,f9,z,W]
          ·obtain yd|yd:=lt_or_ge x6 2
           ·linarith only[f31,f35_1,h,s,z,yd]
           ·obtain wx|wx:=lt_or_ge x1 4
            ·obtain ye|ye:=lt_or_ge t 4
             ·linarith only[b,f10,f13,jW,f19_1,c,f33,f35,f3_1,f6,f9,V,yd,ye]
             ·linarith only[b,f10,jW,f19_1,c,f31,f3_1,f6_1,f9,g2_1,z,wx,ye]
            ·obtain yf|yf:=lt_or_ge t 5
             ·obtain yg|yg:=lt_or_ge ρ (-1)
              ·linarith only[b,f10,f13,jW,f19,c,f3_1,f6,f9,wx,yf,yg]
              ·linarith only[b,f10,f13,kI,f19_1,f31,f3_1,f4,f9,z,wx,yg]
             ·obtain yh|yh:=lt_or_ge x1 5
              ·linarith only[b,f10,jW,kI,f19_1,c,f3_1,f6_1,f9,g2_1,yf,yh]
              ·linarith only[b,f10,f13,jW,kI,f19_1,c,f3_1,f4_1,f9,yh]
      ·obtain e|e|e:=e
       ·obtain yi|yi:=lt_or_ge x2 2
        ·obtain yj|yj:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,g2,o,yj]
         ·linarith only[b,f10,f11_1,f13,jW,f19_1,f32,f4_1,f6_1,f9,d,yi,yj]
        ·linarith only[f11,e,yi]
       ·linarith only[b,f10,f13,kI,e,f19_1,f33,g,f4_1,f6_1,f9,d]
       ·linarith only[b,f10,f13,e,f19_1,f33,f3_1,g,f4_1,f6_1,f9,d,o]
      ·obtain A|A:=lt_or_ge x3 2
       ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[b,f10,f13,jW,f20,f20_1,c,f4_1,f9,d]
        ·obtain wy|wy:=lt_or_ge x1 3
         ·obtain yk|yk:=lt_or_ge x4 2
          ·linarith only[f20,f20_1,c,f32_1,f6,d,yk]
          ·linarith only[b,f10,jW,kI,f19_1,c,f32,f4_1,f6_1,f9,g2_1,wy,yk]
         ·obtain yl|yl:=lt_or_ge t 4
          ·linarith only[f20_1,c,f31_1,f6,d,g2,A,wy,yl]
          ·obtain ym|ym:=lt_or_ge xC 1
           ·linarith only[b,f10,kI,f20_1,c,f31_1,f3_1,f6_1,f9,A,wy,yl,ym]
           ·linarith only[b,f10,kI,f20_1,c,f31_1,f4_1,f9,d,A,ym]
       ·obtain yn|yn:=lt_or_ge x6 2
        ·linarith only[b,f10,f13,jW,f19_1,f31,f35_1,h,f4_1,f6,f9,g8,gC,A,yn]
        ·obtain wz|wz:=lt_or_ge x1 4
         ·obtain yo|yo:=lt_or_ge t 4
          ·linarith only[b,f10,f13,jW,f19_1,c,f33,f35,f4_1,f6,f9,yn,yo]
          ·linarith only[b,f10,jW,f19_1,c,f3,f31,f4_1,f6_1,f9,A,wz,yo]
         ·obtain wA|wA:=lt_or_ge t 5
          ·obtain yp|yp:=lt_or_ge ρ (-1)
           ·linarith only[b,f10,f13,jW,f19,c,f3_1,f6,f9,wz,wA,yp]
           ·linarith only[b,f10,f13,jW,f19_1,f31,f3_1,f6,f9,A,wz,wA,yp]
          ·obtain yq|yq:=lt_or_ge x1 5
           ·linarith only[b,f10,jW,kI,f19_1,c,f3_1,f6_1,f9,g2_1,wA,yq]
           ·linarith only[b,f10,f13,jW,kI,f19_1,c,f3_1,f4_1,f9,yq]
      ·linarith only[f19,d]
      ·linarith only[f19_1,d]
    ·obtain l|l:=lt_or_ge t 1
     ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·obtain yr|yr:=lt_or_ge ρ 0
       ·linarith only[f19,c,f6,f8,l,yr]
       ·linarith only[b,f10,f13,jW,f20,f20_1,f4,f5,f9,yr]
      ·obtain wB|wB:=lt_or_ge ρ 1
       ·linarith only[f13,f20,f20_1,j,f6,l,wB]
       ·obtain e|e|e:=e
        ·obtain ys|ys:=lt_or_ge x2 2
         ·obtain yt|yt:=lt_or_ge x6 0
          ·linarith only[f11_1,f13,f20_1,h,g,f6,f7,wB,ys,yt]
          ·obtain yu|yu:=lt_or_ge x2 1
           ·linarith only[f11_1,f20,yu]
           ·linarith only[b,f10,f13,jW,f19_1,f33,f35,f5,f6,f9,g3,l,yt,yu]
         ·linarith only[f11,e,ys]
        ·obtain yv|yv:=lt_or_ge x2 3
         ·linarith only[f11_1,e,yv]
         ·obtain yw|yw:=lt_or_ge x3 (-4)
          ·obtain wC|wC:=lt_or_ge x6 (-2)
           ·obtain wh|wh|wh:=wh
            ·linarith only[f13,wh,f20_1,j,h,g,f6,f7,wC]
            ·linarith only[b,f10,f13,kI,wh,f20_1,j,f5,f6,f9,l]
            ·linarith only[b,f10,f13,wh,f20_1,j,h,g,f5,f6,f9,l,wC]
           ·linarith only[f31_1,g7,l,yw,wC]
          ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f5,f6,f9,l,yv,yw]
        ·linarith only[b,f10,f13,e,f19_1,j,f5,f6,f9,l,wB]
     ·obtain p|p:=lt_or_ge x1 1
      ·obtain yx|yx:=lt_or_ge x4 1
       ·linarith only[f32_1,l,yx]
       ·linarith only[b,f10,jW,kI,f19_1,j,f3,f32,f4_1,f6_1,f9,p,yx]
      ·obtain d|d|d|d|d|d|d|d|d|d:=d
       ·obtain yy|yy:=lt_or_ge x2 1
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f4_1,f9,p]
         ·linarith only[f11_1,f20,yy]
        ·linarith only[f11,d,yy]
       ·obtain wD|wD:=lt_or_ge x2 2
        ·linarith only[f11_1,d,wD]
        ·obtain e|e|e:=e
         ·linarith only[f11,e,wD]
         ·obtain F|F:=lt_or_ge x2 3
          ·linarith only[f11_1,e,F]
          ·obtain yz|yz:=lt_or_ge t 2
           ·obtain yA|yA:=lt_or_ge x4 1
            ·linarith only[f32_1,l,yA]
            ·linarith only[f32,yz,yA]
           ·obtain yB|yB:=lt_or_ge x1 2
            ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,F,yz,yB]
            ·obtain yC|yC:=lt_or_ge x3 (-2)
             ·linarith only[b,f10,f11,f13,kI,c,f31_1,f3_1,f4_1,f9,F,yB,yC]
             ·linarith only[b,f10,f11,f13,kI,f19_1,c,f31,f4_1,f9,F,yC]
         ·linarith only[b,f10,f11,f13,e,f19_1,c,f3_1,f4_1,f9,p,wD]
       ·obtain zl|zl:=lt_or_ge x3 0
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,j,f31_1,g2,p,zl]
         ·obtain yE|yE:=lt_or_ge x4 1
          ·linarith only[f32_1,l,yE]
          ·linarith only[f32,d,yE]
        ·obtain yF|yF:=lt_or_ge x4 1
         ·linarith only[f32_1,l,yF]
         ·linarith only[f32,d,yF]
       ·obtain wa|wa:=lt_or_ge x1 3
        ·obtain yG|yG:=lt_or_ge x4 2
         ·linarith only[f32_1,d,yG]
         ·linarith only[b,f10,jW,kI,f19_1,c,f3,f32,f4_1,f6_1,f9,wa,yG]
        ·obtain B|B:=lt_or_ge x3 2
         ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[f19,f20,j,f31_1,g2,wa,B]
          ·obtain wb|wb:=lt_or_ge x4 2
           ·linarith only[f32_1,d,wb]
           ·obtain e|e|e:=e
            ·obtain yH|yH:=lt_or_ge x2 2
             ·linarith only[b,f10,f11_1,jW,f20_1,c,f31_1,f32,f3_1,f6_1,f9,wa,B,wb,yH]
             ·linarith only[f11,e,yH]
            ·linarith only[b,f10,f13,kI,e,f19_1,c,f32,f4_1,f6_1,f9,wb]
            ·linarith only[b,f10,f13,e,f19_1,c,f31_1,f32,f4_1,f6_1,f9,B,wb]
         ·obtain wE|wE:=lt_or_ge x1 4
          ·obtain yI|yI:=lt_or_ge t 4
           ·linarith only[b,f10,f13,jW,f19_1,c,f31,f3_1,f6,f9,wa,B,yI]
           ·linarith only[b,f10,jW,f19_1,c,f31,f3_1,f6_1,f9,g2_1,B,wE,yI]
          ·obtain yJ|yJ:=lt_or_ge t 5
           ·obtain yK|yK:=lt_or_ge ρ (-1)
            ·linarith only[b,f10,f13,jW,f19,c,f3_1,f6,f9,wE,yJ,yK]
            ·linarith only[b,f10,f13,kI,f19_1,f31,f3_1,f4,f9,B,wE,yK]
           ·obtain yL|yL:=lt_or_ge x1 5
            ·linarith only[b,f10,jW,kI,f19_1,c,f3_1,f6_1,f9,g2_1,yJ,yL]
            ·linarith only[b,f10,f13,jW,kI,f19_1,c,f3_1,f4_1,f9,yL]
       ·obtain wc|wc:=lt_or_ge x3 0
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,j,f31_1,g2,p,wc]
         ·obtain yM|yM:=lt_or_ge x4 1
          ·linarith only[f32_1,l,yM]
          ·obtain zm|zm:=lt_or_ge xC 1
           ·linarith only[kI,f20_1,j,f31_1,g2,p,wc,zm]
           ·obtain yN|yN:=lt_or_ge x2 2
            ·linarith only[f11_1,f20_1,j,f31_1,g2,p,wc,yN]
            ·linarith only[b,f10,f11,kI,f20_1,j,f32,f3_1,f6_1,f9,d,p,yM,yN]
        ·obtain yO|yO:=lt_or_ge x4 1
         ·linarith only[f32_1,l,yO]
         ·linarith only[b,f10,jW,c,j,f31,f32,f3_1,f6_1,f9,d,p,wc,yO]
       ·obtain C|C:=lt_or_ge x1 2
        ·linarith only[f19_1,d,g2_1,C]
        ·obtain u|u:=lt_or_ge t 3
         ·obtain wF|wF:=lt_or_ge ρ 0
          ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f6,f9,C,u]
           ·linarith only[f20,f20_1,c,f6,u,wF]
          ·obtain wG|wG:=lt_or_ge x2 2
           ·obtain yP|yP:=lt_or_ge x3 1
            ·linarith only[f11_1,f31_1,d,wF,wG,yP]
            ·obtain yQ|yQ:=lt_or_ge τ 2
             ·linarith only[b,f10,f13,jW,f19_1,f3_1,f9,d,C,wF,yQ]
             ·linarith only[b,f10,f13,jW,f19_1,f31,f3_1,f6,f9,C,u,yP,yQ]
           ·obtain e|e|e:=e
            ·linarith only[f11,e,wG]
            ·obtain yR|yR:=lt_or_ge x2 3
             ·linarith only[f11_1,e,yR]
             ·linarith only[b,f10,f11,f13,kI,c,f3_1,f4,f6,f9,C,u,yR]
            ·linarith only[b,f10,f11,f13,e,f19_1,c,f3_1,f6,f9,C,u,wG]
         ·obtain wd|wd:=lt_or_ge x1 3
          ·obtain yS|yS:=lt_or_ge x4 2
           ·linarith only[f32_1,u,yS]
           ·linarith only[b,f10,jW,kI,f19_1,c,f32,f3_1,f6_1,f9,g2_1,wd,yS]
          ·obtain D|D:=lt_or_ge x3 2
           ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
            ·linarith only[f19,f20,j,f31_1,g2,wd,D]
            ·obtain we|we:=lt_or_ge x4 2
             ·linarith only[f32_1,u,we]
             ·obtain e|e|e:=e
              ·obtain yT|yT:=lt_or_ge x2 2
               ·linarith only[b,f10,f11_1,jW,f20_1,c,f31_1,f32,f3_1,f6_1,f9,wd,D,we,yT]
               ·linarith only[f11,e,yT]
              ·linarith only[b,f10,f13,kI,e,f19_1,c,f32,f4_1,f6_1,f9,we]
              ·linarith only[b,f10,f13,e,f19_1,c,f31_1,f32,f4_1,f6_1,f9,D,we]
           ·obtain wH|wH:=lt_or_ge x1 4
            ·obtain yU|yU:=lt_or_ge t 4
             ·linarith only[b,f10,f13,jW,f19_1,c,f31,f3_1,f6,f9,wd,D,yU]
             ·linarith only[b,f10,jW,f19_1,c,f31,f3_1,f6_1,f9,g2_1,D,wH,yU]
            ·obtain yV|yV:=lt_or_ge t 5
             ·obtain yW|yW:=lt_or_ge ρ (-1)
              ·linarith only[b,f10,f13,jW,f19,c,f3_1,f6,f9,wH,yV,yW]
              ·linarith only[b,f10,f13,kI,f19_1,f31,f3_1,f4,f9,D,wH,yW]
             ·obtain yX|yX:=lt_or_ge x1 5
              ·linarith only[b,f10,jW,kI,f19_1,c,f3_1,f6_1,f9,g2_1,yV,yX]
              ·linarith only[b,f10,f13,jW,kI,f19_1,c,f3_1,f4_1,f9,yX]
       ·obtain e|e|e:=e
        ·obtain yY|yY:=lt_or_ge x2 2
         ·obtain yZ|yZ:=lt_or_ge x4 1
          ·linarith only[f32_1,l,yZ]
          ·linarith only[b,f10,f11_1,f13,jW,f19_1,f32,f4_1,f6_1,f9,d,yY,yZ]
         ·linarith only[f11,e,yY]
        ·obtain wf|wf:=lt_or_ge x2 3
         ·linarith only[f11_1,e,wf]
         ·obtain y0|y0:=lt_or_ge t 2
          ·obtain y1|y1:=lt_or_ge x4 1
           ·linarith only[f32_1,l,y1]
           ·linarith only[f32,y0,y1]
          ·obtain y2|y2:=lt_or_ge x1 2
           ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,wf,y0,y2]
           ·obtain y3|y3:=lt_or_ge x3 (-2)
            ·linarith only[b,f10,f11,f13,kI,c,f31_1,f3_1,f9,d,wf,y2,y3]
            ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f4_1,f9,d,wf,y3]
        ·linarith only[b,f10,f13,e,f19_1,c,f3_1,f4,f9,d,p]
       ·obtain E|E:=lt_or_ge x3 2
        ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[b,f10,f13,jW,f20,f20_1,c,f3_1,f4_1,f9,p]
         ·obtain wI|wI:=lt_or_ge x1 3
          ·obtain y4|y4:=lt_or_ge x4 2
           ·linarith only[f20,f20_1,c,f32_1,f6,d,y4]
           ·linarith only[b,f10,jW,kI,f19_1,c,f32,f4_1,f6_1,f9,g2_1,wI,y4]
          ·obtain zn|zn:=lt_or_ge t 4
           ·linarith only[f20_1,c,f31_1,f6,d,g2,E,wI,zn]
           ·obtain y5|y5:=lt_or_ge x6 2
            ·linarith only[b,f10,kI,f20_1,c,f3_1,h,g,f6,f9,d,g2,wI,y5]
            ·linarith only[b,f10,kI,f19_1,c,f31_1,f33,f35,f4_1,f6_1,f9,d,E,y5]
        ·obtain wJ|wJ:=lt_or_ge x1 4
         ·obtain y6|y6:=lt_or_ge t 4
          ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[b,f10,f13,jW,f20,f20_1,c,f31,f4_1,f9,E]
           ·linarith only[b,f10,f13,jW,f19_1,f20,f31,f4_1,f6,f9,E,y6]
          ·linarith only[b,f10,jW,f19_1,c,f3,f31,f4_1,f6_1,f9,E,wJ,y6]
         ·obtain wK|wK:=lt_or_ge t 5
          ·obtain y7|y7:=lt_or_ge ρ (-1)
           ·linarith only[b,f10,f13,jW,f19,c,f3_1,f6,f9,wJ,wK,y7]
           ·linarith only[b,f10,f13,jW,f19_1,f31,f3_1,f6,f9,E,wJ,wK,y7]
          ·obtain y8|y8:=lt_or_ge x1 5
           ·linarith only[b,f10,jW,kI,f19_1,c,f3_1,f6_1,f9,g2_1,wK,y8]
           ·linarith only[b,f10,f13,jW,kI,f19_1,c,f3_1,f4_1,f9,y8]
       ·linarith only[f19,d]
       ·linarith only[f19_1,d]
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain wL|wL:=lt_or_ge x5 0
    ·linarith only[f13,f19,f20,j,f33_1,f6,f7,wL]
    ·obtain zo|zo:=lt_or_ge x6 0
     ·linarith only[f35_1,wL,zo]
     ·obtain wM|wM:=lt_or_ge x1 1
      ·obtain y9|y9:=lt_or_ge ρ 0
       ·linarith only[j,f8,g2_1,wM,y9]
       ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f5,f6_1,f9,wL,y9]
      ·obtain ua|ua:=lt_or_ge x4 1
       ·linarith only[f13,f19,f32_1,f6,g2,wM,ua]
       ·obtain v|v:=v
        ·linarith only[f20,v]
        ·obtain ub|ub:=lt_or_ge x6 1
         ·linarith only[f19,f20,c,f32,f6_1,g2,g7_1,wM,ua,ub]
         ·obtain wN|wN:=lt_or_ge x3 2
          ·linarith only[b,f10,jW,f19,f20,c,f31_1,f4_1,f6_1,f9,g7,ub,wN]
          ·obtain uc|uc:=lt_or_ge x4 2
           ·linarith only[b,f10,f114_1,f13,jW,f20_1,f31,f4_1,f6,f8,f9,wN,uc]
           ·obtain ud|ud:=lt_or_ge x6 2
            ·linarith only[f31,f32,g7_1,wN,uc,ud]
            ·obtain ue|ue:=lt_or_ge x3 3
             ·linarith only[b,f10,jW,f19,f20,c,f31_1,f33,f35,f4_1,f6_1,f9,ud,ue]
             ·obtain uf|uf:=lt_or_ge x1 5
              ·linarith only[b,f10,f13,jW,f20_1,f3,f31,f4_1,f8,f9,ue,uf]
              ·obtain ug|ug:=lt_or_ge x4 3
               ·linarith only[f13,f19,f32_1,f6,g2,uf,ug]
               ·obtain uh|uh:=lt_or_ge x5 7
                ·linarith only[b,f10,jW,f19,f20,c,f32,f33_1,f4_1,f6_1,f9,ug,uh]
                ·obtain ui|ui:=lt_or_ge ρ (-5)
                 ·linarith only[b,f10,f13,jW,f20,f20_1,v,f4_1,f9,ui]
                 ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f4_1,f6_1,f9,uh,ui]
   ·obtain g|g|g|g|g|g|g|g:=g
    ·linarith only[f20,g]
    ·linarith only[f13,f20_1,g,f6,f7]
    ·linarith only[f13,f20,c,g,f7]
    ·linarith only[f13,f20,f20_1,c,g,f7]
    ·linarith only[f13,f19_1,f20,g,f6,f7]
    ·linarith only[f13,f20,f20_1,c,g,f6,f7]
    ·obtain k|k:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,k]
     ·obtain zp|zp:=lt_or_ge x6 0
      ·linarith only[f35_1,g,zp]
      ·obtain L|L:=lt_or_ge t 1
       ·linarith only[b,f10,f11,f13,kI,f19_1,f33,g,f5,f6,f9,k,L]
       ·obtain wO|wO:=lt_or_ge x1 1
        ·linarith only[b,f10,f11,kI,f19_1,c,f4_1,f6_1,f9,g2_1,k,L,wO]
        ·obtain d|d|d|d|d|d|d|d|d|d:=d
         ·linarith only[f11,d,k]
         ·linarith only[b,f10,f13,kI,f19_1,c,f3_1,f4_1,f9,d,wO]
         ·obtain uj|uj:=lt_or_ge x4 1
          ·linarith only[f32_1,L,uj]
          ·linarith only[f32,d,uj]
         ·obtain zq|zq:=lt_or_ge x1 3
          ·linarith only[b,f10,f11,kI,f19_1,c,f4_1,f6_1,f9,d,g2_1,k,zq]
          ·obtain wP|wP:=lt_or_ge t 4
           ·obtain uk|uk:=lt_or_ge x4 2
            ·linarith only[f32_1,d,uk]
            ·linarith only[f32,wP,uk]
           ·obtain wQ|wQ:=lt_or_ge x1 4
            ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,wP,wQ]
            ·obtain ul|ul:=lt_or_ge t 5
             ·obtain um|um:=lt_or_ge x5 4
              ·linarith only[b,f10,f13,kI,f20_1,c,f33_1,f3_1,f4,f9,wP,wQ,um]
              ·linarith only[b,f10,f11,f111,f13,kI,f19_1,f33,f3_1,f9,k,wQ,ul,um]
             ·obtain un|un:=lt_or_ge x1 5
              ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,ul,un]
              ·obtain uo|uo:=lt_or_ge t 6
               ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,k,un,uo]
               ·obtain up|up:=lt_or_ge x1 6
                ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,uo,up]
                ·obtain uq|uq:=lt_or_ge t 7
                 ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,k,up,uq]
                 ·obtain ur|ur:=lt_or_ge x1 7
                  ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,uq,ur]
                  ·obtain us|us:=lt_or_ge t 8
                   ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,k,ur,us]
                   ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,k,us]
         ·obtain ut|ut:=lt_or_ge x4 1
          ·linarith only[f32_1,L,ut]
          ·linarith only[b,f10,f11,kI,f20_1,c,f32,f3_1,f6_1,f9,d,k,wO,ut]
         ·obtain wR|wR:=lt_or_ge x1 2
          ·linarith only[f19_1,d,g2_1,wR]
          ·obtain wS|wS:=lt_or_ge t 3
           ·obtain uu|uu:=lt_or_ge x3 1
            ·linarith only[b,f10,f13,kI,f20_1,c,f31_1,f9,d,g1,wR,uu]
            ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f6,f9,g1,k,wR,wS,uu]
           ·obtain zr|zr:=lt_or_ge x1 3
            ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,wS,zr]
            ·obtain wT|wT:=lt_or_ge t 4
             ·obtain uv|uv:=lt_or_ge x4 2
              ·linarith only[f32_1,wS,uv]
              ·linarith only[f32,wT,uv]
             ·obtain wU|wU:=lt_or_ge x1 4
              ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,wT,wU]
              ·obtain uw|uw:=lt_or_ge t 5
               ·obtain ux|ux:=lt_or_ge x5 4
                ·linarith only[b,f10,f13,kI,f20_1,c,f33_1,f3_1,f4,f9,wT,wU,ux]
                ·linarith only[b,f10,f11,f111,f13,kI,f19_1,f33,f3_1,f9,k,wU,uw,ux]
               ·obtain uy|uy:=lt_or_ge x1 5
                ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,uw,uy]
                ·obtain uz|uz:=lt_or_ge t 6
                 ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,k,uy,uz]
                 ·obtain uA|uA:=lt_or_ge x1 6
                  ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,uz,uA]
                  ·obtain uB|uB:=lt_or_ge t 7
                   ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,k,uA,uB]
                   ·obtain uC|uC:=lt_or_ge x1 7
                    ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,uB,uC]
                    ·obtain uD|uD:=lt_or_ge t 8
                     ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,k,uC,uD]
                     ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,k,uD]
         ·obtain uE|uE:=lt_or_ge x4 1
          ·linarith only[f32_1,L,uE]
          ·linarith only[b,f10,f13,kI,f19_1,c,f32,f4_1,f6_1,f9,d,uE]
         ·obtain wV|wV:=lt_or_ge x1 4
          ·linarith only[f11,f13,c,d,g2_1,k,wV]
          ·obtain uF|uF:=lt_or_ge t 5
           ·obtain uG|uG:=lt_or_ge x5 4
            ·linarith only[f13,f20_1,c,f33_1,f6,d,g2,wV,uG]
            ·linarith only[b,f10,f111,f13,jW,f19_1,f33,f9,g1,g3,k,wV,uF,uG]
           ·obtain uH|uH:=lt_or_ge x1 5
            ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,uF,uH]
            ·obtain uI|uI:=lt_or_ge t 6
             ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,k,uH,uI]
             ·obtain uJ|uJ:=lt_or_ge x1 6
              ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,uI,uJ]
              ·obtain uK|uK:=lt_or_ge t 7
               ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,k,uJ,uK]
               ·obtain uL|uL:=lt_or_ge x1 7
                ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,k,uK,uL]
                ·obtain uM|uM:=lt_or_ge t 8
                 ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,k,uL,uM]
                 ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,k,uM]
         ·linarith only[f20_1,d]
         ·linarith only[f19_1,d]
    ·obtain f|f:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,f]
     ·obtain h|h|h|h|h|h|h|h:=h
      ·linarith only[f20,h]
      ·linarith only[f13,f20_1,h,f6,f7]
      ·linarith only[f13,f20,c,h,f7]
      ·linarith only[f13,f20,f20_1,c,h,f7]
      ·linarith only[f13,f19_1,f20,h,f6,f7]
      ·linarith only[f13,f20,f20_1,c,h,f6,f7]
      ·obtain zs|zs:=lt_or_ge x5 0
       ·linarith only[f33_1,h,zs]
       ·obtain M|M:=lt_or_ge t 1
        ·linarith only[b,f10,f11,f13,kI,f19_1,h,f5,f6,f9,f,M]
        ·obtain wW|wW:=lt_or_ge x1 1
         ·linarith only[b,f10,f11,kI,f19_1,c,f3,f4_1,f6_1,f9,f,M,wW]
         ·obtain d|d|d|d|d|d|d|d|d|d:=d
          ·linarith only[f11,d,f]
          ·linarith only[b,f10,f13,kI,f19_1,c,f3_1,f4_1,f9,d,wW]
          ·obtain uN|uN:=lt_or_ge x4 1
           ·linarith only[f32_1,M,uN]
           ·linarith only[f32,d,uN]
          ·obtain zt|zt:=lt_or_ge x1 3
           ·linarith only[b,f10,f11,kI,f19_1,c,f4_1,f6_1,f9,d,g2_1,f,zt]
           ·obtain wX|wX:=lt_or_ge t 4
            ·obtain uO|uO:=lt_or_ge x4 2
             ·linarith only[f32_1,d,uO]
             ·linarith only[f32,wX,uO]
            ·obtain wY|wY:=lt_or_ge x1 4
             ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,wX,wY]
             ·obtain uP|uP:=lt_or_ge t 5
              ·obtain uQ|uQ:=lt_or_ge x5 4
               ·linarith only[b,f10,f13,kI,f20_1,c,f33_1,f3_1,f4,f9,wX,wY,uQ]
               ·linarith only[b,f10,f11,f111,f13,kI,f19_1,f33,f3_1,f9,f,wY,uP,uQ]
              ·obtain uR|uR:=lt_or_ge x1 5
               ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,uP,uR]
               ·obtain uS|uS:=lt_or_ge t 6
                ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,uR,uS]
                ·obtain uT|uT:=lt_or_ge x1 6
                 ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,uS,uT]
                 ·obtain uU|uU:=lt_or_ge t 7
                  ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,uT,uU]
                  ·obtain uV|uV:=lt_or_ge x1 7
                   ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,uU,uV]
                   ·obtain uW|uW:=lt_or_ge t 8
                    ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,uV,uW]
                    ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,f,uW]
          ·obtain uX|uX:=lt_or_ge x4 1
           ·linarith only[f32_1,M,uX]
           ·linarith only[b,f10,f11,kI,f20_1,c,f32,f3_1,f6_1,f9,d,f,wW,uX]
          ·obtain wZ|wZ:=lt_or_ge x1 2
           ·linarith only[f19_1,d,g2_1,wZ]
           ·obtain w0|w0:=lt_or_ge t 3
            ·obtain uY|uY:=lt_or_ge x6 1
             ·linarith only[b,f10,f13,kI,f20_1,c,f33_1,g,f6,f9,d,g1,wZ,uY]
             ·linarith only[b,f10,f11,f13,kI,f19_1,f33,f35,f6,f9,g1,f,wZ,w0,uY]
            ·obtain zu|zu:=lt_or_ge x1 3
             ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,w0,zu]
             ·obtain w1|w1:=lt_or_ge t 4
              ·obtain u0|u0:=lt_or_ge x4 2
               ·linarith only[f32_1,w0,u0]
               ·linarith only[f32,w1,u0]
              ·obtain w2|w2:=lt_or_ge x1 4
               ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,w1,w2]
               ·obtain u1|u1:=lt_or_ge t 5
                ·obtain u2|u2:=lt_or_ge x5 4
                 ·linarith only[b,f10,f13,kI,f20_1,c,f33_1,f3_1,f4,f9,w1,w2,u2]
                 ·linarith only[b,f10,f11,f111,f13,kI,f19_1,f33,f3_1,f9,f,w2,u1,u2]
                ·obtain u3|u3:=lt_or_ge x1 5
                 ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,u1,u3]
                 ·obtain u4|u4:=lt_or_ge t 6
                  ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,u3,u4]
                  ·obtain u5|u5:=lt_or_ge x1 6
                   ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,u4,u5]
                   ·obtain u6|u6:=lt_or_ge t 7
                    ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,u5,u6]
                    ·obtain u7|u7:=lt_or_ge x1 7
                     ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,u6,u7]
                     ·obtain u8|u8:=lt_or_ge t 8
                      ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,u7,u8]
                      ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,f,u8]
          ·obtain u9|u9:=lt_or_ge x4 1
           ·linarith only[f32_1,M,u9]
           ·linarith only[b,f10,f13,kI,f19_1,c,f32,f4_1,f6_1,f9,d,u9]
          ·obtain w3|w3:=lt_or_ge x6 2
           ·linarith only[f11,f13,f20_1,c,f33_1,g,f6,d,f,w3]
           ·obtain va|va:=lt_or_ge x1 4
            ·linarith only[f11,f19_1,c,f6_1,d,g2_1,g7,f,w3,va]
            ·obtain vb|vb:=lt_or_ge t 5
             ·linarith only[b,f10,f111,f13,jW,f19_1,f9,g1,g3,g7,f,w3,va,vb]
             ·obtain vc|vc:=lt_or_ge x1 5
              ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,vb,vc]
              ·obtain vd|vd:=lt_or_ge t 6
               ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,vc,vd]
               ·obtain ve|ve:=lt_or_ge x1 6
                ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,vd,ve]
                ·obtain vf|vf:=lt_or_ge t 7
                 ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,ve,vf]
                 ·obtain vh|vh:=lt_or_ge x1 7
                  ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,vf,vh]
                  ·obtain vi|vi:=lt_or_ge t 8
                   ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,vh,vi]
                   ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,f,vi]
          ·linarith only[f20_1,d]
          ·linarith only[f19_1,d]
      ·obtain N|N:=lt_or_ge t 1
       ·obtain vj|vj:=lt_or_ge x3 0
        ·linarith only[b,f10,f13,kI,f20_1,c,f31_1,f5,f7,f9,vj]
        ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f5,f6,f9,f,N,vj]
       ·obtain w4|w4:=lt_or_ge x1 1
        ·linarith only[b,f10,f11,kI,f19_1,c,f4_1,f6_1,f9,g2_1,f,N,w4]
        ·obtain d|d|d|d|d|d|d|d|d|d:=d
         ·linarith only[f11,d,f]
         ·linarith only[b,f10,f13,kI,f19_1,c,f3_1,f4_1,f9,d,w4]
         ·obtain vk|vk:=lt_or_ge x4 1
          ·linarith only[f32_1,N,vk]
          ·linarith only[f32,d,vk]
         ·obtain zv|zv:=lt_or_ge x1 3
          ·linarith only[b,f10,f11,kI,f19_1,c,f4_1,f6_1,f9,d,g2_1,f,zv]
          ·obtain vl|vl:=lt_or_ge t 4
           ·obtain vm|vm:=lt_or_ge x4 2
            ·linarith only[f32_1,d,vm]
            ·linarith only[f32,vl,vm]
           ·obtain w5|w5:=lt_or_ge x1 4
            ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,vl,w5]
            ·obtain vn|vn:=lt_or_ge t 5
             ·obtain vo|vo:=lt_or_ge ρ (-1)
              ·linarith only[f11,f13,f20_1,c,f6,f,vn,vo]
              ·obtain vp|vp:=lt_or_ge x3 2
               ·linarith only[b,f10,f13,kI,f20_1,c,f31_1,f3_1,f4,f9,w5,vp]
               ·linarith only[b,f10,f13,kI,f19_1,f31,f3_1,f4,f9,w5,vo,vp]
             ·obtain vq|vq:=lt_or_ge x1 5
              ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,vn,vq]
              ·obtain vr|vr:=lt_or_ge t 6
               ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,vq,vr]
               ·obtain vs|vs:=lt_or_ge x1 6
                ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,vr,vs]
                ·obtain vt|vt:=lt_or_ge t 7
                 ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,vs,vt]
                 ·obtain vu|vu:=lt_or_ge x1 7
                  ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,vt,vu]
                  ·obtain vv|vv:=lt_or_ge t 8
                   ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,vu,vv]
                   ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,f,vv]
         ·obtain vw|vw:=lt_or_ge x4 1
          ·linarith only[f32_1,N,vw]
          ·linarith only[b,f10,f11,kI,f20_1,c,f32,f3_1,f6_1,f9,d,f,w4,vw]
         ·obtain w6|w6:=lt_or_ge x1 2
          ·linarith only[f19_1,d,g2_1,w6]
          ·obtain w7|w7:=lt_or_ge t 3
           ·obtain vx|vx:=lt_or_ge x3 1
            ·linarith only[b,f10,f13,kI,f20_1,c,f31_1,f9,d,g1,w6,vx]
            ·linarith only[b,f10,f11,f13,kI,f19_1,f31,f6,f9,g1,f,w6,w7,vx]
           ·obtain zw|zw:=lt_or_ge x1 3
            ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,w7,zw]
            ·obtain vy|vy:=lt_or_ge t 4
             ·obtain vz|vz:=lt_or_ge x4 2
              ·linarith only[f32_1,w7,vz]
              ·linarith only[f32,vy,vz]
             ·obtain w8|w8:=lt_or_ge x1 4
              ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,vy,w8]
              ·obtain vA|vA:=lt_or_ge t 5
               ·obtain vB|vB:=lt_or_ge ρ (-1)
                ·linarith only[f11,f13,f20_1,c,f6,f,vA,vB]
                ·obtain vC|vC:=lt_or_ge x3 2
                 ·linarith only[b,f10,f13,kI,f20_1,c,f31_1,f3_1,f4,f9,w8,vC]
                 ·linarith only[b,f10,f13,kI,f19_1,f31,f3_1,f4,f9,w8,vB,vC]
               ·obtain vD|vD:=lt_or_ge x1 5
                ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,vA,vD]
                ·obtain vE|vE:=lt_or_ge t 6
                 ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,vD,vE]
                 ·obtain vF|vF:=lt_or_ge x1 6
                  ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,vE,vF]
                  ·obtain vG|vG:=lt_or_ge t 7
                   ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,vF,vG]
                   ·obtain vH|vH:=lt_or_ge x1 7
                    ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,vG,vH]
                    ·obtain vI|vI:=lt_or_ge t 8
                     ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,vH,vI]
                     ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,f,vI]
         ·obtain vJ|vJ:=lt_or_ge x4 1
          ·linarith only[f32_1,N,vJ]
          ·linarith only[b,f10,f13,kI,f19_1,c,f32,f4_1,f6_1,f9,d,vJ]
         ·obtain w9|w9:=lt_or_ge x1 4
          ·linarith only[f11,f13,c,d,g2_1,f,w9]
          ·obtain xa|xa:=lt_or_ge t 5
           ·obtain vK|vK:=lt_or_ge ρ (-1)
            ·linarith only[f11,f13,f20_1,c,f6,f,xa,vK]
            ·obtain vL|vL:=lt_or_ge x3 2
             ·linarith only[f13,f20_1,c,f31_1,d,g2,w9,vL]
             ·linarith only[b,f10,f111,f13,jW,f19_1,f9,g1,g4,w9,xa,vK,vL]
           ·obtain vM|vM:=lt_or_ge x1 5
            ·linarith only[b,f10,f11,jW,f19_1,c,f3_1,f6_1,f9,g2_1,f,xa,vM]
            ·obtain vN|vN:=lt_or_ge t 6
             ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,vM,vN]
             ·obtain vO|vO:=lt_or_ge x1 6
              ·linarith only[b,f10,f11,jW,f19_1,c,f3_1,f6_1,f9,g2_1,f,vN,vO]
              ·obtain vP|vP:=lt_or_ge t 7
               ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,vO,vP]
               ·obtain vQ|vQ:=lt_or_ge x1 7
                ·linarith only[b,f10,f11,kI,f19_1,c,f3_1,f6_1,f9,g2_1,f,vP,vQ]
                ·obtain vR|vR:=lt_or_ge t 8
                 ·linarith only[b,f10,f11,f111,f13,kI,f20_1,c,f3_1,f9,f,vQ,vR]
                 ·linarith only[b,f10,f11,f13,kI,f19_1,c,f4_1,f6_1,f9,f,vR]
         ·linarith only[f20_1,d]
         ·linarith only[f19_1,d]
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain xb|xb:=lt_or_ge x5 0
    ·linarith only[f13,f19,f20,j,f33_1,f6,f7,xb]
    ·obtain zx|zx:=lt_or_ge x6 0
     ·linarith only[f35_1,xb,zx]
     ·obtain vS|vS:=lt_or_ge x5 1
      ·obtain vT|vT:=lt_or_ge ρ 0
       ·obtain vU|vU:=lt_or_ge a 2
        ·linarith only[j,f8,vT,vU]
        ·linarith only[f13,f19,f20,j,f33_1,f6,vS,vU]
       ·linarith only[b,f10,f13,jW,f20,f20_1,f33,f5,f6_1,f9,xb,vT]
      ·obtain vV|vV:=lt_or_ge x4 1
       ·linarith only[b,f10,f13,jW,f20_1,f32_1,f33,f5,f6,f8,f9,vS,vV]
       ·obtain vW|vW:=lt_or_ge x3 2
        ·linarith only[b,f10,jW,f20_1,c,f31_1,f32,f4_1,f6_1,f8,f9,vV,vW]
        ·linarith only[b,f10,f13,jW,f20_1,c,f31,f4_1,f8,f9,vW]
   ·linarith only[b,f10,f13,jW,f19_1,f20,c,f4_1,f5,f9]
 ·obtain g|g|g|g|g|g|g|g:=g
  ·linarith only[n,g]
  ·linarith only[f19,j,g,f6,f7]
  ·linarith only[oK,n,g,f7]
  ·linarith only[oK,f19,n,g,f7]
  ·linarith only[f19_1,j,n,g,f6,f7]
  ·linarith only[oK,f19,j,n,g,f6,f7]
  ·linarith only[b,f10,oK,jW,f19_1,j,f33,g,f4_1,f5,f6_1,f9]
  ·obtain h|h|h|h|h|h|h|h:=h
   ·linarith only[n,h]
   ·linarith only[f19,j,h,f6,f7]
   ·linarith only[oK,n,h,f7]
   ·linarith only[oK,f19,n,h,f7]
   ·linarith only[f19_1,j,n,h,f6,f7]
   ·linarith only[oK,f19,j,n,h,f6,f7]
   ·linarith only[b,f10,oK,jW,f19_1,j,h,f4_1,f5,f6_1,f9]
   ·obtain vX|vX:=lt_or_ge x4 1
    ·linarith only[f19,j,f32_1,f6,f7,vX]
    ·linarith only[b,f10,oK,jW,kI,f19_1,j,f32,f4_1,f6_1,f9,vX]
lemma iv6{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=181852*((8*a+20*ρ-8*τ))+2545184*(H)-365911*(y)-2545166*(τ)+3463630*(Ce 2 τ)+107903*(i)+426875*(m)-1088896*((a%2))+2909609:=by
 have e:=ivi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzn s d b c)
 linarith only[e]
lemma ivj(H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ)(hh:cuF H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ):
 0<=2545184*H+1454816*a+107903*i+426875*m-1088896*x0-38338*xA+3463630*xC-365911*y+3637040*ρ-3999982*τ:=by
 obtain⟨_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,_,jW,kI,e,⟨f19,f19_1⟩,f20,c,f,f26,f27,⟨f36,f36_1⟩,d,_,⟨f110,f110_1⟩,⟨f111,_⟩,f112,⟨f113,f113_1⟩,⟨_,f114_1⟩,_,_,_,_,_,_,_,⟨g2,g2_1⟩,_,_,_,_⟩:=hh
 by_contra! P
 have b:0 <=-2545184*H-1454816*a-107903*i-426875*m+1088896*x0+38338*xA-3463630*xC+365911*y-3637040*ρ+3999982*τ-1:=by clear*-P;omega
 obtain c|c|c|c:=c
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f|f:=f
   ·linarith only[c,f]
   ·obtain S|S:=lt_or_ge t 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[b,f10,f13,jW,f20_1,c,f,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,S]
    ·obtain T|T:=lt_or_ge x1 1
     ·linarith only[b,f10,jW,f20_1,c,f,f27,f4_1,f6_1,f9,g2_1,S,T]
     ·obtain U|U:=lt_or_ge t 2
      ·linarith only[b,f10,f111,f13,jW,f19,c,f,f27,f3_1,f9,T,U]
      ·obtain V|V:=lt_or_ge x1 2
       ·linarith only[b,f10,jW,f20_1,c,f,f27,f3_1,f6_1,f9,g2_1,U,V]
       ·obtain W|W:=lt_or_ge t 3
        ·linarith only[b,f10,f111,f13,jW,f19,c,f,f27,f3_1,f9,V,W]
        ·obtain F|F:=lt_or_ge x1 3
         ·linarith only[b,f10,jW,f20_1,c,f,f27,f3_1,f6_1,f9,g2_1,W,F]
         ·linarith only[b,f10,f13,jW,f20_1,c,f,f27,f3_1,f4_1,f9,F]
  ·linarith only[f20,c]
 ·obtain h|h:=lt_or_ge x2 1
  ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·linarith only[b,f10,f114_1,f13,jW,f20,f20_1,c,f27,f5,f6,f9,h]
   ·linarith only[f13,f20_1,f36_1,f6,f7,h]
  ·obtain d|d|d|d|d|d|d|d|d|d:=d
   ·obtain h8|h8:=lt_or_ge x3 1
    ·linarith only[b,f10,f110_1,f13,jW,f19_1,c,f27,f36,f4_1,f6_1,f9,h,h8]
    ·linarith only[f110,d,h8]
   ·obtain R|R:=lt_or_ge x3 2
    ·linarith only[f110_1,d,R]
    ·obtain e|e|e:=e
     ·linarith only[f110,e,R]
     ·obtain o|o:=lt_or_ge x3 3
      ·linarith only[f110_1,e,o]
      ·linarith only[b,f10,f110,f13,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,o,h]
     ·linarith only[b,f10,f110,f13,e,f19_1,c,f27,f36,f4_1,f6_1,f9,h,R]
   ·linarith only[f36,d,h]
   ·obtain p|p:=lt_or_ge x2 2
    ·linarith only[f36_1,d,p]
    ·obtain q|q:=lt_or_ge ρ 0
     ·linarith only[b,f10,f13,jW,kI,f19_1,c,f27,f4_1,f9,q]
     ·linarith only[b,f10,f13,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,p,q]
   ·obtain g|g:=lt_or_ge x1 1
    ·obtain k|k:=lt_or_ge ρ 1
     ·linarith only[b,f10,jW,f19_1,c,f27,f3,f36,f4_1,f6_1,f9,g,k,h]
     ·obtain e|e|e:=e
      ·linarith only[b,f10,kI,e,f19_1,f27,f36,f4_1,f6_1,f9,g2_1,g,k,h]
      ·linarith only[b,f10,kI,e,f19_1,c,f27,f3,f36,f4_1,f6_1,f9,g,h]
      ·linarith only[b,f10,e,f19_1,c,f27,f3,f36,f4_1,f6_1,f9,g,k,h]
    ·obtain l|l:=lt_or_ge ρ 1
     ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·linarith only[b,f10,jW,f20,f20_1,c,f27,f36,f3_1,f6_1,f9,d,g,h]
      ·linarith only[b,f10,jW,f20_1,c,f27,f36,f3_1,f6_1,f9,d,g,l,h]
     ·obtain e|e|e:=e
      ·linarith only[b,f10,kI,e,f19_1,f27,f36,f3_1,f6_1,f9,d,g,l,h]
      ·linarith only[b,f10,kI,e,f19_1,c,f27,f36,f3_1,f6_1,f9,d,g,h]
      ·linarith only[b,f10,e,f19_1,c,f27,f36,f3_1,f6_1,f9,d,g,l,h]
   ·obtain Q|Q:=lt_or_ge x1 2
    ·linarith only[f19_1,d,g2_1,Q]
    ·obtain r|r:=lt_or_ge x2 2
     ·linarith only[f13,f36_1,f6,d,r]
     ·obtain s|s:=lt_or_ge ρ 0
      ·linarith only[b,f10,f13,jW,kI,f19_1,c,f27,f4_1,f9,s]
      ·linarith only[b,f10,f13,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,r,s]
   ·obtain e|e|e:=e
    ·obtain j|j:=lt_or_ge x3 2
     ·obtain u|u:=lt_or_ge x4 1
      ·obtain v|v:=lt_or_ge x1 1
       ·linarith only[b,f10,f110_1,jW,f19_1,f27,f36,f4_1,f6_1,f9,d,g2_1,j,v,h]
       ·linarith only[b,f10,f110_1,f113_1,jW,f19_1,f27,f36,f3_1,f6_1,f9,d,j,u,v,h]
      ·obtain w|w:=lt_or_ge x1 2
       ·linarith only[b,f10,f113,f13,jW,f19_1,f27,f4_1,f9,d,g2_1,u,w]
       ·linarith only[b,f10,f110_1,f13,jW,f19_1,f27,f3_1,f4,f9,d,j,w]
     ·linarith only[f110,e,j]
    ·obtain x|x:=lt_or_ge x3 3
     ·linarith only[f110_1,e,x]
     ·linarith only[b,f10,f110,f13,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,x,h]
    ·linarith only[b,f10,f13,e,f19_1,c,f27,f36,f4_1,f6_1,f9,d,h]
   ·linarith only[b,f10,f13,jW,kI,f19_1,c,f27,f4_1,f9,d]
   ·linarith only[f19,d]
   ·linarith only[f19_1,d]
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f|f:=f
   ·linarith only[f20,f]
   ·obtain z|z:=lt_or_ge t 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[b,f10,f13,jW,f20,f20_1,f,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,z]
    ·obtain A|A:=lt_or_ge x1 1
     ·linarith only[b,f10,f112,jW,f20_1,c,f27,f3,f4_1,f6_1,f9,z,A]
     ·obtain B|B:=lt_or_ge t 2
      ·linarith only[b,f10,f111,f13,jW,f19,f20,f,f27,f3_1,f9,A,B]
      ·obtain C|C:=lt_or_ge x1 2
       ·linarith only[b,f10,jW,f20,f20_1,f,f27,f3_1,f6_1,f9,g2_1,B,C]
       ·obtain D|D:=lt_or_ge t 3
        ·linarith only[b,f10,f111,f13,jW,f19,f20,f,f27,f3_1,f9,C,D]
        ·obtain E|E:=lt_or_ge x1 3
         ·linarith only[b,f10,jW,f20,f20_1,f,f27,f3_1,f6_1,f9,g2_1,D,E]
         ·linarith only[b,f10,f13,jW,f20,f20_1,f,f27,f3_1,f4_1,f9,E]
  ·obtain G|G:=lt_or_ge x2 1
   ·linarith only[f13,f20_1,f36_1,f6,f7,G]
   ·obtain n|n:=lt_or_ge x3 1
    ·linarith only[f110_1,f20,n]
    ·obtain I|I:=lt_or_ge x4 1
     ·linarith only[b,f10,f113_1,f13,kI,f20_1,c,f27,f36,f4_1,f6_1,f9,G,I]
     ·obtain J|J:=lt_or_ge x1 2
      ·linarith only[b,f10,f110,f113,f13,kI,f19_1,f27,f3,f4_1,f9,n,I,J]
      ·obtain K|K:=lt_or_ge x2 2
       ·linarith only[f13,f20_1,f36_1,f6,g2,J,K]
       ·obtain L|L:=lt_or_ge ρ 0
        ·linarith only[b,f10,f110,f13,kI,f19_1,c,f27,f4_1,f9,n,L]
        ·linarith only[b,f10,f13,kI,f19_1,c,f27,f36,f4_1,f6_1,f9,K,L]
 ·obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f|f:=f
   ·linarith only[f20,f]
   ·obtain M|M:=lt_or_ge t 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[b,f10,f13,jW,f20,f20_1,f,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,M]
    ·obtain N|N:=lt_or_ge x1 1
     ·linarith only[b,f10,jW,f20,f20_1,f,f27,f3,f4_1,f6_1,f9,M,N]
     ·obtain O|O:=lt_or_ge t 2
      ·linarith only[b,f10,f111,f13,jW,f19,f20,f,f27,f3_1,f9,N,O]
      ·linarith only[b,f10,f112,f13,jW,f20_1,c,f27,f4_1,f6_1,f9,O]
  ·linarith only[b,f10,f13,jW,f19_1,f20,c,f27,f4_1,f5,f9]
lemma iv7{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=181852*((8*a+20*ρ-8*τ))+2545184*(H)-365911*(y)-2545166*(τ)+3463630*(Ce 2 τ)+107903*(i)+426875*(m)-1088896*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have e:=ivj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzo s d b c)
 linarith only[e]
lemma ivk(H a i m t x0 x1 x2 x3 x4 x5 k y ρ τ φ:ℤ)(l:cuG H a i m t x0 x1 x2 x3 x4 x5 k y ρ τ φ):
 0<=2545184*H+1454816*a+107903*i+426875*m-1088896*x0+3463630*k-365911*y+3637040*ρ-3999982*τ-4364467:=by
 obtain⟨_,_,_,⟨f6,f6_1⟩,_,f9,f10,⟨f11,_⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,_,⟨f22,f22_1⟩,⟨f25,f25_1⟩,_,_,_,_,_,⟨f113,f113_1⟩,_,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g1,_⟩,_,_,_,_,⟨_,g6_1⟩⟩:=l
 by_contra! c
 have b:0 <=-2545184*H-1454816*a-107903*i-426875*m+1088896*x0-3463630*k+365911*y-3637040*ρ+3999982*τ+4364466:=by clear*-c;omega
 obtain d|d:=lt_or_ge x2 1
 ·linarith only[f13,f19,f22,f25_1,f6,d]
 ·obtain e|e:=lt_or_ge x3 0
  ·obtain f|f:=lt_or_ge ρ 2
   ·linarith only[f113_1,oK,f19,f22_1,e,f]
   ·obtain g|g:=lt_or_ge x4 1
    ·linarith only[f113_1,kI,f19,f22,gC,e,f,g]
    ·linarith only[b,f10,oK,kI,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,gC_1,d,g]
  ·obtain h|h:=lt_or_ge τ 2
   ·obtain j|j:=lt_or_ge x1 1
    ·linarith only[b,f10,oK,jW,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,gdv,d,j]
    ·linarith only[f11,h,j]
   ·linarith only[b,f10,f113,kI,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,d,e,h]
lemma iv8{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=181852*((8*a+20*ρ-8*τ))+2545184*(H)-365911*(y)-2545166*(τ)+3463630*(Ce 2 τ)+107903*(i)+426875*(m)-1088896*((a%2))-4364467:=by
 have e:=ivk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzp s d b c)
 linarith only[e]
lemma ivl(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ)(hh:cuH H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=2545184*H+1454816*a+107903*i+426875*m-1088896*x0+3463630*xC-365911*y+3637040*ρ-3999982*τ:=by
 obtain⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,f,B,⟨f19,f19_1⟩,c,_,h,e,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f37,f37_1⟩,_,_,_,j,g,d,_,_,⟨f111,_⟩,_,_,⟨_,f114_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,_⟩,_,⟨g2,g2_1⟩,_,_,_,_,_,⟨_,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! xI
 have b:0 <=-2545184*H-1454816*a-107903*i-426875*m+1088896*x0-3463630*xC+365911*y-3637040*ρ+3999982*τ-1:=by clear*-xI;omega
 obtain e|e|e:=e
 ·obtain j|j|j|j|j|j|j|j:=j
  ·obtain h1|h1:=lt_or_ge t 1
   ·linarith only[b,f10,f13,oK,jW,f19,j,f5,f6,f9,h1]
   ·linarith only[b,f10,f13,jW,e,j,f4_1,f5,f6_1,f9,h1]
  ·linarith only[f13,f19,j,f6,f7]
  ·obtain h2|h2:=lt_or_ge t 1
   ·obtain h3|h3:=lt_or_ge x6 0
    ·linarith only[f13,oK,f19,f35_1,j,f6,f7,h3]
    ·linarith only[b,f10,f13,jW,f35,f5,f6,f7,f9,g9,gC,h2,h3]
   ·linarith only[b,f10,f13,jW,e,j,f4_1,f5,f6_1,f9,h2]
  ·linarith only[oK,f19,j,f7,f8]
  ·linarith only[f13,f19_1,j,f6,f7,f8]
  ·linarith only[f13,oK,f19,j,f6,f7,f8]
  ·obtain c|c:=c
   ·obtain h4|h4:=lt_or_ge t 1
    ·linarith only[b,f10,f13,oK,jW,f19,c,f5,f6,f9,h4]
    ·linarith only[b,f10,f13,jW,c,e,f4_1,f5,f6_1,f9,h4]
   ·obtain g|g|g|g|g|g|g|g:=g
    ·obtain h5|h5:=lt_or_ge t 1
     ·linarith only[b,f10,f13,jW,f19,e,g,f5,f6,f9,h5]
     ·linarith only[b,f10,f13,jW,c,e,g,f4_1,f6_1,f9,h5]
    ·linarith only[f13,f19,g,f6,f7]
    ·obtain h6|h6:=lt_or_ge t 1
     ·linarith only[b,f10,f13,jW,c,j,f5,f6,f9,g9,gC,h6]
     ·linarith only[b,f10,jW,c,e,g,f4_1,f6_1,f9,g9,gC,h6]
    ·linarith only[oK,f19,g,f7,f8]
    ·linarith only[f13,c,g,f6,f7,f8]
    ·linarith only[f13,oK,j,g,f6,f7,f8]
    ·obtain h7|h7:=lt_or_ge x7 0
     ·linarith only[f37_1,g,h7]
     ·obtain h8|h8:=lt_or_ge a 3
      ·obtain h9|h9:=lt_or_ge x1 1
       ·obtain P|P:=lt_or_ge t 1
        ·linarith only[b,f10,f13,jW,c,j,f5,f6,f9,g9,gC,P]
        ·obtain h|h|h|⟨h,C⟩:=h
         ·linarith only[b,f10,oK,jW,c,h,f4_1,f6_1,f9,g2_1,P,h9]
         ·obtain wO|wO:=lt_or_ge x4 0
          ·linarith only[b,f10,jW,c,h,f3,f33_1,j,f4_1,f6_1,f9,wO,h9]
          ·linarith only[b,f10,jW,c,h,f33,f4_1,f6_1,f9,g2_1,P,wO,h9]
         ·linarith only[b,f10,oK,jW,c,h,f3,f35,g,f6_1,f9,P,h9]
         ·linarith only[oK,h,f8,h8]
       ·obtain wP|wP:=lt_or_ge x4 0
        ·linarith only[b,f10,kI,c,e,f33_1,f35,f3_1,g,f6_1,f9,wP,h8,h9]
        ·obtain wQ|wQ:=lt_or_ge x2 1
         ·linarith only[b,f10,f13,jW,f19,e,f3_1,f9,gdv,wQ,h8,h9]
         ·linarith only[b,f10,f11,f13,kI,c,f33,f3_1,f9,wP,wQ,h8,h9]
      ·obtain o|o:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,o,h8]
       ·obtain d|d|d|d|d|d|d|d|d|d:=d
        ·obtain wR|wR:=lt_or_ge x1 2
         ·linarith only[b,f10,jW,c,f3,e,f4_1,f6_1,f9,d,o,wR]
         ·linarith only[b,f10,f13,jW,f19,e,f3_1,f4_1,f9,d,wR]
        ·obtain wS|wS:=lt_or_ge x1 2
         ·linarith only[b,f10,kI,c,f3,j,f4_1,f6_1,f9,d,o,wS]
         ·obtain wy|wy:=lt_or_ge x2 2
          ·linarith only[f11_1,d,wy]
          ·obtain f|f|f:=f
           ·linarith only[f11,f,wy]
           ·linarith only[b,f10,f13,kI,f,c,e,f35,g,f4_1,f6_1,f9]
           ·linarith only[b,f10,f11,f13,f,f19,e,f3_1,f4_1,f9,wS,wy]
        ·linarith only[d,o]
        ·obtain xJ|xJ:=lt_or_ge x1 3
         ·obtain wT|wT:=lt_or_ge x5 2
          ·linarith only[f34_1,d,wT]
          ·linarith only[b,f10,jW,kI,c,e,f34,f4_1,f6_1,f9,g2_1,xJ,wT]
         ·obtain wU|wU:=lt_or_ge t 4
          ·obtain wV|wV:=lt_or_ge x5 2
           ·linarith only[f34_1,d,wV]
           ·linarith only[f34,wU,wV]
          ·obtain wW|wW:=lt_or_ge x1 4
           ·linarith only[b,f10,jW,kI,c,e,f3_1,f6_1,f9,g2_1,wU,wW]
           ·linarith only[b,f10,f13,jW,kI,f19,e,f3_1,f4_1,f9,wW]
        ·obtain wu|wu:=lt_or_ge x4 0
         ·obtain xK|xK:=lt_or_ge xC 1
          ·linarith only[oK,kI,f19,f33_1,wu,xK,h8]
          ·obtain wX|wX:=lt_or_ge τ 3
           ·linarith only[oK,f19,f33_1,wu,wX,h8]
           ·linarith only[b,f10,kI,c,f3_1,j,f6_1,f9,d,g2_1,o,wX]
         ·obtain xL|xL:=lt_or_ge x6 1
          ·linarith only[f33,f35_1,o,wu,xL]
          ·obtain wY|wY:=lt_or_ge τ 2
           ·linarith only[b,f10,jW,c,e,f3_1,f6_1,f9,d,g2_1,o,wY]
           ·linarith only[b,f10,kI,c,f33,f3_1,f6_1,f9,d,g2_1,o,wu,wY]
        ·obtain wz|wz:=lt_or_ge t 3
         ·linarith only[f13,f6,d,wz]
         ·obtain xM|xM:=lt_or_ge x1 3
          ·obtain wZ|wZ:=lt_or_ge x5 2
           ·linarith only[f34_1,wz,wZ]
           ·linarith only[b,f10,jW,kI,c,f3,e,f34,f4_1,f6_1,f9,xM,wZ]
          ·obtain w0|w0:=lt_or_ge t 4
           ·obtain w1|w1:=lt_or_ge x5 2
            ·linarith only[f34_1,wz,w1]
            ·linarith only[f34,w0,w1]
           ·obtain w2|w2:=lt_or_ge x1 4
            ·linarith only[b,f10,jW,kI,c,e,f3_1,f6_1,f9,g2_1,w0,w2]
            ·linarith only[b,f10,f13,jW,kI,f19,e,f3_1,f4_1,f9,w2]
        ·obtain f|f|f:=f
         ·obtain w3|w3:=lt_or_ge x1 2
          ·linarith only[b,f10,kI,f,c,f3,f4_1,f6_1,f9,d,o,w3]
          ·linarith only[b,f10,f13,kI,f,c,f3_1,f4,f9,d,w3]
         ·linarith only[b,f10,f13,kI,f,c,j,f4_1,f6_1,f9,d]
         ·linarith only[b,f10,f13,f,c,j,f4_1,f6_1,f9,d,o]
        ·linarith only[b,f10,f13,jW,kI,f19,e,f4_1,f9,d]
        ·linarith only[f19,d]
        ·linarith only[c,d]
    ·obtain w|w:=lt_or_ge x6 0
     ·linarith only[f35_1,j,w]
     ·obtain x|x:=lt_or_ge a 3
      ·obtain z|z:=lt_or_ge x1 1
       ·obtain wv|wv:=lt_or_ge t 1
        ·linarith only[b,f10,f13,jW,c,j,f5,f6,f9,g9,gC,wv]
        ·obtain h|h|h|⟨h,C⟩:=h
         ·linarith only[b,f10,jW,c,h,f3,e,f4_1,f6_1,f9,z,wv]
         ·obtain w4|w4:=lt_or_ge x4 0
          ·linarith only[b,f10,jW,c,h,f33_1,f35,f4_1,f6_1,f9,g2_1,w,z,w4]
          ·linarith only[b,f10,jW,c,h,f33,f4_1,f6_1,f9,g2_1,z,wv,w4]
         ·linarith only[b,f10,oK,jW,c,h,f3,j,f6_1,f9,z,wv]
         ·linarith only[oK,h,f8,x]
       ·obtain w5|w5:=lt_or_ge x4 0
        ·linarith only[b,f10,kI,c,e,f33_1,f3_1,j,f6_1,f9,x,z,w5]
        ·obtain w6|w6:=lt_or_ge x2 1
         ·linarith only[b,f10,f13,jW,f19,e,f3_1,f9,gdv,x,z,w6]
         ·linarith only[b,f10,f11,f13,kI,c,f33,f3_1,f9,x,z,w5,w6]
      ·obtain q|q:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,x,q]
       ·obtain d|d|d|d|d|d|d|d|d|d:=d
        ·obtain w7|w7:=lt_or_ge x1 2
         ·linarith only[b,f10,jW,c,f3,e,f4_1,f6_1,f9,d,q,w7]
         ·linarith only[b,f10,f13,jW,f19,e,f3_1,f4_1,f9,d,w7]
        ·obtain w8|w8:=lt_or_ge x1 2
         ·linarith only[b,f10,kI,c,f3,f35,f4_1,f6_1,f9,d,w,q,w8]
         ·obtain wA|wA:=lt_or_ge x2 2
          ·linarith only[f11_1,d,wA]
          ·obtain f|f|f:=f
           ·linarith only[f11,f,wA]
           ·linarith only[b,f10,f13,kI,f,c,e,f35,f4_1,f6_1,f9,w]
           ·linarith only[b,f10,f11,f13,f,f19,e,f3_1,f4_1,f9,w8,wA]
        ·linarith only[d,q]
        ·obtain xN|xN:=lt_or_ge x1 3
         ·obtain w9|w9:=lt_or_ge x5 2
          ·linarith only[f34_1,d,w9]
          ·linarith only[b,f10,jW,kI,c,f3,e,f34,f4_1,f6_1,f9,xN,w9]
         ·obtain xa|xa:=lt_or_ge t 4
          ·obtain xb|xb:=lt_or_ge x5 2
           ·linarith only[f34_1,d,xb]
           ·linarith only[f34,xa,xb]
          ·obtain xc|xc:=lt_or_ge x1 4
           ·linarith only[b,f10,jW,kI,c,e,f3_1,f6_1,f9,g2_1,xa,xc]
           ·linarith only[b,f10,f13,jW,kI,f19,e,f3_1,f4_1,f9,xc]
        ·obtain wB|wB:=lt_or_ge x4 0
         ·obtain xO|xO:=lt_or_ge xC 1
          ·linarith only[oK,kI,f19,f33_1,x,wB,xO]
          ·obtain xd|xd:=lt_or_ge τ 3
           ·linarith only[oK,f19,f33_1,x,wB,xd]
           ·linarith only[b,f10,kI,c,f35,f3_1,f6_1,f9,d,g2_1,w,q,xd]
         ·obtain xe|xe:=lt_or_ge x6 1
          ·linarith only[f33,f35_1,q,wB,xe]
          ·obtain xf|xf:=lt_or_ge x7 1
           ·linarith only[g,xe,xf]
           ·linarith only[b,f10,jW,c,e,f35,f37,f3_1,f6_1,f9,d,g2_1,q,xf]
        ·obtain wC|wC:=lt_or_ge t 3
         ·linarith only[f13,f6,d,wC]
         ·obtain xP|xP:=lt_or_ge x1 3
          ·obtain xg|xg:=lt_or_ge x5 2
           ·linarith only[f34_1,wC,xg]
           ·linarith only[b,f10,jW,kI,c,f3,e,f34,f4_1,f6_1,f9,xP,xg]
          ·obtain xh|xh:=lt_or_ge t 4
           ·obtain xi|xi:=lt_or_ge x5 2
            ·linarith only[f34_1,wC,xi]
            ·linarith only[f34,xh,xi]
           ·obtain xj|xj:=lt_or_ge x1 4
            ·linarith only[b,f10,jW,kI,c,e,f3_1,f6_1,f9,g2_1,xh,xj]
            ·linarith only[b,f10,f13,jW,kI,f19,e,f3_1,f4_1,f9,xj]
        ·obtain f|f|f:=f
         ·obtain xk|xk:=lt_or_ge x1 2
          ·linarith only[b,f10,kI,f,c,f3,f4_1,f6_1,f9,d,q,xk]
          ·linarith only[b,f10,f13,kI,f,c,f3_1,f4,f9,d,xk]
         ·linarith only[b,f10,f13,kI,f,c,f35,f4_1,f6_1,f9,d,w]
         ·linarith only[b,f10,f13,f,c,f35,f4_1,f6_1,f9,d,w,q]
        ·linarith only[b,f10,f13,jW,kI,f19,e,f4_1,f9,d]
        ·linarith only[f19,d]
        ·linarith only[c,d]
  ·obtain g|g|g|g|g|g|g|g:=g
   ·obtain xl|xl:=lt_or_ge t 1
    ·linarith only[b,f10,f13,oK,jW,f19,g,f5,f6,f9,xl]
    ·linarith only[b,f10,f13,jW,e,g,f4_1,f5,f6_1,f9,xl]
   ·linarith only[f13,f19,g,f6,f7]
   ·obtain xm|xm:=lt_or_ge t 1
    ·obtain xn|xn:=lt_or_ge τ 1
     ·linarith only[b,f10,f13,oK,jW,f19,f5,f6,f9,xm,xn]
     ·linarith only[oK,g,f7,xn]
    ·linarith only[b,f10,f13,jW,e,g,f4_1,f5,f6_1,f9,xm]
   ·linarith only[oK,f19,g,f7,f8]
   ·linarith only[f13,f19_1,g,f6,f7,f8]
   ·linarith only[f13,oK,f19,g,f6,f7,f8]
   ·obtain c|c:=c
    ·obtain xo|xo:=lt_or_ge t 1
     ·linarith only[b,f10,f13,oK,jW,f19,c,f5,f6,f9,xo]
     ·linarith only[b,f10,f13,jW,c,e,f4_1,f5,f6_1,f9,xo]
    ·obtain wD|wD:=lt_or_ge x7 0
     ·linarith only[f37_1,g,wD]
     ·obtain r|r:=lt_or_ge a 3
      ·obtain A|A:=lt_or_ge x1 1
       ·obtain ww|ww:=lt_or_ge t 1
        ·linarith only[b,f10,f13,oK,jW,f19,f35,f37,f5,f6,f9,wD,ww]
        ·obtain h|h|h|⟨h,C⟩:=h
         ·linarith only[b,f10,oK,jW,c,h,f4_1,f6_1,f9,g2_1,A,ww]
         ·obtain xp|xp:=lt_or_ge x4 0
          ·linarith only[b,f10,jW,c,h,f33_1,f35,g,f4_1,f6_1,f9,g2_1,A,xp]
          ·linarith only[b,f10,jW,c,h,f33,f4_1,f6_1,f9,g2_1,A,ww,xp]
         ·linarith only[b,f10,oK,jW,c,h,f3,f35,g,f6_1,f9,A,ww]
         ·linarith only[oK,h,f8,r]
       ·obtain xq|xq:=lt_or_ge x4 0
        ·linarith only[b,f10,kI,c,e,f33_1,f35,f37,f3_1,f6_1,f9,wD,r,A,xq]
        ·obtain xr|xr:=lt_or_ge x2 1
         ·linarith only[b,f10,f13,jW,f19,e,f3_1,f9,gdv,r,A,xr]
         ·linarith only[b,f10,f11,f13,kI,c,f33,f3_1,f9,r,A,xq,xr]
      ·obtain p|p:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,r,p]
       ·obtain d|d|d|d|d|d|d|d|d|d:=d
        ·obtain xs|xs:=lt_or_ge x1 2
         ·linarith only[b,f10,jW,c,f3,e,f4_1,f6_1,f9,d,p,xs]
         ·linarith only[b,f10,f13,jW,f19,e,f3_1,f4_1,f9,d,xs]
        ·obtain xt|xt:=lt_or_ge x1 2
         ·linarith only[b,f10,kI,c,f3,f35,g,f4_1,f6_1,f9,d,p,xt]
         ·obtain wE|wE:=lt_or_ge x2 2
          ·linarith only[f11_1,d,wE]
          ·obtain f|f|f:=f
           ·linarith only[f11,f,wE]
           ·linarith only[b,f10,f13,kI,f,c,e,f35,g,f4_1,f6_1,f9]
           ·linarith only[b,f10,f11,f13,f,f19,e,f3_1,f4_1,f9,xt,wE]
        ·linarith only[d,p]
        ·obtain xQ|xQ:=lt_or_ge x1 3
         ·obtain xu|xu:=lt_or_ge x5 2
          ·linarith only[f34_1,d,xu]
          ·linarith only[b,f10,jW,kI,c,e,f34,f4_1,f6_1,f9,g2_1,xQ,xu]
         ·obtain xv|xv:=lt_or_ge t 4
          ·obtain xw|xw:=lt_or_ge x5 2
           ·linarith only[f34_1,d,xw]
           ·linarith only[f34,xv,xw]
          ·obtain xx|xx:=lt_or_ge x1 4
           ·linarith only[b,f10,jW,kI,c,e,f3_1,f6_1,f9,g2_1,xv,xx]
           ·linarith only[b,f10,f13,jW,kI,f19,e,f3_1,f4_1,f9,xx]
        ·obtain wF|wF:=lt_or_ge x4 0
         ·obtain xR|xR:=lt_or_ge xC 1
          ·linarith only[oK,kI,f19,f33_1,r,wF,xR]
          ·obtain xy|xy:=lt_or_ge τ 3
           ·linarith only[oK,f19,f33_1,r,wF,xy]
           ·linarith only[b,f10,kI,c,f35,f3_1,g,f6_1,f9,d,g2_1,p,xy]
         ·obtain xz|xz:=lt_or_ge x7 1
          ·obtain xA|xA:=lt_or_ge τ 2
           ·linarith only[f19,e,f37_1,j,f6,r,p,xz,xA]
           ·linarith only[b,f10,kI,c,f33,f3_1,f6_1,f9,d,g2_1,p,wF,xA]
          ·linarith only[b,f10,jW,c,e,f35,f37,f3_1,f6_1,f9,d,g2_1,p,xz]
        ·obtain wG|wG:=lt_or_ge t 3
         ·linarith only[f13,f6,d,wG]
         ·obtain xS|xS:=lt_or_ge x1 3
          ·obtain xB|xB:=lt_or_ge x5 2
           ·linarith only[f34_1,wG,xB]
           ·linarith only[b,f10,jW,kI,c,f3,e,f34,f4_1,f6_1,f9,xS,xB]
          ·obtain xD|xD:=lt_or_ge t 4
           ·obtain xE|xE:=lt_or_ge x5 2
            ·linarith only[f34_1,wG,xE]
            ·linarith only[f34,xD,xE]
           ·obtain xF|xF:=lt_or_ge x1 4
            ·linarith only[b,f10,jW,kI,c,e,f3_1,f6_1,f9,g2_1,xD,xF]
            ·linarith only[b,f10,f13,jW,kI,f19,e,f3_1,f4_1,f9,xF]
        ·obtain f|f|f:=f
         ·obtain xG|xG:=lt_or_ge x1 2
          ·linarith only[b,f10,kI,f,c,f3,f4_1,f6_1,f9,d,p,xG]
          ·linarith only[b,f10,f13,kI,f,c,f3_1,f4,f9,d,xG]
         ·linarith only[b,f10,f13,kI,f,c,f35,g,f4_1,f6_1,f9,d]
         ·linarith only[b,f10,f13,f,c,f35,g,f4_1,f6_1,f9,d,p]
        ·linarith only[b,f10,f13,jW,kI,f19,e,f4_1,f9,d]
        ·linarith only[f19,d]
        ·linarith only[c,d]
   ·obtain n|n:=lt_or_ge t 1
    ·obtain wx|wx:=lt_or_ge x3 1
     ·obtain wH|wH:=lt_or_ge x4 (-1)
      ·obtain xT|xT:=lt_or_ge xC 1
       ·linarith only[oK,kI,f19,f33_1,f7,wH,xT]
       ·obtain xH|xH:=lt_or_ge τ 3
        ·linarith only[oK,f19,f33_1,f7,wH,xH]
        ·linarith only[f12_1,f19,e,f6,n,wx,xH]
      ·obtain Q|Q:=lt_or_ge x7 0
       ·linarith only[f13,f19,f33,j,g,f6,f7,Q,wH]
       ·linarith only[b,f10,f13,jW,f35,f37,f5,f6,f7,f9,g9,gC,Q,n]
     ·obtain D|D:=lt_or_ge x2 3
      ·obtain f|f|f:=f
       ·obtain R|R:=lt_or_ge x2 2
        ·obtain S|S:=lt_or_ge x7 0
         ·linarith only[f11_1,f12,f13,f19,j,g,f6,f7,R,S,wx]
         ·linarith only[b,f10,f12,f13,jW,f35,f37,f5,f6,f7,f9,S,n,wx]
        ·linarith only[f11,f,R]
       ·linarith only[f11_1,f,D]
       ·linarith only[b,f10,f11_1,f12,f13,f,f5,f6,f7,f9,D,n,wx]
      ·obtain E|E:=lt_or_ge x7 (-2)
       ·obtain B|B|B:=B
        ·linarith only[f13,oK,B,f19,j,g,f6,f7,E]
        ·linarith only[b,f10,f13,oK,kI,B,f19,f5,f6,f9,n]
        ·linarith only[b,f10,f13,oK,B,f19,j,g,f5,f6,f9,E,n]
       ·linarith only[b,f10,f11,f13,kI,f35,f37,f5,f6,f7,f9,D,E,n]
    ·obtain c|c:=c
     ·linarith only[b,f10,f13,jW,f19_1,c,e,f4_1,f6_1,f9,n]
     ·obtain l|l:=lt_or_ge x1 1
      ·obtain h|h|h|⟨h,C⟩:=h
       ·linarith only[b,f10,jW,c,h,f3,e,f4_1,f6_1,f9,l,n]
       ·obtain T|T:=lt_or_ge x5 1
        ·linarith only[f34_1,T,n]
        ·linarith only[b,f10,jW,kI,c,h,f34,f4_1,f6_1,f9,g2_1,l,T]
       ·linarith only[b,f10,oK,jW,kI,c,h,f3,f6_1,f9,l,n]
       ·linarith only[oK,h,f8,g2_1,l]
      ·obtain k|k:=lt_or_ge t 2
       ·obtain U|U:=lt_or_ge x5 1
        ·linarith only[f34_1,U,n]
        ·linarith only[f34,k,U]
       ·obtain d|d|d|d|d|d|d|d|d|d:=d
        ·obtain V|V:=lt_or_ge x1 2
         ·linarith only[b,f10,jW,c,e,f3_1,f6_1,f9,d,g2_1,k,V]
         ·linarith only[b,f10,f13,jW,f19,e,f3_1,f4_1,f9,d,V]
        ·obtain s|s:=lt_or_ge x1 2
         ·obtain G|G:=lt_or_ge x2 2
          ·linarith only[f11_1,d,G]
          ·obtain f|f|f:=f
           ·linarith only[f11,f,G]
           ·linarith only[b,f10,kI,f,c,e,f3_1,f6_1,f9,g2_1,k,s]
           ·linarith only[b,f10,f11,f,c,e,f3_1,f6_1,f9,g2_1,k,s,G]
         ·obtain I|I:=lt_or_ge x2 2
          ·linarith only[f11_1,d,I]
          ·obtain f|f|f:=f
           ·linarith only[f11,f,I]
           ·linarith only[b,f10,f13,kI,f,f19,e,f3_1,f4_1,f9,s]
           ·linarith only[b,f10,f11,f13,f,f19,e,f3_1,f4_1,f9,s,I]
        ·linarith only[d,k]
        ·obtain wI|wI:=lt_or_ge x1 3
         ·obtain W|W:=lt_or_ge x5 2
          ·linarith only[f34_1,d,W]
          ·linarith only[b,f10,jW,kI,c,e,f34,f4_1,f6_1,f9,g2_1,wI,W]
         ·obtain F|F:=lt_or_ge t 4
          ·obtain wa|wa:=lt_or_ge x5 2
           ·linarith only[f34_1,d,wa]
           ·linarith only[f34,F,wa]
          ·obtain wb|wb:=lt_or_ge x1 4
           ·linarith only[b,f10,jW,kI,c,e,f3_1,f6_1,f9,g2_1,F,wb]
           ·linarith only[b,f10,f13,jW,kI,f19,e,f3_1,f4_1,f9,wb]
        ·obtain J|J:=lt_or_ge x4 0
         ·obtain wc|wc:=lt_or_ge xC 1
          ·linarith only[b,f10,kI,f19,e,f33_1,f3_1,f9,g2,l,J,wc]
          ·obtain K|K:=lt_or_ge x2 2
           ·linarith only[b,f10,f11_1,f19,e,f33_1,f3_1,f9,g2,l,J,wc,K]
           ·obtain f|f|f:=f
            ·linarith only[f11,f,K]
            ·linarith only[b,f10,kI,f,f19,e,f3_1,f6_1,f9,d,l,k]
            ·linarith only[b,f10,f11,f,f19,e,f3_1,f6_1,f9,d,l,k,K]
         ·obtain wd|wd:=lt_or_ge x7 1
          ·linarith only[f33,j,g,k,J,wd]
          ·linarith only[b,f10,jW,f19,e,f35,f37,f3_1,f6_1,f9,d,l,k,wd]
        ·obtain L|L:=lt_or_ge t 3
         ·linarith only[f13,f6,d,L]
         ·obtain wJ|wJ:=lt_or_ge x1 3
          ·obtain we|we:=lt_or_ge x5 2
           ·linarith only[f34_1,L,we]
           ·linarith only[b,f10,jW,kI,c,f3,e,f34,f4_1,f6_1,f9,wJ,we]
          ·obtain wf|wf:=lt_or_ge t 4
           ·obtain wg|wg:=lt_or_ge x5 2
            ·linarith only[f34_1,L,wg]
            ·linarith only[f34,wf,wg]
           ·obtain wh|wh:=lt_or_ge x1 4
            ·linarith only[b,f10,jW,kI,c,e,f3_1,f6_1,f9,g2_1,wf,wh]
            ·linarith only[b,f10,f13,jW,kI,f19,e,f3_1,f4_1,f9,wh]
        ·obtain f|f|f:=f
         ·obtain wi|wi:=lt_or_ge x1 2
          ·linarith only[b,f10,kI,f,c,f3_1,f6_1,f9,d,g2_1,k,wi]
          ·linarith only[b,f10,f13,kI,f,c,f3_1,f4,f9,d,wi]
         ·obtain wj|wj:=lt_or_ge x1 2
          ·linarith only[b,f10,kI,f,c,e,f3_1,f6_1,f9,g2_1,k,wj]
          ·linarith only[b,f10,f13,kI,f,f19,e,f3_1,f9,d,wj]
         ·linarith only[b,f10,f13,f,c,e,f4_1,f6_1,f9,d,k]
        ·linarith only[b,f10,f13,jW,kI,f19,e,f4_1,f9,d]
        ·linarith only[f19,d]
        ·linarith only[c,d]
 ·obtain c|c:=c
  ·obtain u|u:=lt_or_ge x5 1
   ·linarith only[b,f10,f111,f114_1,f13,oK,jW,f19,c,f5,f9,u]
   ·obtain wK|wK:=lt_or_ge x7 1
    ·linarith only[b,f10,jW,f19,c,e,f34,f5,f6_1,f9,g8_1,u,wK]
    ·obtain M|M:=lt_or_ge x3 0
     ·obtain N|N:=lt_or_ge x4 2
      ·linarith only[f12_1,f19,e,f33_1,f34,f6_1,f8,u,M,N]
      ·obtain O|O:=lt_or_ge x5 2
       ·linarith only[f12_1,f13,f33,f34_1,f6,f8,M,N,O]
       ·obtain wL|wL:=lt_or_ge x7 2
        ·linarith only[f33,f34,g8_1,N,O,wL]
        ·obtain v|v:=lt_or_ge ρ (-2)
         ·obtain wM|wM:=lt_or_ge x3 (-1)
          ·obtain wN|wN:=lt_or_ge x1 4
           ·linarith only[f13,f19_1,e,f8,g2_1,v,wN]
           ·obtain wk|wk:=lt_or_ge x5 3
            ·linarith only[f13,f19,e,f34_1,f6,f8,v,wk]
            ·linarith only[b,f10,f13,jW,f19_1,e,f34,f4_1,f6_1,f8,f9,wk]
          ·linarith only[f12,v,wM]
         ·linarith only[b,f10,f13,jW,f19_1,c,f34,f4_1,f6_1,f9,O,v]
     ·linarith only[b,f10,f12,f13,jW,f19_1,c,f34,f4_1,f6_1,f9,u,M]
  ·obtain wl|wl:=lt_or_ge t 1
   ·linarith only[b,f10,f13,oK,jW,f19,e,f5,f6,f9,wl]
   ·obtain wm|wm:=lt_or_ge x1 1
    ·linarith only[b,f10,jW,c,f3,e,f4_1,f6_1,f8,f9,wl,wm]
    ·obtain wn|wn:=lt_or_ge t 2
     ·linarith only[b,f10,f111,f13,jW,c,e,f3_1,f9,g9,gC,wm,wn]
     ·obtain wo|wo:=lt_or_ge x1 2
      ·linarith only[b,f10,jW,c,e,f3_1,f6_1,f9,g2_1,g9,gC,wn,wo]
      ·obtain wp|wp:=lt_or_ge t 3
       ·linarith only[b,f10,f111,f13,jW,c,e,f3_1,f9,g9,gC,wo,wp]
       ·linarith only[b,f10,f13,jW,c,e,f4_1,f6_1,f8,f9,wp]
 ·obtain c|c:=c
  ·obtain wq|wq:=lt_or_ge x5 1
   ·linarith only[b,f10,f111,f114_1,f13,oK,jW,f19,c,f5,f9,wq]
   ·obtain wr|wr:=lt_or_ge x3 0
    ·obtain ws|ws:=lt_or_ge x4 2
     ·linarith only[f12_1,e,f33_1,f8,wr,ws]
     ·linarith only[b,f10,f13,jW,f19_1,e,f33,f4_1,f8,f9,ws]
    ·linarith only[b,f10,f12,f13,jW,f19_1,c,f34,f4_1,f6_1,f9,wq,wr]
  ·obtain wt|wt:=lt_or_ge t 1
   ·linarith only[b,f10,f13,oK,jW,e,f5,f6,f9,g9,gC,wt]
   ·linarith only[b,f10,f13,jW,c,e,f4_1,f6_1,f9,g9,gC,wt]
lemma iv9{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=181852*((8*a+20*ρ-8*τ))+2545184*(H)-365911*(y)-2545166*(τ)+3463630*(Ce 2 τ)+107903*(i)+426875*(m)-1088896*((a%2))+0:=by
 have e:=ivl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dzq s d b c)
 linarith only[e]
lemma iKR{j:ℕ}(d:2<=j):
 a9E ⟨181852,2545184,0,-365911,-2545166,3463630,0⟩ bmx 2 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=iv5 s c b d
  norm_num[bmx,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iv6 s c b d
  norm_num[bmx,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iv7 s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[bmx,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iv8 s c b d
  norm_num[bmx,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iv9 s c b d
  norm_num[bmx,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma iK1{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(e:4*U<=W+n0+n1)
 (paid:bmx.total
  ((⟨181852,2545184,0,-365911,-2545166,3463630,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado bmx
   3999979 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[bmx,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,e]
