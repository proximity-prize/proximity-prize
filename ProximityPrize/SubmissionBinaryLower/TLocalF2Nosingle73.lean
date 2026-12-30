import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
local notation "OC" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s OX (_m 8 OB)))
private abbrev _q1:=(_p (_s (_a (_n 7) (_m 8 OB)) OX))
private abbrev _q2:=(_p (_s Xr (_m 2 UC)))
private abbrev _q3:=(_p (_s (_a (_n 1) (_m 2 UC)) Xr))
private abbrev _q4:=(_p (_s (_a (_s (_s (_m 2 Os) Qh) (_m 4 Rw)) (_m 3 QX)) SQ))
private abbrev _q5:=(_p (_a AKP QX))
private abbrev _q6:=(_p (_s QX SQ))
private abbrev _q7:=(_p (_s (_s OK QN) (_m 2 lA)))
private abbrev _q8:=(_p (_g (_s (_s OK QN) (_m 2 lA))))
private abbrev _q9:=(_p (_s (_n 1) QN))
private abbrev ANZ:=(_p (_a ADV (_n 1)))
private abbrev ARF:=(_p (_s OX (_n 4)))
private abbrev AYH:=(_p (_s OX (_m 4 Xw)))
private abbrev ASB:=(_p (_g (_s OX (_m 4 Xw))))
private abbrev AYn:=(_p (_s (_a (_s (_s (_m 1 AHv) AMz) Os) OK) Qh))
private abbrev AXq:=(_p (_g (_s (_a (_s (_s (_m 1 AHv) AMz) Os) OK) Qh)))
private abbrev AeA:=(_p (_s (_a ADV AHv) (_m 2 AIy)))
private abbrev Ae6:=(_p (_s AHv (_m 2 AIy)))
private abbrev AY3:=(_p (_a (_s (_n 1) AHv) (_m 2 AIy)))
private abbrev AkQ:=(OM (_p (_s QN (_n 1))) (OM (_p (_s QX (_n 1))) (OM (_p (_s (_n 1) Xr)) (OM (_p (_s Xr (_n 3))) (_p (_s AKP (_n 2)))))))
private abbrev AfZ:=(OM (_p (_g QN)) (OM (_p (_s (_n 2) OK)) (OM (_p (_s Xr (_n 2))) (OM (oG (_p (_s QX (_n 1))) (_p (_g Xr))) (_p (_s AKP (_n 2)))))))
private abbrev AmO:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 24 Os) (_m 6 OK)) (_m (-6) QN)) (_m (-14) Qh)) (_m (-4) OX)) (_m 56 QX)) (_m (-15) SQ)) (_m (-39) Rw)) (_m 4 (_m 1 ADV))) (_m 3 (_m 2 UC))) (_m 4 (_m 8 OB))) (_m 2 AKP))))
private abbrev AtP:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 22 Os) (_m 11 OK)) (_m 2 QN)) (_m (-14) Qh)) (_m (-8) OX)) (_m 56 QX)) (_m (-11) SQ)) (_m (-44) Rw)) (_m 8 (_m 1 ADV))) (_m 4 (_m 2 UC))) (_m 7 (_m 8 OB))) (_m 3 AKP))))
private abbrev AvI:=(OM (_p (_g Rw)) (_p (_s QN (_n 1))))
private abbrev Ay3:=(OM (_p (_s (_n 2) OK)) (OM (_p (_g QN)) (OM (_p (_s Xr (_n 1))) (OM (_p (_s QX (_n 1))) (_p (_s AKP (_n 3)))))))
private abbrev A1w:=(OM (_p (_g Rw)) (oG (_p (_s OK (_n 2))) (_p (_g Qh))))
private abbrev AwK:=(OM (_p (_a (_s (_a (_m 1 ADV) Os) OK) Qh)) (_p (_s (_a (_s (_m 1 ADV) Os) OK) Qh)))
private abbrev BA5:=(OM (_p (_s Os (_n 1))) (OM (_p (_s (_n (-1)) Os)) (OM (_p (_s OK (_n 2))) (OM (_p (_g OK)) (OM (_p (_s Qh (_n 1))) (OM (_p (_s (_n (-1)) Qh)) (OM (_p (_s QX (_n 1))) (_p (_s AKP (_n 2))))))))))
private abbrev BB7:=(OM (_p (_s (_a Qh OK) (_m 2 OX))) (_p (_s (_a OK QX) (_m 2 OX))))
private abbrev BE7:=(OM (_p (_s (_a OK QX) Qh)) (oG (_p (_a (_s (_s Qh (_m 2 OX)) Xr) OK)) (_p (_s (_a (_a (_g Qh) (_m 2 OX)) Xr) OK))))
private abbrev BJ9:=(_p (_s (_a (_a (_s (_a (_m 4 OX) (_m 4 OK)) (_m 2 QN)) (_m 5 QX)) (_n 2)) (_m 5 Qh)))
private abbrev BNo:=(OM (_p (_g Rw)) (oG (_p (_s Xr (_n 1))) (_p (_s (_n 1) Xr))))
section ProofsTLocalF2Nosingle73
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem SGF (K4:g=4→e=1) (ft:Frame 2 0 i b v k r e w g a z u n D):
  0<=6*k+3*r+1*e-4*w-2*g+12*i-2*b-11*v+1*(a-a%2)+3*(g-g%8):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0:0<=i:=by omega
 have h2:0<=b:=by omega
 have h5:0<=e:=by omega
 have h7:0<=r:=by omega
 have h8:0<=k+i:=by omega
 have h9:0<=2*k-w-4*v+3*i-b:=by omega
 have TD:0<=a:=by omega
 have yR:0<=g-8*(g/8)/\ 0<=7+8*(g/8)-g:=by omega
 have Zl:0<=a-2*(a/2)/\ 0<=1+2*(a/2)-a:=by omega
 have Wr:0<=g/\ 0<= -(g):=by omega
 have W3:0<=r+i-w:=by omega
 by_contra! neg73
 have KG:0<= -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))):=OC neg73
 exact AMY 12 5 [g,(g/8),k,r,e,w,i,b,v,(a/2),a] [(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 Os) (_m 3 OK)) (_m 1 QN)) (_m (-4) Qh)) (_m (-2) OX)) (_m 12 QX)) (_m (-2) SQ)) (_m (-11) Rw)) (_m 1 (_m 2 UC))) (_m 3 (_m 8 OB))))),(_p QX),(_p Xr),_q0,_q1,_q2,_q3,(_p OX),(_p (_g OX)),(_p SQ),(_p (_s (_a OK QX) Qh)),(_p QN),(_p OK),(_p (_a Os QX)),_q4] (_C 9 (-1) (_W 0x2111c62) (_C 1 (-1) (_W 0x3911c44) (_W 0x15f1c6403008a8486828cec848))) 15 ⟨KG,h0,TD,yR.1,yR.2,Zl.1,Zl.2,Wr.1,Wr.2,h2,W3,h5,h7,h8,h9⟩ (by decide+kernel);rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0:0<=i:=by omega
 have h2:0<=b:=by omega
 have h3:0<=v:=by omega
 have h5:0<=e:=by omega
 have h9:0<=2*k-w-4*v+3*i-b:=by omega
 have TD:0<=a:=by omega
 have yR:0<=g-4*(g/4)/\ 0<= -(g-4*(g/4)):=by omega
 have Zl:0<=g-8*(g/8)/\ 0<=7+8*(g/8)-g:=by omega
 have vX:0<=a-2*(a/2)/\ 0<=1+2*(a/2)-a:=by omega
 have Pb:0<=g-4:=by omega
 have h24:0<=r-g:=by omega
 have h27:0<=r+i-w \/0<=w-2*g-a+r/\ 0<= -w+2*g+a-r:=by omega
 have ng: 0<= g-5 \/ 0<= e-1 := by clear * - K4 ge;omega
 by_contra! neg73
 have KG:0<= -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))):=OC neg73
 obtain Tj|Tj:=lt_or_ge (a/2) 0;linarith only[TD,vX,Tj];obtain mZ|mZ:=lt_or_ge (g/8) 0;linarith only[Zl,Pb,mZ];obtain h27|h27:=h27;linarith only[KG,h0,h2,h24,h27,h3,h5,h9,Tj,mZ];rcases ng with ng|ng;obtain SX|SX:=lt_or_ge (g/4) 2;linarith only[yR,SX,ng];linarith only[KG,h0,yR,Zl,vX,h2,h24,h27,h3,h5,h9,SX];linarith only[KG,h0,vX,h2,h24,h27,h3,h9,mZ,ng]
 have h0:0<=i:=by omega
 have h1:0<=i-b:=by omega
 have h2:0<=b:=by omega
 have h3:0<=v:=by omega
 have h4:0<=1-i-v:=by omega
 have h5:0<=e:=by omega
 have h6:0<=1-e:=by omega
 have h7:0<=r:=by omega
 have h8:0<=k+i:=by omega
 have h9:0<=2*k-w-4*v+3*i-b:=by omega
 have TD:0<=a:=by omega
 have UJ:0<=r-e-2*((r-e)/2)/\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have yR:0<=g-4*(g/4)/\ 0<= -(g-4*(g/4)):=by omega
 have Zl:0<=g-8*(g/8)/\ 0<=7+8*(g/8)-g:=by omega
 have vX:0<=a-2*(a/2)/\ 0<=1+2*(a/2)-a:=by omega
 have Pb:0<=g-4:=by omega
 have h24:0<=k-r+w/\ 0<= -(k-r+w):=by omega
 have h27:0<= -v \/0<=r-2:=by omega
 have ng: 0<= g-5 \/ 0<= e-1 := by clear * - K4 ge;omega
 by_contra! neg73
 have KG:0<= -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))):=OC neg73
 obtain Tj|Tj:=lt_or_ge (a/2) 0;linarith only[TD,vX,Tj];obtain mZ|mZ:=lt_or_ge (g/8) 0;linarith only[Zl,Pb,mZ];rcases ng with ng|ng;obtain SX|SX:=lt_or_ge (g/4) 2;linarith only[yR,SX,ng];obtain hh5|hh5:=lt_or_ge (g/8) 1;linarith only[yR,Zl,SX,hh5];obtain hh6|hh6:=lt_or_ge (g/4) 4;linarith only[KG,h0,yR,h2,h24,h5,h7,h8,h9,Tj,hh5,hh6];obtain hh7|hh7:=lt_or_ge (g/8) 2;linarith only[yR,Zl,hh6,hh7];linarith only[KG,h0,Zl,h2,h24,h5,h7,h8,h9,Tj,hh7];obtain SX|SX:=lt_or_ge ((r-e)/2) 0;linarith only[UJ,h6,h7,SX];obtain hh6|hh6:=lt_or_ge k 1;obtain hh7|hh7:=lt_or_ge i 1;linarith only[UJ,h2,h24,h3,h9,SX,hh6,hh7,ng];obtain hh8|hh8:=lt_or_ge k 0;linarith only[UJ,h2,h24,h3,h4,h9,SX,hh8,ng];obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[KG,h1,yR,h24,h4,h9,Tj,mZ,hh7,hh8,hh9,ng];obtain vB|vB:=lt_or_ge (g/8) 1;linarith only[yR,Zl,vB,hh9];linarith only[KG,h1,Zl,h24,h4,h9,Tj,vB,hh7,hh8,ng];obtain h27|h27:=h27;obtain hh8|hh8:=lt_or_ge (g/4) 2;linarith only[KG,h0,h1,yR,h24,h27,h9,Tj,mZ,hh6,hh8,ng];obtain hh9|hh9:=lt_or_ge (g/8) 1;linarith only[yR,Zl,hh8,hh9];linarith only[KG,h0,h1,Zl,h24,h27,h9,Tj,hh6,hh9,ng];obtain hh8|hh8:=lt_or_ge ((r-e)/2) 1;linarith only[UJ,h27,h6,hh8];obtain hh9|hh9:=lt_or_ge g 5
 linarith only[KG,h0,UJ,h2,h24,h9,Tj,mZ,hh6,hh8,hh9,ng];obtain vB|vB:=lt_or_ge (g/4) 2;linarith only[yR,vB,hh9];obtain AGi|AGi:=lt_or_ge (g/8) 1;linarith only[yR,Zl,vB,AGi];linarith only[KG,h0,UJ,Zl,h2,h24,h9,Tj,AGi,hh6,hh8,ng]
 have h0:0<=i:=by omega
 have h1:0<=i-b:=by omega
 have h2:0<=b:=by omega
 have h3:0<=v:=by omega
 have h4:0<=1-i-v:=by omega
 have h5:0<=e:=by omega
 have h9:0<=2*k-w-4*v+3*i-b:=by omega
 have TD:0<=a:=by omega
 have Qr:0<=z:=by omega
 have yR:0<=g-4*(g/4)/\ 0<= -(g-4*(g/4)):=by omega
 have Zl:0<=g-8*(g/8)/\ 0<=7+8*(g/8)-g:=by omega
 have vX:0<=a-2*(a/2)/\ 0<=1+2*(a/2)-a:=by omega
 have Vd:0<=1*u-z-k+r-w/\ 0<= -(1*u-z-k+r-w):=by omega
 have Wr:0<=u-2*(u/2)/\ 0<=1-u+2*(u/2):=by omega
 have Pb:0<=g-4:=by omega
 have YH:0<=z/\ 0<= -(z):=by omega
 have h24:0<=w-2*g-a+r/\ 0<= -(w-2*g-a+r):=by omega
 have h25:0<=2*r+i-4*v-w:=by omega
 have h26:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h27:0<= -v \/0<=a-1/\ 0<=1-a:=by omega
 have ng: 0<= g-5 \/ 0<= e-1 := by clear * - K4 ge;omega
 by_contra! neg73
 have KG:0<= -1-((6)*k+(3)*r+(1)*e+(-4)*w+(-2)*g+(12)*i+(-2)*b+(-11)*v+(1)*(2*(a/2))+(3)*(8*(g/8))):=OC neg73
 obtain Tj|Tj:=lt_or_ge (a/2) 0;linarith only[TD,vX,Tj];obtain mZ|mZ:=lt_or_ge (g/8) 0;linarith only[Zl,Pb,mZ];obtain hh2|hh2:=lt_or_ge r 3;linarith only[TD,Pb,h24,h25,h3,h4,hh2];rcases ng with ng|ng;obtain hh6|hh6:=lt_or_ge (g/4) 2;linarith only[yR,hh6,ng];obtain hh7|hh7:=lt_or_ge (g/8) 1;linarith only[yR,Zl,hh6,hh7];linarith only[KG,h0,TD,Zl,h2,h24,h25,h3,h5,h9,Tj,hh7];obtain SX|SX:=lt_or_ge (u/2) 2;linarith only[KG,h0,TD,Qr,Vd,Wr,h2,Pb,h24,h3,h9,Tj,mZ,SX,ng];obtain hh5|hh5:=lt_or_ge w 5;linarith only[KG,h0,TD,Vd,Wr,h2,Pb,YH,h24,h9,Tj,mZ,SX,hh5,ng];obtain hh6|hh6:=lt_or_ge k 3;obtain hh7|hh7:=lt_or_ge i 1;linarith only[h2,h3,h9,hh5,hh6,hh7];obtain hh8|hh8:=lt_or_ge k 2;linarith only[Vd,Wr,h2,YH,h3,h4,h9,hh2,SX,hh8];obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[KG,yR,vX,h24,h26,h4,h9,mZ,hh2,hh7,hh8,hh9,ng];linarith only[KG,TD,yR,Zl,h2,h24,h3,h4,h9,Tj,hh6,hh9,ng];obtain hh7|hh7:=lt_or_ge (u/2) 3;obtain hh8|hh8:=lt_or_ge v 1;obtain hh9|hh9:=lt_or_ge (g/4) 2;linarith only[KG,h0,h1,Qr,yR,vX,Vd,Wr,h24,Tj,mZ,hh6,hh7,hh8,hh9,ng];linarith only[KG,h0,TD,Qr,yR,Zl,Vd,Wr,h2,h24,h3,h9,Tj,hh7,hh9,ng];linarith only[KG,h0,TD,Qr,Vd,Wr,h2,h24,h25,h9,Tj,mZ,hh7,hh8,ng];obtain hh8|hh8:=lt_or_ge w 6
 linarith only[KG,h0,h1,TD,Vd,Wr,YH,h24,h25,Tj,mZ,hh2,hh7,hh8,ng];obtain hh9|hh9:=lt_or_ge g 5;obtain h27|h27:=h27;linarith only[KG,h1,Vd,Wr,YH,h26,h27,Tj,mZ,hh6,hh7,hh8,hh9,ng];obtain AGi|AGi:=lt_or_ge i 1;linarith only[h24,h26,h27,AGi,hh8,hh9,ng];linarith only[KG,h1,vX,h24,h25,h27,h4,mZ,AGi,hh6,hh9,ng];obtain vB|vB:=lt_or_ge (g/4) 2;linarith only[yR,vB,hh9];obtain AGi|AGi:=lt_or_ge (g/8) 1;linarith only[yR,Zl,vB,AGi];linarith only[KG,h0,TD,Zl,h2,h24,h26,h3,h9,Tj,AGi,ng]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Nosingle73
section ProofsTLocalF2Final73
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Final73
section ProofsTLocalShort72
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalShort72
section ProofsTLocalF2Wide73
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem SGG (mid:Mid72 i k r e w g a y) (ft:Frame 2 0 i b v k r e w g a z u n D):
  0<=24*k+6*r-6*e-14*w-4*g+56*i-15*b-39*v+4*D+3*(a-a%2)+4*(g-g%8)+2*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=mid;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0:0<=i:=by omega
 have h1:0<=i-b:=by omega
 have h3:0<=v:=by omega
 have h6:0<=1-e:=by omega
 have h7:0<=r:=by omega
 have h8:0<=k+i:=by omega
 have h9:0<=2*k-w-4*v+3*i-b:=by omega
 have TD:0<=a:=by omega
 have Qr:0<=r-e-2*((r-e)/2)/\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have yR:0<=g-8*(g/8)/\ 0<=7+8*(g/8)-g:=by omega
 have Zl:0<=a-2*(a/2)/\ 0<=1+2*(a/2)-a:=by omega
 have Qe:0<=D+1:=by omega
 have Wr:0<=g/\ 0<= -(g):=by omega
 have W3:0<=r+i-w:=by omega
 have YH:0<= -v \/0<=r-2/\ 0<= -w:=by omega
 have h24:0<=1*D+k-r+w \/0<=1*D-k+r-w:=by omega
 have K2:0<=y+i:=by exact mi0
 have K7: 0<= k-1 \/ 0<= -1-k \/ 0<= r-2 \/ 0<= -r \/ 0<= w-1 \/ 0<= -1-w \/ 0<= i-1 \/ 0<= y-2 := by clear * - mi4 g0 ii;omega
 by_contra! neg73
 have KG:0<= -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y):=OC neg73
 exact AMY 12 5 [g,(g/8),k,r,e,w,i,b,v,(a/2),a,(0:ℤ),((r-e)/2),D,y] [AmO,(_p QX),_q6,(_p Xr),_q7,_q8,_q0,_q1,_q2,_q3,ANZ,(_p OX),(_p (_g OX)),(_p (_s (_a OK QX) Qh)),A1w,AwK,(_p Rw),_q9,(_p OK),(_p (_a Os QX)),_q4,_q5,BA5] (_C 9 (-1) (_W 0x211bca3) (_C 1 (-1) (_W 0x1c8ce303f) (_C 12 (-1) (_W 0x43800be5) (_J 15 (_J 14 (_C 2 0 (_W 0x3901416844840931e0929090fe241500) (_C 12 0 (_W 0x2340a8ad0890b12290ec08827650b02e00) (_W 0x72968448405208ea08494d49280e00))) (_W 0x2bc5fc7074721d8049d11a0f44684f2e0963848)) (_J 22 (_W 0x4483f8e0e8310c87643c46880683fa92e0983848) (_J 22 (_W 0x10a0b422058040900643cd25362420) (_J 22 (_W 0x2be3822024221c91106609414721fd43f028) (_J 22 (_W 0xcd07f1c1d01e190ec1898d100d07e744b843048) (_J 22 (_W 0x568444404092881e09210913c1d00) (_J 22 (_W 0xcd07f1c1d01e190ec08b0d11aa744b865048) (_J 22 (_W 0x5282f8e0883f08872490cc12828e6891a928) (_W 0x521684404810c948025243f09680e00)))))))))))) 23 ⟨KG,h0,h1,TD,Qr.1,Qr.2,yR.1,yR.2,Zl.1,Zl.2,Qe,Wr.1,Wr.2,W3,YH,h24,h3,h6,h7,h8,h9,K2,K7⟩ (by decide+kernel);rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0:0<=i:=by omega
 have h1:0<=i-b:=by omega
 have h2:0<=b:=by omega
 have h3:0<=v:=by omega
 have h5:0<=e:=by omega
 have h6:0<=1-e:=by omega
 have h9:0<=2*k-w-4*v+3*i-b:=by omega
 have TD:0<=a:=by omega
 have Qr:0<=z:=by omega
 have UJ:0<=r-e-2*((r-e)/2)/\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have yR:0<=g-4*(g/4)/\ 0<= -(g-4*(g/4)):=by omega
 have Zl:0<=g-8*(g/8)/\ 0<=7+8*(g/8)-g:=by omega
 have vX:0<=a-2*(a/2)/\ 0<=1+2*(a/2)-a:=by omega
 have Vd:0<=1*u-z-k+r-w/\ 0<= -(1*u-z-k+r-w):=by omega
 have Qe:0<=D+u-2*(u/2):=by omega
 have Wr:0<=u-2*(u/2)/\ 0<=1-u+2*(u/2):=by omega
 have W3:0<=D+1:=by omega
 have Pb:0<=g-4:=by omega
 have YH:0<=z/\ 0<= -(z):=by omega
 have h23:0<= -v \/0<=e-1:=by omega
 have h24:0<=r-g:=by omega
 have h25:0<=w+r-2*g \/0<=r+i-2*g:=by omega
 have h27:0<=r+i-w \/0<=w-2*g-a+r/\ 0<= -w+2*g+a-r:=by omega
 have h28:0<=2*r+i-w:=by omega
 have K2:0<=y+i:=by exact mi0
 have K3: 0<= -e \/ 0<= 2-r \/ 0<= a-2 \/ 0<= i-1 /\ 0<= -a \/ 0<= y-2 := by clear * - mi1 ge ii an eu;omega
 have K5: 0<= 2-r \/ 0<= -e \/ 0<= a-1 \/ 0<= i-1 \/ 0<= y-3 := by clear * - mi2 ge ii an eu;omega
 have K6: 0<= e-1 \/ 0<= i-1 \/ 0<= 1-a \/ 0<= a-3 \/ 0<= y-2 := by clear * - mi3 ii en;omega
 by_contra! neg73
 have KG:0<= -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y):=OC neg73
 exact AMY 14 6 [g,(g/8),k,r,e,w,i,b,v,(a/2),a,(g/4),((r-e)/2),D,y,u,(u/2),z] [AmO,(_p QX),_q6,(_p Xr),(_p AMz),_q7,_q8,AYH,ASB,_q0,_q1,_q2,_q3,AYn,AXq,AeA,Ae6,AY3,(_p SQ),ANZ,ARF,(_p AMz),(_p (_g AMz)),AvI,(_p (_s OK OX)),BB7,BE7,(_p (_s (_a (_m 2 OK) QX) Qh)),(_p Rw),(_p QN),_q9,_q4,_q5,AfZ,Ay3,AkQ] (_C 9 (-1) (_W 0x1097e08e3) (_C 1 (-1) (_W 0xe48704f057) (_J 26 (_J 25 (_C 12 1 (_W 0x421f9460de6) (_C 5 2 (_W 0x392b422c202844f546642487281600) (_C 2 1 (_W 0x10a01190b422c208804af20d4828ce980) (_J 33 (_C 15 1 (_W 0x29094b422a2020297506a6a44749281600) (_C 16 0 (_W 0x1080bf08f) (_C 13 (-1) (_J 23 (_C 11 1 (_W 0x2341206a2d08a8808cc125519d919a9b51d00) (_W 0x11a0fe2a20202974a406a4474a4c280600)) (_Z 23 33)) (_W 0x29ab422a20202974a404b7280600)))) (_J 33 (_W 0x208e30a7) (_J 33 (_C 9 0 (_W 0x843f0a7067) (_C 11 1 (_W 0x11a11590b50202804f48724574a4a280e00) (_W 0x11a1111c202844f4a406a4474a4c280600))) (_J 33 (_W 0x2b4228380405089e9094c490e520) (_C 0 4 (_C 16 0 (_W 0xe40524a0be3822512e412598470a29690fc4824d44b028) (_W 0x7212921684504810490e5a72424470a680e00)) (_C 11 1 (_W 0x148107047) (_C 12 3 (_W 0x42122f9421c06) (_W 0x73a28242804f48724474c4a281600))))))))))) (_W 0x568458405089e9084c48490e51d00)) (_C 12 1 (_W 0x42239460de6) (_C 16 0 (_J 33 (_W 0x2b4a7c70a4948010ea4983912b90544698d08e340485463068) (_J 33 (_W 0x208e30a7) (_J 33 (_W 0x2b4a7c769c008750522983912b90544698d0160fc68d463068) (_J 33 (_W 0x2343257c70449b8443d01230c63828e5e43f48c8886928) (_J 34 (_W 0x209e30a7) (_J 34 (_W 0x2b4a7c70a4548011ea4983912b90544698d08e340485477068) (_J 34 (_W 0x2343257c704462225e80918631c1472f21fa464b443028) (_J 34 (_W 0x39092be382232c225c80d166615028a5a43f0849a928) (_W 0x2343257c7044629e80918631c1472f21fa464443443028))))))))) (_C 2 2 (_W 0x8d0c80a2b422c20892f3494b2a48488f180) (_C 5 5 (_J 23 (_W 0x4481d1495a116129a90ecd237850b07600) (_C 11 1 (_W 0x19f1c34111fa0141fc7990ec1f8531ac14de93522e09a3848) (_W 0x229e584c1cb533a790ec0e9c1322a10340898d2531dc102e09a3848))) (_C 9 0 (_C 11 1 (_W 0x5202060de0be3047) (_C 1 0 (_W 0x1c84a1e203f) (_W 0x2b58242c202844f5e627044f281600))) (_J 35 (_C 16 1 (_W 0x3900452d6a0405089e90e494b490e49281600) (_C 15 4 (_W 0x12a074149e4af8f221e8091863115c28e4c6a464b437028) (_C 5 6 (_W 0xc30222f4fa8bf8e409643b4cb2243508966b122e09a3848) (_C 2 3 (_C 6 0 (_W 0x128080771244f097) (_W 0x22d030216a0405089ebcc4e089e520)) (_C 11 1 (_W 0x2f4021f910285a254100c9a23a715812ea481e00) (_C 1 0 (_W 0x1c84a5e203f) (_W 0x2b543034202844f5e627044f281600))))))) (_J 35 (_W 0x21810b44590405089ebcc4e089e520) (_J 35 (_W 0x843f0bf05f) (_J 35 (_C 2 3 (_C 16 1 (_W 0x3931296b4428202844f48724a5a44749281600) (_W 0xa40908b0a2b442820892f10b0a082a08088f180)) (_C 9 1 (_C 12 2 (_J 23 (_C 11 1 (_W 0x1fa2640ea050120b5021f8907669c24c89450b07600) (_W 0x52023f9421c06)) (_C 11 1 (_W 0x38e3902045144703c1fc7990ec1f8f31ac3ce893f22e09a3848) (_W 0x52023f9421c06))) (_C 5 7 (_W 0x27c1689103aafe39cac8761979c34378d22e09a3848) (_C 0 5 (_W 0x8400203811c21cc5) (_C 11 1 (_W 0x14813f047) (_C 1 0 (_W 0x1c84a6e203f) (_W 0x2b583034202844f5e627044f281600)))))) (_C 3 4 (_W 0x1c88d0a2b502029740526246f8a280e00) (_C 0 4 (_W 0x1c8c80e085a81014227a23a7044f281600) (_C 11 1 (_W 0x148137047) (_C 12 3 (_W 0x4212479421c06) (_W 0xe587068405009eb4c4e094c4a281600))))))) (_C 4 0 (_W 0x3101810b442c2975e627044f281e00) (_C 0 4 (_W 0x1c8080b1a010b442c2974474e0eca281e00) (_C 11 1 (_W 0x148127047) (_C 12 3 (_W 0x42123f9421c06) (_W 0xe586050585009eb4c4e094c4a281e00))))))))))))))))) 36 ⟨KG,h0,h1,TD,Qr,UJ.1,UJ.2,yR.1,yR.2,Zl.1,Zl.2,vX.1,vX.2,Vd.1,Vd.2,Qe,Wr.1,Wr.2,h2,W3,Pb,YH.1,YH.2,h23,h24,h25,h27,h28,h3,h5,h6,h9,K2,K3,K5,K6⟩ (by decide+kernel)
 have h0:0<=i:=by omega
 have h1:0<=i-b:=by omega
 have h2:0<=b:=by omega
 have h3:0<=v:=by omega
 have h6:0<=1-e:=by omega
 have h7:0<=r:=by omega
 have h8:0<=k+i:=by omega
 have h9:0<=2*k-w-4*v+3*i-b:=by omega
 have TD:0<=a:=by omega
 have UJ:0<=r-e-2*((r-e)/2)/\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have Zl:0<=g-8*(g/8)/\ 0<=7+8*(g/8)-g:=by omega
 have vX:0<=a-2*(a/2)/\ 0<=1+2*(a/2)-a:=by omega
 have Pb:0<=g-4:=by omega
 have h24:0<=k-r+w/\ 0<= -(k-r+w):=by omega
 have h29:0<=r+i-g+1*D:=by omega
 have K2:0<=y+i:=by exact mi0
 have K3: 0<= -e \/ 0<= 2-r \/ 0<= a-2 \/ 0<= i-1 /\ 0<= -a \/ 0<= y-2 := by clear * - mi1 ge ii an eu;omega
 by_contra! neg73
 have KG:0<= -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y):=OC neg73
 exact AMY 12 5 [g,(g/8),k,r,e,w,i,b,v,(a/2),a,(0:ℤ),((r-e)/2),D,y] [AmO,(_p QX),_q6,(_p Xr),_q7,_q8,_q0,_q1,_q2,_q3,(_p SQ),ARF,(_p (_a (_s Os OK) Qh)),(_p (_g (_a (_s Os OK) Qh))),(_p (_a (_s (_a OK QX) OX) (_m 1 ADV))),(_p Rw),_q9,(_p OK),(_p (_a Os QX)),_q4,_q5,AfZ] (_C 9 (-1) (_W 0x2119ca3) (_C 1 (-1) (_W 0x1c8be303f) (_C 12 (-1) (_W 0x43800ae5) (_C 6 0 (_C 4 0 (_W 0x6296844840500ae84808ae51d00) (_C 2 0 (_W 0x2500280c1a504a4) (_C 12 0 (_W 0x910666fe383a390ec9788d01e0ffa8b869048) (_J 21 (_Z 26 21) (_J 21 (_W 0x424810e4) (_J 21 (_C 9 0 (_W 0x843f05f04f) (_W 0x31216b4820294474240457280600)) (_J 21 (_Z 25 21) (_W 0x216b422024294474240457280e00)))))))) (_W 0x538242f8e088c43921a0cc028244709a928))))) 22 ⟨KG,h0,h1,TD,UJ.1,UJ.2,Zl.1,Zl.2,vX.1,vX.2,h2,Pb,h24.1,h24.2,h29,h3,h6,h7,h8,h9,K2,K3⟩ (by decide+kernel)
 have h0:0<=i:=by omega
 have h1:0<=i-b:=by omega
 have h2:0<=b:=by omega
 have h3:0<=v:=by omega
 have h4:0<=1-i-v:=by omega
 have h5:0<=e:=by omega
 have h6:0<=1-e:=by omega
 have h9:0<=2*k-w-4*v+3*i-b:=by omega
 have TD:0<=a:=by omega
 have Qr:0<=z:=by omega
 have UJ:0<=r-e-2*((r-e)/2)/\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have yR:0<=g-4*(g/4)/\ 0<= -(g-4*(g/4)):=by omega
 have Zl:0<=g-8*(g/8)/\ 0<=7+8*(g/8)-g:=by omega
 have vX:0<=a-2*(a/2)/\ 0<=1+2*(a/2)-a:=by omega
 have Vd:0<=1*u-z-k+r-w/\ 0<= -(1*u-z-k+r-w):=by omega
 have Qe:0<=D+u-2*(u/2):=by omega
 have Wr:0<=u-2*(u/2)/\ 0<=1-u+2*(u/2):=by omega
 have W3:0<=D+1:=by omega
 have Pb:0<=g-4:=by omega
 have YH:0<=z/\ 0<= -(z):=by omega
 have h24:0<=w-2*g-a+r/\ 0<= -(w-2*g-a+r):=by omega
 have h25:0<=2*r+i-4*v-w:=by omega
 have h26:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h27:0<= -v \/0<=a-1/\ 0<=1-a:=by omega
 have K2:0<=y+i:=by exact mi0
 have K3: 0<= -e \/ 0<= 2-r \/ 0<= a-2 \/ 0<= i-1 /\ 0<= -a \/ 0<= y-2 := by clear * - mi1 ge ii an eu;omega
 have K5: 0<= 2-r \/ 0<= -e \/ 0<= a-1 \/ 0<= i-1 \/ 0<= y-3 := by clear * - mi2 ge ii an eu;omega
 have K6: 0<= e-1 \/ 0<= i-1 \/ 0<= 1-a \/ 0<= a-3 \/ 0<= y-2 := by clear * - mi3 ii en;omega
 by_contra! neg73
 have KG:0<= -1-((24)*k+(6)*r+(-6)*e+(-14)*w+(-4)*g+(56)*i+(-15)*b+(-39)*v+(4)*(1*D)+(3)*(2*(a/2))+(4)*(8*(g/8))+(2)*y):=OC neg73
 exact AMY 15 7 [g,(g/8),k,r,e,w,i,b,v,(a/2),a,(g/4),((r-e)/2),D,y,u,(u/2),z] [AmO,(_p QX),_q6,(_p Xr),(_p AMz),_q7,_q8,AYH,ASB,_q0,_q1,_q2,_q3,AYn,AXq,AeA,Ae6,AY3,(_p SQ),ANZ,ARF,(_p AMz),(_p (_g AMz)),(_p (_a (_s (_s Qh (_m 2 OX)) Xr) OK)),(_p (_g (_a (_s (_s Qh (_m 2 OX)) Xr) OK))),(_p (_s (_s (_a (_m 2 OK) QX) (_m 4 Rw)) Qh)),BJ9,BNo,(_p Rw),(_p (_s (_s (_n 1) QX) Rw)),(_p QN),_q9,_q4,_q5,AfZ,Ay3,AkQ] (_C 9 (-1) (_W 0x1098e08e3) (_C 1 (-1) (_W 0xe48f04f057) (_C 3 2 (_W 0x4a2781a822090e3) (_C 12 1 (_J 34 (_W 0x42081be6) (_J 34 (_Z 39 34) (_J 34 (_W 0x9156aa96869135446fee) (_J 34 (_C 2 1 (_W 0x72921684544040d08a3e816900ee140) (_C 11 1 (_W 0x5fc70740489505a1149a38098976825122bad51620) (_W 0x72a2239481a820fe10543))) (_C 6 0 (_J 35 (_Z 39 35) (_J 35 (_W 0x42061ce6) (_J 35 (_W 0xb41146bac135446fee) (_J 35 (_Z 41 35) (_C 2 2 (_W 0x10828087e0126082417c43) (_C 0 4 (_C 5 5 (_J 27 (_W 0x4689d2485a1121716ecc2d23f840b07e00) (_W 0x8c2238c6208de6)) (_W 0xb424b464470c09f4e)) (_W 0x625a08847ac13487ea6b))))))) (_C 11 1 (_W 0x2b4078e42d00a090a115d6189c179a520) (_W 0x7262239481a820fe10543))))))) (_C 16 0 (_J 34 (_W 0x2b4a7c70a4948010ea6983c12590544698d08e340485463068) (_J 34 (_Z 39 34) (_J 34 (_W 0x2b4a7c769c008750524983c12590544698d0160fc68d463068) (_J 34 (_W 0x2343257c70449b8443d01250d22c28e5e43f48c8886928) (_J 35 (_Z 39 35) (_J 35 (_W 0x2b4a7c70a4548011ea6983c12590544698d08e340485477068) (_J 35 (_W 0x46864af8e85844bd01250d22c28e5e4772464b443028) (_J 35 (_W 0x2343257c704461844bd01250d22c28e5e43f48c8886928) (_W 0x2343257c7044629e8092869161472f21fa464443443028))))))))) (_C 5 4 (_W 0x1021903456845840110920427242447c908682600) (_C 2 2 (_C 6 0 (_W 0x1280804f1a44f097) (_W 0x6232b256845840d00a3e816900ce92140)) (_C 0 4 (_C 8 0 (_C 5 5 (_W 0x1120ec120e90515a11611bd237c50b07600) (_C 6 0 (_C 2 3 (_C 9 1 (_C 9 0 (_W 0x85842c2279417cc5) (_C 13 (-1) (_J 36 (_C 16 1 (_W 0x10a0a090809730c007e4) (_W 0x42021030b4b08be1300260d)) (_J 36 (_Z 47 36) (_J 36 (_W 0x846f0c705f) (_J 36 (_C 16 1 (_W 0x10a0a090809730c007e4) (_W 0x1081344457185e600212140077)) (_W 0xc4a5a58515a21624c784748df1400e00))))) (_W 0x148894b4b0a2b5020498f16f1400600))) (_W 0x4880d0888eb5020a8453f48ac8486e88ae0)) (_W 0x5dc7584385d1d84cf8f008d60311685585b092871163868)) (_W 0xff28a044b68bf8f321d881308541ac1596917148))) (_W 0x2a40a8b49d1da890758a2333a38294423008)) (_C 11 1 (_W 0x14811f047) (_C 1 0 (_W 0x1c84a2e203f) (_C 5 11 (_W 0xc42f8e23913886a024918850130a1fc087433028) (_C 12 2 (_W 0xd50060b423c5840505a5dc85885a46742410520) (_C 2 6 (_W 0x39192b423c5840d00a3e816900ce9213100) (_C 8 0 (_C 0 10 (_W 0x69c702bc58d71d08f9623859111285450a3564213e1871f438e8) (_C 3 7 (_W 0x58071244e92d08f161314e83a7627cd23f9f01620) (_C 11 2 (_W 0x149157047) (_C 16 7 (_J 34 (_W 0x15a0b5a7c711d49290021d4d307824ca88d31ab94340485463068) (_J 34 (_Z 52 34) (_J 34 (_W 0x15a0b5a7c717d38010ea0a49307824ca88d31a02d32868d463068) (_J 34 (_W 0x11a29abe388e449b8443d02250d22c28e5e447c8886928) (_J 35 (_Z 52 35) (_J 35 (_W 0x15a0b5a7c711d48a90023d4d307824ca88d31ab94340485477068) (_J 35 (_W 0x15a0b5a7c711d48890023d4149260f0499511a63572868d477068) (_J 35 (_W 0x11a29abe388e4461844bd02250d22c28e5e447c8886928) (_W 0x15a0b5a7c711d48812ea0a49307824ca88d31ab94340485477068))))))))) (_C 12 3 (_W 0x21414e18e6) (_C 5 16 (_W 0x8100a1921ab423c584013204272424478908682600) (_C 11 3 (_W 0x45bcb11c5683f7f1c67c87a212921c4288d61a034429ad8f4a803048) (_C 1 1 (_W 0x1c84aee203f) (_C 5 27 (_W 0xc42f8e53913886a024918850130a1fc087433028) (_C 12 6 (_W 0xd50060b453c5840505a5dc85885a46742410520) (_C 2 14 (_W 0x39192b453c5840d00a3e816900ce9213100) (_C 0 22 (_W 0x34e38d71d08f961f8af1633859111285450a3564213e1871f438e8) (_C 11 5 (_W 0x1481af047) (_C 1 2 (_W 0x1c84b4e203f) (_W 0x57c735ec99106b1c392501ce51936a11ceb190460bc38e8))))))))))))))) (_W 0xe335a11c89c435022b92161423e7047437028))))))))))))))) 37 ⟨KG,h0,h1,TD,Qr,UJ.1,UJ.2,yR.1,yR.2,Zl.1,Zl.2,vX.1,vX.2,Vd.1,Vd.2,Qe,Wr.1,Wr.2,h2,W3,Pb,YH.1,YH.2,h24.1,h24.2,h25,h26,h27,h3,h4,h5,h6,h9,K2,K3,K5,K6⟩ (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Wide73
