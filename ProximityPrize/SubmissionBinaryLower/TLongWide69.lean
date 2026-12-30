import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OG" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
local notation "OF" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev K2:_F:=(_p (_s (_s (_n 1) QN) Qh))
private abbrev K3:_F:=(_p (_s (_a (_s (_s (_m 2 OK) SQ) (_m 4 Qh)) (_m 3 QN)) Rw))
private abbrev K4:_F:=(_p (_s (_n 1) QX))
private abbrev K5:_F:=(_p (_s (_s OX QX) (_m 2 UC)))
private abbrev K6:_F:=(_p (_g (_s (_s OX QX) (_m 2 UC))))
private abbrev K7:_F:=(_p (_a OK QN))
private abbrev L6:_F:=(_p (_a Os (_m 8 OB)))
private abbrev L7:_F:=(_p (_a (_s (_s SQ (_m 2 Os)) Xr) OX))
private abbrev L8:_F:=(_p (_g (_a (_s (_s SQ (_m 2 Os)) Xr) OX)))
private abbrev L9:_F:=(_p (_s (_s (_a (_m 2 OX) QN) (_m 4 Qh)) SQ))
private abbrev K8:_F:=(_p (_s (_a (_a (_s (_a (_m 4 Os) (_m 4 OX)) (_m 2 QX)) (_m 5 QN)) (_n 2)) (_m 5 SQ)))
private abbrev K9:_F:=(OM (_p (_a Os (_m 24 OB))) (OM (oG (_p (_a (_m 8 OB) Os)) (oG (_p (_s (_m (-8) OB) Os)) (_p (_s (_s Os (_m 3 Xw)) (_n 1))))) (oG (_p (_a (_m 16 OB) Os)) (oG (_p (_s (_m (-16) OB) Os)) (_p (_s (_s Os (_m 3 Xw)) (_n 1)))))))
private abbrev Kj:_F:=(OM (_p (_a Os (_m 24 OB))) (OM (_p (_s (_a (_m 8 OB) Os) (_n 1))) (OM (_p (_s (_s (_m (-8) OB) Os) (_n 1))) (OM (_p (_s (_m 9 Os) (_m 8 (_a (_s OK OX) SQ)))) (_p (_s (_m 8 (_a (_s OK OX) SQ)) (_m 11 Os)))))))
private abbrev L5:_F:=(OM (_p (_s (_s (_a (_s (_s (_m 3 OX) (_m 2 Os)) Xr) (_m 2 QN)) (_m 3 Qh)) (_n 1))) (_p (_s (_m 3 Xw) Os)))
private abbrev LC:_F:=(_p (_s (_s (_a (_a OB OX) (_m 2 QN)) Os) QX))
private abbrev LI:_F:=(OM (_p (_g Qh)) (oG (_p (_s Xr (_n 1))) (_p (_s (_n 1) Xr))))
private abbrev LL:_F:=(OM (_p (_g QN)) (_p (_g QX)))
private abbrev LP:_F:=(OM (_p (_g Qh)) (_p (_g QX)))
private abbrev LR:_F:=(_p (_s (_a OX QN) SQ))
private abbrev Lg:_F:=(OM (_p (_g Qh)) (oG (_p (_s OX (_n 2))) (_p (_g SQ))))
private abbrev Ln:_F:=(OM (_p (_a (_s (_a OB OK) OX) SQ)) (_p (_s (_a (_s OB OK) OX) SQ)))
private abbrev Lo:_F:=(_p (_s (_a (_a SQ (_m 2 OK)) (_m 3 QN)) QX))
private abbrev Lq:_F:=(_p (_s (_a (_a SQ (_m 2 OK)) (_m 3 QN)) (_m 3 Qh)))
private abbrev Ls:_F:=(_p (_s OX (_m 2 Qh)))
private abbrev Lw:_F:=(_p (_s (_a OK QN) (_m 3 Qh)))
private abbrev Lx:_F:=(OM (_p (_g Qh)) (_p (_s QX (_n 1))))
private abbrev M5:_F:=(_p (_s (_a (_a OK SQ) QN) Qh))
private abbrev M8:_F:=(_p (_a (_s (_a OX QN) Os) OB))
private abbrev M9:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 31 OK) (_m 31 OX)) (_m (-14) QX)) (_m (-6) SQ)) (_m (-31) Os)) (_m 63 QN)) (_m (-75) Qh)) (_m 31 OB))))
private abbrev MM:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 30 OK) (_m 30 OX)) (_m (-13) QX)) (_m (-6) SQ)) (_m (-30) Os)) (_m 62 QN)) (_m (-73) Qh)) (_m 30 OB))))
private abbrev MN:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 16 OK) (_m 16 OX)) (_m (-17) QX)) (_m (-3) SQ)) (_m (-16) Os)) (_m 40 QN)) (_m (-64) Qh)) (_m 16 OB))))
private abbrev MP:_F:=(_p (_s (_s (_s (_a (_m 3 OK) (_m 3 QN)) OX) (_m 4 Qh)) Rw))
private abbrev MT:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 24 OK) (_m 23 OX)) (_m (-12) QX)) (_m (-5) SQ)) (_m (-23) Os)) (_m 50 QN)) (_m (-64) Qh)) (_m 23 OB))))
private abbrev MZ:_F:=(OM (_p (_a (_s OB Os) OX)) (OM (_p (_g QN)) (_p (_s OX (_n 3)))))
section ProofsTLongWide69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
private abbrev Asq (g k r w d:ℤ):=32∣g/\(k-r+w)%4=0/\(0<g->-g<=8*d)
private theorem _t4 {i v:ℤ} (h:i+v<=1):0<=1-i-v:=by omega
private theorem _t6 {e:ℤ} (h:e<=1):0<=1-e:=by omega
private theorem _t8 {i k:ℤ} (h:-i<=k):0<=k+i:=by omega
private theorem _t9 {v i b k w:ℤ} (h:4*v-3*i+b<=2*k-w):0<=2*k-w-4*v+3*i-b:=by omega
private theorem Cd7 {r e:ℤ} (h:(r-e)%2=0):0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=by omega
private theorem Bh8 {g k r w d:ℤ} (h:Asq g k r w d) (hg:4<=g):0<=g+8*d:=by omega
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem Mr (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 ->2<=r/\w<=0/\(w<0 ->1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/v=1) ->e=0) (WW:r=1 ->w=1 ->k<=1) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=16*k+16*r-32*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0 ->r=1 ->w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi WW te so bn vn
  lia
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\ v=0 \/e=0:=by lia
 clear node
 subst g
 rcases zl with y|y
 .rcases ne with ⟨ii0,vv0⟩|e0
  .by_cases h:r=1<;>lia
  .omega
 .by_cases h:w<0
  .rcases ne with ⟨ii0,vv0⟩|e0<;>lia
  .rcases ne with ⟨ii0,vv0⟩|e0
   .have he:e<=k:=by by_cases z:k=0<;>lia
    omega
   .by_cases n:k<0
    .have pw:1<=w:=by omega
     lia
    .omega
private theorem Mx (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (gr:g<=r) (X4:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h8:=_t8 k0
 have h9:=_t9 so
 have YF:=Bh8 dp ge
 have Qe:0<=g-1024:=by omega
 have W3:0<=r-g:=by omega
 have Pb:0<=w+r-2*g \/0<=r+i-2*g:=by lia
 by_contra! bad65
 have KG:0<= -1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d):=OC bad65
 obtain Pb|Pb:=Pb
 .linarith only[KG,h0,YF,Qe,h2,W3,Pb,h4,h6,h9]
 .linarith only[KG,h0,YF,Qe,h2,Pb,h4,h6,h8,h9]
private theorem N0 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1 ->e=1) (kn:k=r-w) (vr:v=1 ->2<=r) (lg:g-d<=r+i) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h9:=_t9 so
 have W3 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have Pb : 0 <= -v \/ 0 <= r-2 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 <= d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 <= k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h30 : 0 <= r-1 \/ 0 <= -e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 <= d-g \/ 0 <= r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have KG:0<= -1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d):=OC bad65
 exact _go 13 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 7 (_B 3 (_B 1 (_L MN) (_B 2 (_L (_p QN)) (_L (_p Rw)))) (_B 5 (_B 4 (_L (_p (_a (_s OK OX) SQ))) (_L (_p (_g (_a (_s OK OX) SQ))))) (_B 6 (_L (OM (_p (_g Qh)) (_p (_s OX (_n 2))))) (_L LC)))) (_B 11 (_B 9 (_B 8 (_L (_p (_s OX (_m 3 Qh)))) (_L Lw)) (_B 10 (_L (OM (_p (_s OX (_n 1))) (_p (_g QX)))) (_L (OM (_p (_s OB Os)) (_p (_s OX (_n 15))))))) (_B 13 (_B 12 (_L MP) (_L K2)) (_B 14 (_L K4) (_L K3))))) (_J 10 (_J 5 (_J 9 (_V 9 0x120e270d140b210a35093f06e80526020600) (_V 9 0x10e160a1a0949080b072a060b0401020400)) (_V 8 0x330d300a39080707200509043f010300)) (_V 9 0x90e030d740c0a0b0a0a3006130253010300)) 15 ⟨⟨⟨KG,⟨h0,h2⟩⟩,⟨⟨W3.1,W3.2⟩,⟨Pb,h23⟩⟩⟩,⟨⟨⟨h24,h25⟩,⟨h30,h34⟩⟩,⟨⟨h36,h4⟩,⟨h6,h9⟩⟩⟩⟩ (by decide+kernel)
private theorem N1 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1→a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d< -g ->(8*d= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d= -2/\g<=40/\(k-r+w)%4=2)) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h9:=_t9 so
 have TD:=an
 have Qr:=Cd7 er
 have YF:=Bh8 dp ge
 have Vd:0<=d+128:=by omega
 have Qe:0<=g-1024:=by omega
 have W3:0<=w-2*g-a+r/\ 0<= -(w-2*g-a+r):=by omega
 have Pb:0<=2*r+i-4*v-w:=by omega
 have YH:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0<= -v \/0<=a-1/\ 0<=1-a:=by lia
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;lia
 have h26:0<=g+24*d \/0<=8*d+g-1 \/0<= -8*d-g-1 \/0<=9*g-8*(k-r+w) \/0<=8*(k-r+w)-11*g:=OD bl pd
 have h31:0<=3*r-2*g-a+2*i-3*v-1 \/0<=3*(g/3)-g:=by
  by_cases Kw:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl Kw
  have ie:i=0/\v=0/\w=2*r:=by clear * - Kw wm wv ii vn;lia
  have small:a+e<=1:=OE wp wm ie
  have par:3*(r-e)=2*g+a-3*e:=OD wm ie
  have eq:a=e:=OG er par small an en
  have ze:a=0/\e=0:=OF eq small an en
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have KG:0<= -1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d):=OC bad65
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 4 (_L k) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L e) (_B 8 (_L w) (_L b))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L a) (_L (g/3)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L MN) (_B 2 (_L (_p QN)) (_L (_p Xr)))) (_B 4 (_L K5) (_B 5 (_L K6) (_L L6)))) (_B 9 (_B 7 (_L (_p (_a OB (_n 128)))) (_B 8 (_L (_p (_s Os (_n 1024)))) (_L (_p Rw)))) (_B 10 (_L L7) (_B 11 (_L L8) (_L L9))))) (_B 18 (_B 15 (_B 13 (_L K8) (_B 14 (_L LI) (_L K9))) (_B 16 (_L Kj) (_B 17 (_L L5) (_L K2)))) (_B 21 (_B 19 (_L K4) (_B 20 (_L K3) (_L _0))) (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x181333123411020e0b0b1a09180802071a0259010300) (_J 14 (_J 16 (_J 15 (_V 3 0x10f03140207) (_J 15 (_Z 20 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x3304c055029201d00a442c3fa0273020141ca017a0080a302811400) (_J 13 (_C 3 725 (_V 10 0x181634123c100b0f4c0d080c3c0a110708050400) (_V 10 0x181644123410050f0914640d340a880638010400)) (_C 6 0 (_V 9 0x11170410020f02160d0b060a020513010100) (_C 9 341 (_V 11 0x72188e1260100a0f090d080b570a26070a0539040500) (_V 11 0x19860885d0044083c80504c584c280440286330368010100)))))))) (_Z 21 16)) (_V 11 0x181333123411030e0b0b1a09180801071a0259010300))) 20 ⟨⟨⟨⟨KG,⟨h0,TD⟩⟩,⟨Qr.1,⟨Qr.2,YF⟩⟩⟩,⟨⟨Vd,⟨Qe,h2⟩⟩,⟨W3.1,⟨W3.2,Pb⟩⟩⟩⟩,⟨⟨⟨YH,⟨h23,h25⟩⟩,⟨h26,⟨h31,h4⟩⟩⟩,⟨⟨h6,⟨h9,QH⟩⟩,⟨⟨QH,QH⟩,⟨QH,QH⟩⟩⟩⟩⟩ (by decide+kernel)
theorem SFm (node:g=0 ->(i=1 \/v=1) ->e=0) (WW:g=0 ->r=1 ->w=1 ->k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=7):
  0<=16*k+16*r-32*e-3*w-16*g+40*i-64*v+16*((2:ℤ)^l*D)+15*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have AGd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have AGd:=Int.dvd_iff_emod_eq_zero.mp AGd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-128<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega:¬0<g),mul_zero,add_zero]
  exact Mr st an AGd te par dp g0 wi zero z3 zl (node g0) (WW g0) db gp pd pt
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have KX:=Mx st an AGd te par dp ge ve gr X4 fd wf wc db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[KX]
 .have KX:=N0 st an AGd te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[KX]
 have bl:24*((2:ℤ)^l*D)< -g ->(8*((2:ℤ)^l*D)= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)= -2/\g<=40/\(k-r+w)%4=2):=by
  intro KG
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo KG
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have KX:=N1 st an AGd te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega:0<g)]
 linarith only[KX]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem N7 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 ->2<=r/\w<=0/\(w<0 ->1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/v=1) ->e=0) (WW:r=1 ->w=1 ->k<=1) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=13*k+13*r-26*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0 ->r=1 ->w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi WW te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\ v=0 \/e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 .rcases ne with ⟨ii0,vv0⟩|e0
  .by_cases h:r=1<;>lia
  .omega
 .by_cases h:w<0
  .rcases ne with ⟨ii0,vv0⟩|e0<;>lia
  .rcases ne with ⟨ii0,vv0⟩|e0
   .have he:e<=k:=by by_cases z:k=0<;>omega
    omega
   .by_cases n:k<0
    .have pw:1<=w:=by omega
     lia
    .omega
private theorem N8 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (gr:g<=r) (X4:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h5:=en
 have h8:=_t8 k0
 have h9:=_t9 so
 have YF:=Bh8 dp ge
 have Qe:0<=g-1024:=by omega
 have W3:0<=r-g:=by omega
 have Pb:0<=w+r-2*g \/0<=r+i-2*g:=by omega
 by_contra! bad65
 have KG:0<= -1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d):=OC bad65
 obtain Pb|Pb:=Pb
 .linarith only[KG,h0,YF,Qe,h2,W3,Pb,h4,h5,h9]
 .linarith only[KG,h0,YF,Qe,h2,Pb,h4,h5,h8,h9]
private theorem N9 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1 ->e=1) (kn:k=r-w) (vr:v=1 ->2<=r) (lg:g-d<=r+i) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:=bn
 have h3:=vn
 have h4:=_t4 iv
 have h5:=en
 have h7:0<=r:=OC rn
 have h8:=_t8 k0
 have h9:=_t9 so
 have YH : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 <= d-g \/ 0 <= r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have KG:0<= -1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d):=OC bad65
 obtain h34|h34:=h34
 .linarith only[KG,h2,h24,h34,h5,h7,h8,h9]
 .linarith only[KG,h2,YH,h3,h34,h36,h4,h5,h9]
private theorem NL (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1→a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d< -g ->(8*d= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d= -2/\g<=40/\(k-r+w)%4=2)) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:=bn
 have h3:=vn
 have h4:=_t4 iv
 have h5:=en
 have h9:=_t9 so
 have TD:=an
 have YF:=Bh8 dp ge
 have Qe:0<=g-1024:=by omega
 have W3:0<=w-2*g-a+r/\ 0<= -(w-2*g-a+r):=by omega
 have Pb:0<=2*r+i-4*v-w:=by omega
 by_contra! bad65
 have KG:0<= -1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d):=OC bad65
 linarith only[KG,TD,YF,Qe,h2,W3,Pb,h3,h4,h5,h9]
theorem SFn (node:g=0 ->(i=1 \/v=1) ->e=0) (WW:g=0 ->r=1 ->w=1 ->k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=7):
  0<=13*k+13*r-26*e-2*w-13*g+15*i-31*v+13*((2:ℤ)^l*D)+37*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have AGd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have AGd:=Int.dvd_iff_emod_eq_zero.mp AGd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-128<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega:¬0<g),mul_zero,add_zero]
  exact N7 st an AGd te par dp g0 wi zero z3 zl (node g0) (WW g0) db gp pd pt
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have KX:=N8 st an AGd te par dp ge ve gr X4 fd wf wc db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[KX]
 .have KX:=N9 st an AGd te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[KX]
 have bl:24*((2:ℤ)^l*D)< -g ->(8*((2:ℤ)^l*D)= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)= -2/\g<=40/\(k-r+w)%4=2):=by
  intro KG
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo KG
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have KX:=NL st an AGd te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega:0<g)]
 linarith only[KX]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem O0 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 ->2<=r/\w<=0/\(w<0 ->1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/v=1) ->e=0) (WW:r=1 ->w=1 ->k<=1) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=7000*k+7000*r-14000*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0 ->r=1 ->w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi WW te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\ v=0 \/e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 .rcases ne with ⟨ii0,vv0⟩|e0
  .by_cases h:r=1<;>lia
  .omega
 .by_cases h:w<0
  .rcases ne with ⟨ii0,vv0⟩|e0<;>lia
  .rcases ne with ⟨ii0,vv0⟩|e0
   .have he:e<=k:=by by_cases z:k=0<;>omega
    omega
   .by_cases n:k<0
    .have pw:1<=w:=by omega
     lia
    .omega
private theorem O2 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (gr:g<=r) (X4:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h5:=en
 have h8:=_t8 k0
 have h9:=_t9 so
 have YF:=Bh8 dp ge
 have Qe:0<=g-1024:=by omega
 have W3:0<=r-g:=by omega
 have Pb:0<=w+r-2*g \/0<=r+i-2*g:=by omega
 by_contra! bad65
 have KG:0<= -1-((7000)*k+(7000)*r+(5678)*e+(-1322)*w+(-7000)*g+(12008)*i+(-17061)*v+(7000)*d):=OC bad65
 obtain Pb|Pb:=Pb
 .linarith only[KG,h0,YF,Qe,h2,W3,Pb,h4,h5,h9]
 .linarith only[KG,h0,YF,Qe,h2,Pb,h4,h5,h8,h9]
private theorem On (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1 ->e=1) (kn:k=r-w) (vr:v=1 ->2<=r) (lg:g-d<=r+i) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h5:=en
 have h7:0<=r:=OC rn
 have h9:=_t9 so
 have YH : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 <= d-g \/ 0 <= r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have KG:0<= -1-((7000)*k+(7000)*r+(5678)*e+(-1322)*w+(-7000)*g+(12008)*i+(-17061)*v+(7000)*d):=OC bad65
 obtain h34|h34:=h34
 .linarith only[KG,h2,YH,h24,h34,h36,h5,h7,h9]
 .linarith only[KG,h0,h2,YH,h34,h36,h4,h5,h9]
private theorem P5 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1→a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d< -g ->(8*d= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d= -2/\g<=40/\(k-r+w)%4=2)) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h3:=vn
 have h4:=_t4 iv
 have h5:=en
 have h6:=_t6 eu
 have h9:=_t9 so
 have TD:=an
 have Qr:=Cd7 er
 have UJ:0<=a-2*(a/2)/\ 0<=1+2*(a/2)-a:=OC an
 have YF:=Bh8 dp ge
 have Vd:0<=d+128:=by omega
 have Qe:0<=g-1024:=by omega
 have Wr:0<= -v \/0<=e-1:=by lia
 have W3:0<=w-2*g-a+r/\ 0<= -(w-2*g-a+r):=by omega
 have Pb:0<=2*r+i-4*v-w:=by omega
 have YH:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0<= -v \/0<=a-1/\ 0<=1-a:=by lia
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;lia
 have h26:0<=g+24*d \/0<=8*d+g-1 \/0<= -8*d-g-1 \/0<=9*g-8*(k-r+w) \/0<=8*(k-r+w)-11*g:=OD bl pd
 have h31:0<=3*r-2*g-a+2*i-3*v-1 \/0<=3*(g/3)-g:=by
  by_cases Kw:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl Kw
  have ie:i=0/\v=0/\w=2*r:=OG Kw wm wv ii vn
  have small:a+e<=1:=OE wp wm ie
  have par:3*(r-e)=2*g+a-3*e:=OD wm ie
  have eq:a=e:=OG er par small an en
  have ze:a=0/\e=0:=OF eq small an en
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have KG:0<= -1-((7000)*k+(7000)*r+(5678)*e+(-1322)*w+(-7000)*g+(12008)*i+(-17061)*v+(7000)*d):=OC bad65
 exact _go 29 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 5 (_B 4 (_L k) (_L i)) (_B 6 (_L v) (_L e)))) (_B 10 (_B 8 (_L w) (_B 9 (_L b) (_L ((r-e)/2)))) (_B 12 (_B 11 (_L a) (_L (g/3))) (_B 13 (_L (0:ℤ)) (_L (a/2)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 7000 OK) (_m 7000 OX)) (_m 5678 QX)) (_m (-1322) SQ)) (_m (-7000) Os)) (_m 12008 QN)) (_m (-17061) Qh)) (_m 7000 OB))))) (_L (_p QN))) (_B 3 (_L (_p Xr)) (_L K5))) (_B 6 (_B 5 (_L K6) (_L (_p (_s Xr (_m 2 ADV))))) (_B 7 (_L (_p (_s (_a (_n 1) (_m 2 ADV)) Xr))) (_L L6)))) (_B 12 (_B 10 (_B 9 (_L (_p (_a OB (_n 128)))) (_L (_p (_s Os (_n 1024))))) (_B 11 (_L Lx) (_L (_p Rw)))) (_B 14 (_B 13 (_L L7) (_L L8)) (_B 15 (_L L9) (_B 16 (_L K8) (_L LI)))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L K9) (_L Kj)) (_B 20 (_L (_p Qh)) (_L L5))) (_B 23 (_B 22 (_L K2) (_L (_p QX))) (_B 24 (_L K4) (_L K3)))) (_B 29 (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 17 (_V 11 0x19a280e600baaa83965cea0a5488b829128a30a3d09cc28e020cde0e300668a038b20b20a240833783821e00) (_J 17 (_J 20 (_C 0 682 (_V 6 0x31b02150114051302090102) (_C 10 2 (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0xae640a637730296361c0a5554e8293096b0a4b186028cae640a2c0f3c289222e0a1f18602820a00) (_C 13 0 (_C 7 1365 (_C 9 341 (_V 11 0x2c5c0a7c243829e1df60a6c5dd029403b70a4c0dac29217740a341b58289036b0a1c58b82840100) (_J 10 (_V 10 0x1b58029f20820a793378296036b0a490a9428a06d60a240dac28736b00a0cbba02810100) (_V 12 0x6d6829f06e00a781b5829d16370a500dac29219a20a348f6c28a036b0a1c0dac2860dad0a0c09e82810100))) (_C 4 0 (_V 9 0x21f031e041d011403130419030d20080206) (_C 9 341 (_V 12 0x1c63429f41040a75b58029b2c5c0a810a94295036b0a48db0c29920820a340745c038820820a1858b82840100) (_V 12 0x1c63429f41040a76b9902a06d600a590a94295036b0a48db0c29920820a340745c038820820a195cc82830100)))) (_C 9 341 (_V 12 0x124fd839e032a6e0e77dfec297014d390e54445c292718d0a3c0654dc38c0186680e24445c2870195370e140927ec3840500) (_J 10 (_V 11 0xae640a78820829c6d600a580dac29236c30a64820828d42a50a280745c038857320a0cbba02810100) (_V 11 0x291a0a78292c29c16370a500dac2920a550a64820828d2abb0a29b800288148d0a0c09e82810100)))))))) (_C 13 1 (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0xc6180a72b990298ddcc0a58d870295553a0a4c25ac292c6180a32b99028b03cf0a2488b82870a00) (_C 9 342 (_J 16 (_C 6 0 (_C 0 683 (_V 8 0x51c0920021605150513010f050c0609) (_C 4 0 (_V 8 0x121e051c0521071f010f050c06090904) (_V 11 0x41040a74bba02a157320a8058b8296036b0a48db0c29942a50a40820828d01d1700e2082082860100))) (_V 10 0x23da029c0176020e7c37482951ec30a480927ec39057320a3e3da028c03900a2079442870900)) (_Z 31 28)) (_V 12 0x2b99029e41040a75b58029642a50a540dac29236c30a64820828d01d1700e20820828657320a0dc6342810100)))))) (_C 0 684 (_V 9 0x91e0a1d021605150513010f050c06090505) (_J 16 (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0xc6180a72b990298ddcc0a58d870295553a0a4c25ac292c6180a32b99028b03cf0a2488b82870a00) (_V 9 0x8f680a7abfa829611170a493b0c299014d390e40820828f02fed00e211ff82810500))))) (_Z 31 28)))))) (_Z 26 20)) (_V 11 0x19a280e600baaa83965cea0a54cd1429128a30a3d09cc28e020cde0e300668a038b0f9b0a240833783821e00))) 25 ⟨⟨⟨⟨⟨KG,h0⟩,⟨TD,Qr.1⟩⟩,⟨⟨Qr.2,UJ.1⟩,⟨UJ.2,YF⟩⟩⟩,⟨⟨⟨Vd,Qe⟩,⟨Wr,h2⟩⟩,⟨⟨W3.1,W3.2⟩,⟨Pb,⟨YH,h23⟩⟩⟩⟩⟩,⟨⟨⟨⟨h25,h26⟩,⟨h3,h31⟩⟩,⟨⟨h4,h5⟩,⟨h6,h9⟩⟩⟩,⟨⟨⟨QH,QH⟩,⟨QH,QH⟩⟩,⟨⟨QH,QH⟩,⟨QH,⟨QH,QH⟩⟩⟩⟩⟩⟩ (by decide+kernel)
theorem SGT (node:g=0 ->(i=1 \/v=1) ->e=0) (WW:g=0 ->r=1 ->w=1 ->k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=7):
  0<=7000*k+7000*r-14000*e-1322*w-7000*g+12008*i-17061*v+7000*((2:ℤ)^l*D)+19678*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have AGd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have AGd:=Int.dvd_iff_emod_eq_zero.mp AGd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-128<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega:¬0<g),mul_zero,add_zero]
  exact O0 st an AGd te par dp g0 wi zero z3 zl (node g0) (WW g0) db gp pd pt
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have KX:=O2 st an AGd te par dp ge ve gr X4 fd wf wc db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[KX]
 .have KX:=On st an AGd te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[KX]
 have bl:24*((2:ℤ)^l*D)< -g ->(8*((2:ℤ)^l*D)= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)= -2/\g<=40/\(k-r+w)%4=2):=by
  intro KG
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo KG
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have KX:=P5 st an AGd te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega:0<g)]
 linarith only[KX]
set_option maxHeartbeats 3200000
private theorem PL (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 ->2<=r/\w<=0/\(w<0 ->1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/v=1) ->e=0) (WW:r=1 ->w=1 ->k<=1) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*O7:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=st
 have h1:2*v+e<=k+i:=by omega
 have h2:e+v<=k+w:=by by_cases hv:v=1<;>by_cases hz:i=1<;>lia
 by_cases lg:k-r+w<=0
 .have bd:k-r+w<=d:=by lia
  linarith only[bd,h1,h2,g0,ii,vn,pos]
 have Qm:16<=k-r+w:=by omega
 have bd:-(k-r+w)<=d:=by lia
 have rh:e<=r:=by omega
 have t:i+e+v<=1:=by lia
 linarith only[bd,Qm,wi,t,ii,vn,eu,en,rn,rh,floor,g0]
private theorem PR (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (gr:g<=r) (X4:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*O7:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=st
 rcases X4 with ff|ff<;>lia
private theorem Pe (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1 ->e=1) (kn:k=r-w) (vr:v=1 ->2<=r) (lg:g-d<=r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*O7:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=st
 by_cases hv:g<=d<;>by_cases ht:r<=1<;>by_cases he:e=0<;>lia
private theorem Pn (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1→a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d< -g ->(8*d= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d= -2/\g<=40/\(k-r+w)%4=2)) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*O7:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=st
 have h:128<=g:=by omega
 by_cases hi:24*d< -g
 .rcases bl hi with hh|hh|hh
  .obtain ⟨d0,_,dl|dl⟩:=hh
   .linarith only[h,d0,dl,wm,so,an,bn,iv,ii,vn,eu,pos]
   .by_cases u:g=128
    .by_cases ti:i=1<;>by_cases te:e=1<;>lia
    linarith only[h,d0,dl,wm,an,so,bn,iv,ii,vn,eu,en,pos,floor,wv,wp,show 256<=g by lia]
  .lia
  .omega
 lia
theorem SFl (node:g=0 ->(i=1 \/v=1) ->e=0) (WW:g=0 ->r=1 ->w=1 ->k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:4<=l) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*((2:ℤ)^l*D)+2*O7:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have AGd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have AGd:=Int.dvd_iff_emod_eq_zero.mp AGd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .exact PL st an AGd te par dp g0 wi zero z3 zl (node g0) (WW g0) gp pd pt pos floor
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .exact PR st an AGd te par dp ge ve gr X4 fd wf wc gp pd pt pos floor
 .exact Pe st an AGd te par dp ge ve kn vr lg gp pd pt pos floor
 have bl:24*((2:ℤ)^l*D)< -g ->(8*((2:ℤ)^l*D)= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)= -2/\g<=40/\(k-r+w)%4=2):=by
  intro KG
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo KG
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact Pn st an AGd te par dp ge ve wm wv va wp bl gp pd pt pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongWide69
section ProofsTLongShort69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem Mc (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 ->2<=r/\w<=0/\(w<0 ->1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/v=1) ->e=0) (db:-8<=d):
  0<=24*k+23*r-14*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1/\ v≠1 \/e=0:=by by_cases h:i=1 \/v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h8:=_t8 k0
 have h9:=_t9 so
 have Vd:0<= -i \/0<= -e:=by omega
 have Qe:0<= -v \/0<= -e:=by omega
 have Wr:0<=g/\ 0<= -(g):=by omega
 have W3:0<=r+i-w:=by omega
 have YH:0<= -v \/0<=r-2/\ 0<= -w:=by lia
 have h24:0<=d+k-r+w \/0<=d-k+r-w:=by lia
 have h25:0<=w+2*k+3*i-e:=by lia
 have h26:0<=w+2*k+3*i-3*v:=by lia
 have h27:0<=r-e:=by omega
 have h28:0<=r-2*v:=by omega
 have h31:0<=k+w+i-v:=by lia
 by_contra! bad65
 have KG : 0 <= -1-((24)*k+(23)*r+(-14)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d) := by clear * - bad65;lia
 exact _go 14 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 24 OK) (_m 23 OX)) (_m (-14) QX)) (_m (-5) SQ)) (_m (-23) Os)) (_m 50 QN)) (_m (-64) Qh)) (_m 23 OB))))) (_L (_p QN))) (_B 3 (_L LL) (_B 4 (_L LP) (_L (_p Os))))) (_B 7 (_B 6 (_L (_p (_g Os))) (_L (_p Rw))) (_B 8 (_L LR) (_B 9 (_L Lg) (_L Ln))))) (_B 15 (_B 12 (_B 11 (_L Lo) (_L Lq)) (_B 13 (_L (_p (_s OX QX))) (_B 14 (_L Ls) (_L M5)))) (_B 17 (_B 16 (_L K2) (_L K4)) (_B 18 (_L K7) (_B 19 (_L K3) (_L _0)))))) (_J 9 (_J 8 (_V 10 0x112090d1c0c2e096a08370701062e052a010200) (_V 10 0x1121c103e0d2e0937131e0801062e0561010200)) (_J 2 (_J 3 (_V 9 0xb121b0b380a5c090b065c05830352020400) (_V 9 0x2112d40b250a01140a24841804502858303f6020c00)) (_C 4 0 (_V 9 0xf6132112d40b250a01140a248418045028583020c00) (_V 8 0x31131d112e0f120e170917050e020100)))) 19 ⟨⟨⟨⟨KG,h0⟩,⟨Vd,⟨Qe,Wr.1⟩⟩⟩,⟨⟨Wr.2,h2⟩,⟨W3,⟨YH,h24⟩⟩⟩⟩,⟨⟨⟨h25,h26⟩,⟨h27,⟨h28,h31⟩⟩⟩,⟨⟨h4,h6⟩,⟨h8,⟨h9,QH⟩⟩⟩⟩⟩ (by decide+kernel)
private theorem Md (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (gr:g<=r) (X4:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-8<=d):
  0<=24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h8:=_t8 k0
 have h9:=_t9 so
 have YF:0<=g+8*d:=by lia
 have Qe:0<=g-32:=by omega
 have W3:0<=r-g:=by omega
 have Pb:0<=w+r-2*g \/0<=r+i-2*g:=by omega
 by_contra! bad65
 have KG:0<= -1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d):=OC bad65
 obtain Pb|Pb:=Pb
 .linarith only[KG,h0,YF,Qe,h2,W3,Pb,h4,h6,h9]
 .linarith only[KG,h0,YF,Qe,h2,Pb,h4,h6,h8,h9]
private theorem Mo (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1 ->e=1) (kn:k=r-w) (vr:v=1 ->2<=r) (lg:g-d<=r+i) (db:-8<=d):
  0<=24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h5:=en
 have h6:=_t6 eu
 have h9:=_t9 so
 have Qr:=Cd7 er
 have W3:0<=k-r+w/\ 0<= -(k-r+w):=by omega
 have YH:0<=r+i-g+d:=by omega
 have h23:0<=d+r+2*i-g-e:=by omega
 have h25:0<=k+i-3*v:=by omega
 have h30:0<=r-1 \/0<= -e:=by omega
 have h33:0<=d-g+r \/0<= -i \/0<=r-3:=by omega
 by_contra! bad65
 have KG:0<= -1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d):=OC bad65
 exact _go 13 (_B 5 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_B 4 (_L k) (_L i)))) (_B 7 (_B 6 (_L v) (_L e)) (_B 8 (_L w) (_B 9 (_L b) (_L ((r-e)/2)))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L MT) (_L (_p QN))) (_B 3 (_L K5) (_B 4 (_L K6) (_L (_p Rw))))) (_B 7 (_B 6 (_L (_p (_a (_s OK OX) SQ))) (_L (_p (_g (_a (_s OK OX) SQ))))) (_B 8 (_L M8) (_B 9 (_L LC) (_L Lw))))) (_B 15 (_B 12 (_B 11 (_L (OM (_p (_s OX (_n 1))) (_p (_g QX)))) (_L MZ)) (_B 13 (_L K2) (_B 14 (_L (_p QX)) (_L K4)))) (_B 18 (_B 16 (_L K3) (_B 17 (_L _0) (_L _0))) (_B 19 (_L _0) (_B 20 (_L _0) (_L _0)))))) (_C 0 5 (_C 7 2 (_C 9 2 (_C 3 2 (_C 5 0 (_J 11 (_J 10 (_V 9 0x98143a0f090e4b0b1c0a3f081c053a040600) (_V 8 0x4140a0f190b030a1c0915080a040200)) (_J 11 (_V 8 0x214050f0e0b0e090c080b0705040100) (_V 9 0x2c140e11050f0e0b0c080b070e0505040100))) (_V 4 0x4140113010c0109)) (_V 9 0x15131412110c250922080c070a060a030200)) (_V 4 0x2120110010d0102)) (_V 8 0x7110c0f050e100c070810070c040100)) (_V 9 0xe101d0f4c0c240821070e051d0422010300)) 16 ⟨⟨⟨⟨KG,h0⟩,⟨Qr.1,⟨Qr.2,h2⟩⟩⟩,⟨⟨W3.1,W3.2⟩,⟨YH,⟨h23,h25⟩⟩⟩⟩,⟨⟨⟨h30,h33⟩,⟨h4,⟨h5,h6⟩⟩⟩,⟨⟨h9,⟨QH,QH⟩⟩,⟨QH,⟨QH,QH⟩⟩⟩⟩⟩ (by decide+kernel)
private theorem Mp (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1→a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d< -g ->(8*d= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d= -2/\g<=40/\(k-r+w)%4=2)) (db:-8<=d):
  0<=24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h3:=vn
 have h4:=_t4 iv
 have h5:=en
 have h6:=_t6 eu
 have h9:=_t9 so
 have TD:=an
 have Qr:=Cd7 er
 have YF:0<=g+8*d:=by omega
 have Vd:0<=d+8:=by omega
 have Qe:0<=g-32:=by omega
 have Wr:0<= -v \/0<=e-1:=by lia
 have W3:0<=w-2*g-a+r/\ 0<= -(w-2*g-a+r):=by omega
 have Pb:0<=2*r+i-4*v-w:=by omega
 have YH:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0<= -v \/0<=a-1/\ 0<=1-a:=by lia
 have h25:0<=g+24*d \/0<=8*d+g/\ 0<= -8*d-g/\ 0<=g-3*(g/3)-1 \/0<=16*d+g/\ 0<= -16*d-g/\ 0<=g-3*(g/3)-1:=by lia
 have h26:0<=g+24*d \/0<=8*d+g-1 \/0<= -8*d-g-1 \/0<=9*g-8*(k-r+w) \/0<=8*(k-r+w)-11*g:=by lia
 have h28:0<=3*r-2*g-a+2*i-3*v-1 \/0<= -e:=by
  by_cases Kw:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl Kw
  have ie:i=0/\v=0/\w=2*r:=OG Kw wm wv ii vn
  have small:a+e<=1:=OE wp wm ie
  have par:3*(r-e)=2*g+a-3*e:=OD wm ie
  have eq:a=e:=OG er par small an en
  have ze:a=0/\e=0:=OF eq small an en
  right; clear * - ze;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1 \/0<=3*(g/3)-g:=by
  by_cases Kw:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl Kw
  have ie:i=0/\v=0/\w=2*r:=OG Kw wm wv ii vn
  have small:a+e<=1:=OE wp wm ie
  have par:3*(r-e)=2*g+a-3*e:=OD wm ie
  have eq:a=e:=OG er par small an en
  have ze:a=0/\e=0:=OF eq small an en
  right
  clear * - ze wm ie
  omega
 have h33:0<=g-64 \/0<=32-g:=by omega
 by_contra! bad65
 have KG:0<= -1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d):=OC bad65
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 4 (_L k) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L e) (_B 8 (_L w) (_L b))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L a) (_L (g/3)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L MT) (_L (_p QN))) (_B 3 (_L (_p Xr)) (_L K5))) (_B 6 (_B 5 (_L K6) (_L L6)) (_B 7 (_L (_p (_a OB (_n 8)))) (_L (_p (_s Os (_n 32))))))) (_B 12 (_B 10 (_B 9 (_L Lx) (_L (_p Rw))) (_B 11 (_L L7) (_L L8))) (_B 14 (_B 13 (_L L9) (_L K8)) (_B 15 (_L LI) (_L K9))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L Kj) (_L (OM (_p (_s (_s (_a (_s (_s (_m 3 OX) (_m 2 Os)) Xr) (_m 2 QN)) (_m 3 Qh)) (_n 1))) (_p (_g QX))))) (_B 19 (_L (_p Qh)) (_L L5))) (_B 22 (_B 21 (_L (OM (_p (_s Os (_n 64))) (_p (_s (_n 32) Os)))) (_L K2)) (_B 23 (_L (_p QX)) (_L K4)))) (_B 28 (_B 26 (_B 25 (_L K3) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 15 (_V 11 0xd8029803200a5d143c8034048028c03b80a280d80289330703b80a0808c02814800) (_J 15 (_J 19 (_J 8 (_J 16 (_V 3 0x11003190207) (_J 16 (_Z 25 16) (_J 16 (_Z 5 16) (_J 16 (_C 6 0 (_V 11 0x78029b02600a6080400a6028a02600a260020141dcc140a60282b0012800) (_C 9 11 (_V 11 0x281c041814170c151c1201100c0a04090f0714040c02) (_J 20 (_C 9 23 (_V 11 0x281d041814170c150f141c1201100c0a040914040c02) (_V 12 0x201d041b0c180919070a0c0910085f06100307020e010100)) (_V 12 0x40029c201b60185f14380a6009800817058003380270010800)))) (_J 20 (_C 0 43 (_C 3 45 (_C 7 85 (_V 6 0x101d081c1b140110080a0802) (_C 9 21 (_C 4 0 (_V 10 0x2c1e1c1d201c411f05130f1204100b0d050b1604) (_C 3 44 (_V 9 0x320808056305004802923110300dc00c17050800) (_V 10 0x12081b47c905c344cac643c31742006742860d020300))) (_V 4 0x21e011b01160103))) (_V 10 0x1c80a70080029b04200a5c20c029302900a4b3c4020c028bfd05d0015800)) (_V 9 0x771b02170f1042191d0d01400a200a0c28669010500)) (_V 10 0xc817051401dc0a4d2040b034077028b6c0845051c011800)))))) (_J 14 (_J 16 (_V 3 0x11003190207) (_J 16 (_Z 25 16) (_J 16 (_Z 5 16) (_J 16 (_C 9 11 (_V 11 0x281b041814170c151c1201100c0a04090f0714040c02) (_J 20 (_C 9 23 (_V 11 0x281c041814170c150f141c1201100c0a040914040c02) (_V 12 0x201c0c180919100e070a0c0904085f06100307020e010100)) (_V 12 0x40029b60185f14800e380a6009200817058003380270010800))) (_J 20 (_C 0 43 (_C 3 45 (_C 0 42 (_V 6 0x31d02150214011305120102) (_C 4 0 (_V 9 0x181c1c1e111404130c120310040d040b0808) (_V 9 0x771d691e02170f10421901400a3874340a0c2860500))) (_V 10 0x1c80a70080029b04200a5c20c029302900a4b3c4020c028bfd05d0015800)) (_V 9 0x771b02170f10421901400a3874340a0c28669010500)) (_V 10 0xc817051401dc0a4d2041b038b034077028b45051c011800)))))) (_J 16 (_V 3 0x11003190207) (_J 16 (_Z 25 16) (_J 16 (_Z 5 16) (_J 16 (_V 11 0x2600a6007802978015201002980a380a6028a02600a24141dcc1404c02812800) (_J 20 (_C 0 43 (_C 3 44 (_V 9 0x481d5015331450120910080e100d080a2008) (_C 4 0 (_V 6 0x21e031c021401130312010e) (_V 10 0x328792074905d4054ac6434387030342806742860300))) (_V 10 0x241c2417401309101019171b570bc50616010300)) (_V 10 0x400297051402300a4e40492040e06c403409a028b45051800)))))))) (_Z 26 19)) (_J 17 (_V 10 0x2400a60090029701000a45143c054028a02400a242c1c0940282a0013000) (_V 11 0x2400a60040029202400a45143c040028c02500a2809002890b0702500a0806802813000)))) 25 ⟨⟨⟨⟨⟨KG,h0⟩,⟨TD,Qr.1⟩⟩,⟨⟨Qr.2,YF⟩,⟨Vd,Qe⟩⟩⟩,⟨⟨⟨Wr,h2⟩,⟨W3.1,W3.2⟩⟩,⟨⟨Pb,YH⟩,⟨h23,h25⟩⟩⟩⟩,⟨⟨⟨⟨h26,h28⟩,⟨h3,h31⟩⟩,⟨⟨h33,h4⟩,⟨h5,h6⟩⟩⟩,⟨⟨⟨h9,QH⟩,⟨QH,QH⟩⟩,⟨⟨QH,QH⟩,⟨QH,⟨QH,QH⟩⟩⟩⟩⟩⟩ (by decide+kernel)
theorem MyD (node:g=0 ->(i=1 \/v=1) ->e=0) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (small:l<=3):
  0<=24*k+23*r-14*e-5*w-23*g+50*i-64*v+23*((2:ℤ)^l*D)+2*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have AGd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have AGd:=Int.dvd_iff_emod_eq_zero.mp AGd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have db:-8<=(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l<=2^3:=pow_le_pow_right₀ (by decide) small
  have w:=mul_le_mul_of_nonneg_left (show -1<=D by omega) (show 0<=(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega:¬0<g),mul_zero,add_zero]
  exact Mc st an AGd te par dp g0 wi zero z3 zl (node g0) db
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have KX:=Md st an AGd te par dp ge ve gr X4 fd wf wc db
  rw[if_pos (by omega:0<g)]
  linarith only[KX]
 .have KX:=Mo st an AGd te par dp ge ve kn vr lg db
  rw[if_pos (by omega:0<g)]
  linarith only[KX]
 have bl:24*((2:ℤ)^l*D)< -g ->(8*((2:ℤ)^l*D)= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)= -2/\g<=40/\(k-r+w)%4=2):=by
  intro KG
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo KG
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have KX:=Mp st an AGd te par dp ge ve wm wv va wp bl db
 rw[if_pos (by omega:0<g)]
 linarith only[KX]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem N2 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 ->2<=r/\w<=0/\(w<0 ->1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/v=1) ->e=0) (db:-8<=d):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1/\ v≠1 \/e=0:=by by_cases h:i=1 \/v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h8:=_t8 k0
 have h9:=_t9 so
 have Vd:0<= -i \/0<= -e:=by omega
 have Qe:0<= -v \/0<= -e:=by omega
 have Wr:0<=g/\ 0<= -(g):=by omega
 have W3:0<=r+i-w:=by omega
 have YH:0<= -v \/0<=r-2/\ 0<= -w:=by omega
 have h24:0<=d+k-r+w \/0<=d-k+r-w:=by lia
 have h25:0<=w+2*k+3*i-e:=by lia
 have h26:0<=w+2*k+3*i-3*v:=by lia
 have h27:0<=r-e:=by omega
 have h28:0<=r-2*v:=by omega
 have h31:0<=k+w+i-v:=by lia
 by_contra! bad65
 have KG : 0 <= -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d) := by clear * - bad65;lia
 exact _go 12 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L M9) (_L (_p QN))) (_B 3 (_L LL) (_B 4 (_L LP) (_L (_p Os))))) (_B 7 (_B 6 (_L (_p (_g Os))) (_L (_p Rw))) (_B 8 (_L LR) (_B 9 (_L Lg) (_L Ln))))) (_B 15 (_B 12 (_B 11 (_L Lo) (_L Lq)) (_B 13 (_L (_p (_s OX QX))) (_B 14 (_L Ls) (_L M5)))) (_B 17 (_B 16 (_L K2) (_L K4)) (_B 18 (_L K7) (_B 19 (_L K3) (_L _0)))))) (_J 9 (_J 8 (_V 8 0xb0d0e0c1f09350825071f051a010100) (_V 8 0x1c104b0d3e094a1331083e057e010200)) (_J 2 (_J 3 (_V 9 0x3120e0b0e0a1f0903061f0515031e020100) (_V 9 0x312150b070a1f0903061f0507031e020100)) (_C 4 0 (_V 9 0x1e130312150b070a1f0903061f0507020100) (_V 8 0x33132511320f190e1f091f050e020100)))) 19 ⟨⟨⟨⟨KG,h0⟩,⟨Vd,⟨Qe,Wr.1⟩⟩⟩,⟨⟨Wr.2,h2⟩,⟨W3,⟨YH,h24⟩⟩⟩⟩,⟨⟨⟨h25,h26⟩,⟨h27,⟨h28,h31⟩⟩⟩,⟨⟨h4,h6⟩,⟨h8,⟨h9,QH⟩⟩⟩⟩⟩ (by decide+kernel)
private theorem N4 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (gr:g<=r) (X4:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-8<=d):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h8:=_t8 k0
 have h9:=_t9 so
 have YF:0<=g+8*d:=by lia
 have Qe:0<=g-32:=by omega
 have W3:0<=r-g:=by omega
 have Pb:0<=w+r-2*g \/0<=r+i-2*g:=by omega
 by_contra! bad65
 have KG:0<= -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d):=OC bad65
 obtain Pb|Pb:=Pb
 .linarith only[KG,h0,YF,Qe,h2,W3,Pb,h4,h6,h9]
 .linarith only[KG,h0,YF,Qe,h2,Pb,h4,h6,h8,h9]
private theorem N5 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1 ->e=1) (kn:k=r-w) (vr:v=1 ->2<=r) (lg:g-d<=r+i) (db:-8<=d):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:=bn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h8:=_t8 k0
 have h9:=_t9 so
 have W3:0<=k-r+w/\ 0<= -(k-r+w):=by omega
 have YH:0<=r+i-g+d:=by omega
 have h23:0<=d+r+2*i-g-e:=by omega
 have h25:0<=k+i-3*v:=by omega
 have h33:0<=d-g+r \/0<= -i \/0<=r-3:=by omega
 by_contra! bad65
 have KG:0<= -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d):=OC bad65
 exact _go 13 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 6 (_B 3 (_B 1 (_L M9) (_B 2 (_L (_p Rw)) (_L (_p (_a (_s OK OX) SQ))))) (_B 4 (_L (_p (_g (_a (_s OK OX) SQ)))) (_B 5 (_L M8) (_L LC)))) (_B 9 (_B 7 (_L Lw) (_B 8 (_L MZ) (_L K2))) (_B 11 (_B 10 (_L K4) (_L K7)) (_B 12 (_L K3) (_L _0))))) (_C 4 0 (_V 8 0x130c060b020a11060e05110406010100) (_J 7 (_V 8 0x1a0c060b020a0e091f07110606010100) (_J 7 (_Z 7 12) (_V 9 0x140c250b4d0813072a053304130225010300)))) 12 ⟨⟨⟨KG,⟨h2,W3.1⟩⟩,⟨W3.2,⟨YH,h23⟩⟩⟩,⟨⟨h25,⟨h33,h4⟩⟩,⟨⟨h6,h8⟩,⟨h9,QH⟩⟩⟩⟩ (by decide+kernel)
private theorem N6 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1→a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d< -g ->(8*d= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d= -2/\g<=40/\(k-r+w)%4=2)) (db:-8<=d):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h3:=vn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h9:=_t9 so
 have TD:=an
 have Qr:=Cd7 er
 have YF:0<=g+8*d:=by omega
 have Vd:0<=d+8:=by omega
 have Qe:0<=g-32:=by omega
 have W3:0<=w-2*g-a+r/\ 0<= -(w-2*g-a+r):=by omega
 have Pb:0<=2*r+i-4*v-w:=by omega
 have YH:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h25:0<=g+24*d \/0<=8*d+g/\ 0<= -8*d-g/\ 0<=g-3*(g/3)-1 \/0<=16*d+g/\ 0<= -16*d-g/\ 0<=g-3*(g/3)-1:=by lia
 have h26:0<=g+24*d \/0<=8*d+g-1 \/0<= -8*d-g-1 \/0<=9*g-8*(k-r+w) \/0<=8*(k-r+w)-11*g:=by omega
 have h27:0<=g+24*d \/0<=16*d+g-1 \/0<= -16*d-g-1 \/0<=21*g-16*(k-r+w) \/0<=16*(k-r+w)-23*g:=by lia
 have h31:0<=3*r-2*g-a+2*i-3*v-1 \/0<=3*(g/3)-g:=by
  by_cases Kw:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl Kw
  have ie:i=0/\v=0/\w=2*r:=OG Kw wm wv ii vn
  have small:a+e<=1:=OE wp wm ie
  have par:3*(r-e)=2*g+a-3*e:=OD wm ie
  have eq:a=e:=OG er par small an en
  have ze:a=0/\e=0:=OF eq small an en
  right
  clear * - ze wm ie
  omega
 have h33:0<=g-64 \/0<=32-g:=by omega
 by_contra! bad65
 have KG:0<= -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d):=OC bad65
 exact _go 17 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 4 (_L k) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L e) (_B 8 (_L w) (_L b))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L a) (_L (g/3)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L M9) (_B 2 (_L (_p QN)) (_L (_p Xr)))) (_B 4 (_L K5) (_B 5 (_L K6) (_L L6)))) (_B 9 (_B 7 (_L (_p (_a OB (_n 8)))) (_B 8 (_L (_p (_s Os (_n 32)))) (_L (_p Rw)))) (_B 11 (_B 10 (_L L7) (_L L8)) (_B 12 (_L L9) (_L K8))))) (_B 20 (_B 16 (_B 14 (_L K9) (_B 15 (_L Kj) (_L (OM (_p (_a Os (_m 24 OB))) (OM (_p (_s (_a (_m 16 OB) Os) (_n 1))) (OM (_p (_s (_s (_m (-16) OB) Os) (_n 1))) (OM (_p (_s (_m 21 Os) (_m 16 (_a (_s OK OX) SQ)))) (_p (_s (_m 16 (_a (_s OK OX) SQ)) (_m 23 Os)))))))))) (_B 18 (_B 17 (_L (_p Qh)) (_L L5)) (_B 19 (_L (OM (_p (_s Os (_n 64))) (_p (_s (_n 32) Os)))) (_L K2)))) (_B 23 (_B 21 (_L K4) (_B 22 (_L K3) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_J 13 (_V 11 0x45c0a540cd02945d0d5e0cea0b056c0a2411702884b07056c0a0807902814800) (_J 13 (_J 17 (_J 14 (_V 3 0x10e03160207) (_J 14 (_Z 22 14) (_J 14 (_Z 5 14) (_J 14 (_C 6 0 (_V 11 0x8c029803180a56a040ac380e0028903180a20281e6c140e0028290012800) (_C 9 11 (_V 11 0x2819041514140c131c10010e0c0904080f0714040c02) (_J 18 (_V 11 0xc6029502300a50284aa040ac380e0028903180a226c140e0028290012800) (_V 12 0x5602993c187c1568137f124c097c081f05ac034c02ec010800)))) (_J 18 (_C 0 42 (_V 6 0x31802130212011105100102) (_C 4 0 (_C 3 45 (_V 10 0x3c0680480299a81201000a46a040f438e030040028a1f050800) (_V 9 0x18069c05320444c389c5b202808c028668010800)) (_V 9 0xba0299f01802180a4c7c3a0c58e030402c14402860800))) (_V 10 0x50140212d01138101f0e100c080bd00a1f050800)))))) (_Z 23 17)) (_J 15 (_V 3 0x20f03160107) (_J 15 (_Z 22 15) (_J 15 (_Z 13 15) (_J 15 (_V 11 0x18c029504600a5005402902b0f9b0d07000a2418c02882e0707000a0804802815000) (_V 10 0x48141f0f1f0d4c0c012c0a2d6024e81d600805202811000))))))) 22 ⟨⟨⟨⟨KG,⟨h0,TD⟩⟩,⟨Qr.1,⟨Qr.2,YF⟩⟩⟩,⟨⟨Vd,⟨Qe,h2⟩⟩,⟨⟨W3.1,W3.2⟩,⟨Pb,YH⟩⟩⟩⟩,⟨⟨⟨h25,⟨h26,h27⟩⟩,⟨⟨h3,h31⟩,⟨h33,h4⟩⟩⟩,⟨⟨h6,⟨h9,QH⟩⟩,⟨⟨QH,QH⟩,⟨QH,QH⟩⟩⟩⟩⟩ (by decide+kernel)
theorem SFi (node:g=0 ->(i=1 \/v=1) ->e=0) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (small:l<=3):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have AGd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have AGd:=Int.dvd_iff_emod_eq_zero.mp AGd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have db:-8<=(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l<=2^3:=pow_le_pow_right₀ (by decide) small
  have w:=mul_le_mul_of_nonneg_left (show -1<=D by omega) (show 0<=(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .exact N2 st an AGd te par dp g0 wi zero z3 zl (node g0) db
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .exact N4 st an AGd te par dp ge ve gr X4 fd wf wc db
 .exact N5 st an AGd te par dp ge ve kn vr lg db
 have bl:24*((2:ℤ)^l*D)< -g ->(8*((2:ℤ)^l*D)= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)= -2/\g<=40/\(k-r+w)%4=2):=by
  intro KG
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo KG
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact N6 st an AGd te par dp ge ve wm wv va wp bl db
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem Nn (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 ->2<=r/\w<=0/\(w<0 ->1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/v=1) ->e=0) (WW:r=1 ->w=1 ->k<=1) (db:-4<=d) (gp:32∣g) (pd:4∣d) (pt:4∣k-r+w) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1/\ v≠1 \/e=0:=by by_cases h:i=1 \/v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h8:=_t8 k0
 have h9:=_t9 so
 have Vd:0<= -i \/0<= -e:=OF ne ii iv vn
 have Wr:0<= -v \/0<= -e:=OF ne ii iv vn
 have W3:0<=g/\ 0<= -(g):=OC g0
 have Pb:0<=r+i-w:=OC wi
 have h23:0<= -v \/0<=r-2/\ 0<= -w:=OF vn ii iv z3
 have h25:0<=d+k-r+w \/0<=d-k+r-w:=OC zl
 have h26 : 0 <= w+2*k+3*i-e := by clear * - ii te er eu zero k0;omega
 have h27 : 0 <= w+2*k+3*i-3*v := by clear * - ii vn iv z3 zero k0 so bn;omega
 have h28:0<=r-e:=OF er eu en rn
 have h29:0<=r-2*v:=OG iv ii vn z3 rn
 have h32 : 0 <= k+w+i-v := by clear * - ii k0 zero z3 so bn vn iv;omega
 by_contra! bad65
 have KG:0<= -1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d):=OC bad65
 exact _go 13 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L MM) (_L (_p QN))) (_B 3 (_L LL) (_B 4 (_L LP) (_L (_p Rw))))) (_B 7 (_B 6 (_L (_p Os)) (_L (_p (_g Os)))) (_B 8 (_L LR) (_B 9 (_L Lg) (_L Ln))))) (_B 15 (_B 12 (_B 11 (_L Lo) (_L Lq)) (_B 13 (_L (_p (_s OX QX))) (_B 14 (_L Ls) (_L M5)))) (_B 17 (_B 16 (_L K2) (_L K4)) (_B 18 (_L K7) (_B 19 (_L K3) (_L _0)))))) (_J 9 (_J 8 (_V 8 0xb0d0d0c1e09330824071e061a010100) (_V 8 0x1a10490d3c0948132f083c067c010200)) (_J 2 (_J 3 (_V 9 0x3120e0b0d0a1e091e06030413031c020100) (_V 9 0x9123d0b140a5a095a060904130354020300)) (_C 4 0 (_V 9 0x541309123d0b140a5a095a06090413020300) (_V 8 0x33132411310f180e1e091e060d020100)))) 19 ⟨⟨⟨⟨KG,h0⟩,⟨Vd,⟨Wr,h2⟩⟩⟩,⟨⟨W3.1,W3.2⟩,⟨Pb,⟨h23,h25⟩⟩⟩⟩,⟨⟨⟨h26,h27⟩,⟨h28,⟨h29,h32⟩⟩⟩,⟨⟨h4,h6⟩,⟨h8,⟨h9,QH⟩⟩⟩⟩⟩ (by decide+kernel)
private theorem Nr (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (gr:g<=r) (X4:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-4<=d) (gp:32∣g) (pd:4∣d) (pt:4∣k-r+w) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h8:=_t8 k0
 have h9:=_t9 so
 have YF:=Bh8 dp ge
 have Qe:0<=g-32:=by omega
 have W3:0<=r-g:=by omega
 have Pb:0<=w+r-2*g \/0<=r+i-2*g:=by omega
 by_contra! bad65
 have KG:0<= -1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d):=OC bad65
 obtain Pb|Pb:=Pb
 .linarith only[KG,h0,YF,Qe,h2,W3,Pb,h4,h6,h9]
 .linarith only[KG,h0,YF,Qe,h2,Pb,h4,h6,h8,h9]
private theorem Nt (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1 ->e=1) (kn:k=r-w) (vr:v=1 ->2<=r) (lg:g-d<=r+i) (db:-4<=d) (gp:32∣g) (pd:4∣d) (pt:4∣k-r+w) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:=bn
 have h4:=_t4 iv
 have h7:0<=r:=OC rn
 have h8:=_t8 k0
 have h9:=_t9 so
 have Wr : 0 <= -v \/ 0 <= e-1 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have YH : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 <= d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 <= r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 <= d-g \/ 0 <= r-3 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have KG:0<= -1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d):=OC bad65
 exact _go 12 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 6 (_B 3 (_B 1 (_L MM) (_B 2 (_L Lx) (_L (_p Rw)))) (_B 4 (_L M8) (_B 5 (_L LC) (_L (_p (_s OX (_m 3 Qh))))))) (_B 9 (_B 7 (_L (OM (_p (_s OB Os)) (_p (_s OX (_n 3))))) (_B 8 (_L MP) (_L K2))) (_B 10 (_L (_p OX)) (_B 11 (_L K7) (_L K3))))) (_J 6 (_V 8 0x120b360a020933063105270412020300) (_J 1 (_V 9 0x60b1108060706060d0411030c0208010100) (_V 9 0x60b190806070606150409030c0208010100))) 12 ⟨⟨⟨KG,⟨Wr,h2⟩⟩,⟨YH,⟨h23,h24⟩⟩⟩,⟨⟨h34,⟨h36,h4⟩⟩,⟨h7,⟨h8,h9⟩⟩⟩⟩ (by decide+kernel)
private theorem Nz (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1→a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d< -g ->(8*d= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d= -2/\g<=40/\(k-r+w)%4=2)) (db:-4<=d) (gp:32∣g) (pd:4∣d) (pt:4∣k-r+w) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:=ii
 have h2:=bn
 have h3:=vn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h9:=_t9 so
 have TD:=an
 have Qr:=Cd7 er
 have Zl:0<=d-4*(d/4)/\ 0<= -(d-4*(d/4)):=OC pd
 have YF:=Bh8 dp ge
 have Vd:0<=d+4:=by omega
 have Qe:0<=g-32:=by omega
 have W3:0<=w-2*g-a+r/\ 0<= -(w-2*g-a+r):=by omega
 have Pb:0<=2*r+i-4*v-w:=by omega
 have YH:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0<= -v \/0<=a-1/\ 0<=1-a:=by lia
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;lia
 have h26:0<=g+24*d \/0<=8*d+g-1 \/0<= -8*d-g-1 \/0<=9*g-8*(k-r+w) \/0<=8*(k-r+w)-11*g:=OD bl pd
 have h31:0<=3*r-2*g-a+2*i-3*v-1 \/0<=3*(g/3)-g:=by
  by_cases Kw:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl Kw
  have ie:i=0/\v=0/\w=2*r:=OG Kw wm wv ii vn
  have small:a+e<=1:=OE wp wm ie
  have par:3*(r-e)=2*g+a-3*e:=OD wm ie
  have eq:a=e:=OG er par small an en
  have ze:a=0/\e=0:=OF eq small an en
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have KG:0<= -1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d):=OC bad65
 exact _go 16 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 5 (_B 4 (_L k) (_L i)) (_B 6 (_L v) (_L e)))) (_B 11 (_B 9 (_B 8 (_L w) (_L b)) (_B 10 (_L ((r-e)/2)) (_L a))) (_B 13 (_B 12 (_L (g/3)) (_L (0:ℤ))) (_B 14 (_L (0:ℤ)) (_L (d/4)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L MM) (_B 2 (_L (_p QN)) (_L (_p Xr)))) (_B 5 (_B 4 (_L K5) (_L K6)) (_B 6 (_L (_p (_s OB (_m 4 AKP)))) (_L (_p (_g (_s OB (_m 4 AKP)))))))) (_B 10 (_B 8 (_L L6) (_B 9 (_L (_p (_a OB (_n 4)))) (_L (_p (_s Os (_n 32)))))) (_B 12 (_B 11 (_L (_p Rw)) (_L L7)) (_B 13 (_L L8) (_L L9))))) (_B 21 (_B 17 (_B 15 (_L K8) (_B 16 (_L LI) (_L K9))) (_B 19 (_B 18 (_L Kj) (_L (_p Qh))) (_B 20 (_L L5) (_L K2)))) (_B 24 (_B 22 (_L K4) (_B 23 (_L K3) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 16 (_V 11 0x3c162a150510050e0d0d4a0b3c0a03094a021e010400) (_J 16 (_J 19 (_J 17 (_V 3 0x11103170209) (_J 17 (_Z 23 17) (_J 17 (_Z 7 17) (_J 17 (_C 6 0 (_V 10 0x41029901800a593048544406c028b01800a292c1c06c028258011400) (_C 9 11 (_V 11 0x281a041614150c141c1201110c0b040a0f0914040c02) (_J 15 (_V 12 0x2a1a08190f160c170d0f090b0f0a7e081503090211010100) (_V 10 0x60029601040a553048544406c028f01b00a2c060028a4b0758011400)))) (_C 3 21 (_V 9 0x36064205006402923911340ef40d95091e070800) (_C 9 10 (_V 11 0x701a2819a015f813a0121911f80c05091e0738040800) (_J 15 (_V 11 0x1b06a8c4c7844285d7c3c643a8c30050028836032d010800) (_V 11 0x1380a68053029378122d114117641b01b00a300dc02889c0350010c00)))))))) (_Z 24 19)) (_J 19 (_C 14 (-1) (_V 12 0x8190f160d15071308120210090b0f0a0206100203010100) (_V 4 0x4019011701091005)) (_Z 24 19)))) 23 ⟨⟨⟨⟨KG,⟨h0,TD⟩⟩,⟨⟨Qr.1,Qr.2⟩,⟨Zl.1,Zl.2⟩⟩⟩,⟨⟨YF,⟨Vd,Qe⟩⟩,⟨⟨h2,W3.1⟩,⟨W3.2,Pb⟩⟩⟩⟩,⟨⟨⟨YH,⟨h23,h25⟩⟩,⟨⟨h26,h3⟩,⟨h31,h4⟩⟩⟩,⟨⟨h6,⟨h9,QH⟩⟩,⟨⟨QH,QH⟩,⟨QH,QH⟩⟩⟩⟩⟩ (by decide+kernel)
theorem SFj (node:g=0 ->(i=1 \/v=1) ->e=0) (WW:g=0 ->r=1 ->w=1 ->k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=2) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have AGd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have AGd:=Int.dvd_iff_emod_eq_zero.mp AGd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:32∣g:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:32∣z:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:4∣k-r+w:=by
  have hu:4∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-4<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .exact Nn st an AGd te par dp g0 wi zero z3 zl (node g0) (WW g0) db gp pd pt pos floor
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .exact Nr st an AGd te par dp ge ve gr X4 fd wf wc db gp pd pt pos floor
 .exact Nt st an AGd te par dp ge ve kn vr lg db gp pd pt pos floor
 have bl:24*((2:ℤ)^l*D)< -g ->(8*((2:ℤ)^l*D)= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)= -2/\g<=40/\(k-r+w)%4=2):=by
  intro KG
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo KG
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact Nz st an AGd te par dp ge ve wm wv va wp bl db gp pd pt pos floor
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem P6 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 ->2<=r/\w<=0/\(w<0 ->1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/v=1) ->e=0) (WW:r=1 ->w=1 ->k<=1) (db:-8<=d) (gp:64∣g) (pd:8∣d) (pt:8∣k-r+w) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*O7:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1/\ v≠1 \/e=0:=by by_cases h:i=1 \/v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0:=ii
 have h2:=bn
 have h3:=vn
 have h4:=_t4 iv
 have h5:=en
 have h6:=_t6 eu
 have h8:=_t8 k0
 have h9:=_t9 so
 have Qr:=Cd7 er
 have vX:0<=k-r+w-8*((k-r+w)/8)/\ 0<= -(k-r+w-8*((k-r+w)/8)):=OC pt
 have YF:0<=d+8:=OC db
 have Vd:0<= -i \/0<= -e:=OF ne ii iv vn
 have Wr:0<= -v \/0<= -e:=OF ne ii iv vn
 have W3:0<=g/\ 0<= -(g):=OC g0
 have Pb:0<=r+i-w:=OC wi
 have h23:0<= -v \/0<=r-2/\ 0<= -w:=OF vn ii iv z3
 have h25:0<=d+k-r+w \/0<=d-k+r-w:=OC zl
 have h26 : 0 <= w+2*k+3*i-e := by clear * - ii te er eu zero k0;omega
 have h27 : 0 <= w+2*k+3*i-3*v := by clear * - ii vn iv z3 zero k0 so bn;omega
 have h28:0<=r-e:=OF er eu en rn
 have h29:0<=r-2*v:=OG iv ii vn z3 rn
 have h31:0<=k+w+i:=OE ii k0 zero
 have h34:0<=O7:=OD pos floor
 have h35:0<=O7-8*k+4*w+34+31*i:=OD pos floor
 by_contra! bad65
 have KG : 0 <= -1-((135)*k+(150)*r+(-75)*e+(-21)*w+(-150)*g+(276)*i+(-350)*v+(150)*d+(4)*O7) := by clear * - bad65;lia
 exact _go 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_L w)))) (_B 12 (_B 10 (_B 9 (_L b) (_L ((r-e)/2))) (_B 11 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L O7) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_L ((k-r+w)/8)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 135 OK) (_m 150 OX)) (_m (-75) QX)) (_m (-21) SQ)) (_m (-150) Os)) (_m 276 QN)) (_m (-350) Qh)) (_m 150 OB)) (_m 4 lA))))) (_B 2 (_L (_p QN)) (_L K5))) (_B 5 (_B 4 (_L K6) (_L (_p (_s (_a (_s OK OX) SQ) (_m 8 AHv))))) (_B 6 (_L (_p (_g (_s (_a (_s OK OX) SQ) (_m 8 AHv))))) (_L (_p (_a OB (_n 8))))))) (_B 11 (_B 9 (_B 8 (_L LL) (_L LP)) (_B 10 (_L (_p Rw)) (_L (_p Os)))) (_B 13 (_B 12 (_L (_p (_g Os))) (_L LR)) (_B 14 (_L Lg) (_L Ln))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L Lo) (_L Lq)) (_B 18 (_L (_p (_s OX QX))) (_L Ls))) (_B 21 (_B 20 (_L (_p Qh)) (_L (_p (_a (_a OK SQ) QN)))) (_B 22 (_L (_p lA)) (_L (_p (_a (_a (_a (_s lA (_m 8 OK)) (_m 4 SQ)) (_n 34)) (_m 31 QN))))))) (_B 27 (_B 25 (_B 24 (_L K2) (_L (_p QX))) (_B 26 (_L K4) (_L K7))) (_B 29 (_B 28 (_L K3) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 14 (_J 13 (_C 3 7 (_C 4 0 (_C 15 0 (_V 11 0x781e041536124b11960ef20d9c0c960b0f0578010100) (_V 5 0x81e011d011c010c0104)) (_V 10 0x781d041536124b11870ef20d9c0c960b0f060100)) (_V 10 0xd070105898492c45cc38044828d980c960b23060100)) (_V 10 0x9602990f16111505780a4812c028e05940a700fa028d04b00a2c1b3c2810800)) (_J 7 (_J 8 (_V 10 0x6c6c4057cc4004b028f02580a38096028b1b0902330a2009782870400) (_V 10 0x511b3015050c0a40054428f07080a381c2028b510902330a201c682870c00)) (_C 4 0 (_V 10 0x71a0a71446cc054143029001510a3c1c2028e07080a2d442408cc2870c00) (_C 15 (-1) (_C 9 3 (_V 8 0x21e081d011701140113010701050103) (_V 12 0x4b029e01820a70546d74692c6004282970415960b1509960696020100)) (_V 12 0x362029d01680a70b86c052829a0c1501b10a48070828e01c20a2cb827841c06c42840300))))) 28 ⟨⟨⟨⟨KG,⟨h0,Qr.1⟩⟩,⟨⟨Qr.2,vX.1⟩,⟨vX.2,YF⟩⟩⟩,⟨⟨⟨Vd,Wr⟩,⟨h2,W3.1⟩⟩,⟨⟨W3.2,Pb⟩,⟨h23,h25⟩⟩⟩⟩,⟨⟨⟨⟨h26,h27⟩,⟨h28,h29⟩⟩,⟨⟨h3,h31⟩,⟨h34,h35⟩⟩⟩,⟨⟨⟨h4,h5⟩,⟨h6,h8⟩⟩,⟨⟨h9,QH⟩,⟨QH,QH⟩⟩⟩⟩⟩ (by decide+kernel)
private theorem P7 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (gr:g<=r) (X4:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-8<=d) (gp:64∣g) (pd:8∣d) (pt:8∣k-r+w) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*O7:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:=bn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h8:=_t8 k0
 have h9:=_t9 so
 have YF:=Bh8 dp ge
 have Qe:0<=g-64:=by omega
 have W3:0<=r-g:=by omega
 have Pb:0<=w+r-2*g \/0<=r+i-2*g:=by lia
 have h25:0<=O7:=OD pos floor
 have h26:0<=O7-8*k+4*w+34+31*i:=OD pos floor
 by_contra! bad65
 have KG:0<= -1-((135)*k+(150)*r+(-75)*e+(-21)*w+(-150)*g+(276)*i+(-350)*v+(150)*d+(4)*O7):=OC bad65
 obtain Pb|Pb:=Pb
 .linarith only[KG,YF,Qe,h2,W3,Pb,h25,h26,h4,h6,h9]
 .linarith only[KG,YF,Qe,h2,Pb,h25,h26,h4,h6,h8,h9]
private theorem P8 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1 ->e=1) (kn:k=r-w) (vr:v=1 ->2<=r) (lg:g-d<=r+i) (db:-8<=d) (gp:64∣g) (pd:8∣d) (pt:8∣k-r+w) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*O7:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:=bn
 have h4:=_t4 iv
 have h6:=_t6 eu
 have h7:0<=r:=OC rn
 have h8:=_t8 k0
 have h9:=_t9 so
 have YH : 0 <= r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 <= d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 <= k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h30 : 0 <= r-1 \/ 0 <= -e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 <= d-g \/ 0 <= r-7 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 <= 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h37:0<=O7:=OD pos floor
 by_contra! bad65
 have KG:0<= -1-((135)*k+(150)*r+(-75)*e+(-21)*w+(-150)*g+(276)*i+(-350)*v+(150)*d+(4)*O7):=OC bad65
 obtain h34|h34:=h34
 .obtain h30|h30:=h30
  .linarith only[KG,h2,h23,h25,h30,h34,h36,h37,h6,h9]
  .linarith only[KG,h2,h23,h25,h30,h34,h37,h7,h8,h9]
 .first | linarith | omega
private theorem P9 (st:YC i b v k r e w) (an:0<=a) (AGd:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:Asq g k r w d)
  (ge:4<=g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1→a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d< -g ->(8*d= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d= -2/\g<=40/\(k-r+w)%4=2)) (db:-8<=d) (gp:64∣g) (pd:8∣d) (pt:8∣k-r+w) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*O7:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:=bn
 have h3:=vn
 have h4:=_t4 iv
 have h5:=en
 have h6:=_t6 eu
 have h9:=_t9 so
 have TD:=an
 have Qr:=Cd7 er
 have YF:=Bh8 dp ge
 have Vd:0<=d+8:=by omega
 have Qe:0<=g-64:=by omega
 have W3:0<=w-2*g-a+r/\ 0<= -(w-2*g-a+r):=by omega
 have Pb:0<=2*r+i-4*v-w:=by omega
 have YH:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;lia
 have h26:0<=g+24*d \/0<=8*d+g-1 \/0<= -8*d-g-1 \/0<=9*g-8*(k-r+w) \/0<=8*(k-r+w)-11*g:=OD bl pd
 have h31:0<=3*r-2*g-a+2*i-3*v-1 \/0<=3*(g/3)-g:=by
  by_cases Kw:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl Kw
  have ie:i=0/\v=0/\w=2*r:=OG Kw wm wv ii vn
  have small:a+e<=1:=OE wp wm ie
  have par:3*(r-e)=2*g+a-3*e:=OD wm ie
  have eq:a=e:=OG er par small an en
  have ze:a=0/\e=0:=OF eq small an en
  right
  clear * - ze wm ie
  omega
 have h34:0<=O7:=OD pos floor
 by_contra! bad65
 have KG:0<= -1-((135)*k+(150)*r+(-75)*e+(-21)*w+(-150)*g+(276)*i+(-350)*v+(150)*d+(4)*O7):=OC bad65
 obtain h25|h25|h25:=h25
 .first | linarith | omega
 .obtain h31|h31:=h31
  .obtain h26|h26|h26|h26|h26:=h26
   .linarith only[Qe,h25,h26]
   .linarith only[h25,h26]
   .linarith only[YF,h26]
   .first | linarith | omega
   .obtain SX|SX:=lt_or_ge r 43
    .linarith only[TD,Qe,W3,Pb,h3,h4,SX]
    .obtain hh5|hh5:=lt_or_ge k 46
     .obtain hh6|hh6:=lt_or_ge i 1
      .linarith only[KG,YF,Qe,W3,YH,h26,h3,h31,h34,hh5,hh6]
      .obtain hh7|hh7:=lt_or_ge ((r-e)/2) 22
       .obtain hh8|hh8:=lt_or_ge k 45
        .linarith only[KG,Qr,YF,Qe,YH,h26,h34,h4,SX,hh7,hh8]
        .linarith only[KG,Vd,YH,h25,h34,h4,h6,SX,hh6,hh8]
       .linarith only[KG,Qr,Vd,YH,h25,h26,h34,h4,h5,hh6,hh7]
     .first | linarith | omega
  .linarith only[h25,h31]
 .first | linarith | omega
theorem SFk (node:g=0 ->(i=1 \/v=1) ->e=0) (WW:g=0 ->r=1 ->w=1 ->k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=3) {O7:ℤ} (pos:0<=O7) (floor:8*k-4*w-34-31*i<=O7):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*((2:ℤ)^l*D)+4*O7:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have AGd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have AGd:=Int.dvd_iff_emod_eq_zero.mp AGd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:64∣g:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:64∣z:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:8∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:8∣k-r+w:=by
  have hu:8∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-8<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .exact P6 st an AGd te par dp g0 wi zero z3 zl (node g0) (WW g0) db gp pd pt pos floor
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .exact P7 st an AGd te par dp ge ve gr X4 fd wf wc db gp pd pt pos floor
 .exact P8 st an AGd te par dp ge ve kn vr lg db gp pd pt pos floor
 have bl:24*((2:ℤ)^l*D)< -g ->(8*((2:ℤ)^l*D)= -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)= -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)= -2/\g<=40/\(k-r+w)%4=2):=by
  intro KG
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo KG
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact P9 st an AGd te par dp ge ve wm wv va wp bl db gp pd pt pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongShort69
