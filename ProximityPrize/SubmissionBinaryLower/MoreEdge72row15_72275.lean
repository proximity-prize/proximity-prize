import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
private def KB (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def MH (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def oU:=0x274ec804a4258e3484b001306e4344f80d0
private def kY:=0x2740f959009484b1c6909600260dc8d88d1
private def iZ:=0x4e81f2b20149638d212c004c1b954a40d0
private def oJ:=0x5ec7617a492c70957c004c1b99f2
private def rZ:=0x17b1f05e93484b1cc20e004c1b99f2
private def jY:=0x14602cc43161708b004318758e06bcb1586586b1c8eb963924b233858
private def oK:=0xf704a13039a20da041c8be0e1a1e8250e92874f838
private def tY:=0x8542e0108520040f803205964810c8
private def yG:=0x4280132e0108520040f8032059091c9
private def yH:=0x8500265c04a40081f00640b28908c8
private def qY:=0x1a2a13e4a4024d8832059812
private def zI:=0xd108e13e610a42b8832059812
private def _hc:=0x1d31c2e1164934b1175c5d470732595c22c6301d72c1ba168dd0b4b8458
private def yF:=0x475cb249a58ab1c1ba16218f58e10e4b18c1d471d6381a36038
private def _he:=0x4934b156383742c4315872c21c963183a8e3ac70342c0703ae58
private def _hf:=0x11612c90916875cb25fc5a24d2c084164c8ae1160b14b18c1d471d6386e042459
private def _hg:=0x475cb2b845a24d2c378e5289269614a4b18c1d471d6385606e859
private def _hh:=0x48d8b028387819af3cfe8e9c5ccf24036781f2f3c1fb9621a4b066a591f2f3c3359608dcb03e1278
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s (_n 1) Xr))
private abbrev _q1:=(_p (_s (_s (_n 1) QX) SQ))
private abbrev _q2:=(_p (_a (_s (_s (_m 2 OK) Os) (_m 4 SQ)) (_m 3 QX)))
private abbrev _q3:=(_p (_s (_s OB Xr) (_m 2 Xw)))
private abbrev _q4:=(_p (_s (_a (_m 2 Xw) Xr) OB))
private abbrev _q5:=(_p (_a Qh QN))
private abbrev _q6:=(_p (_s UC (_m 4 QN)))
private abbrev _q7:=(_p (_a (_s Rw UC) (_m 4 QN)))
private abbrev _q8:=(_p (_s QN (_n 128)))
private abbrev _q9:=(_p (_s (_n 128) QN))
private abbrev ANZ:=(LF (_s (_s (_s (_m 8 OK) (_m 4 Os)) (_n 34)) (_m 31 QX)) ADV)
private abbrev ARF:=(_p (_s QN (_n 256)))
private abbrev AYH:=(OM (_p (_s (_s (_s OB Os) OK) QN)) (OM (_p (_s (_a (_s OK OB) Os) QN)) (oG (_p (_a (_s OK OB) Os)) (_p (_s (_s OB Os) OK)))))
private abbrev ASB:=(OM (_p Qh) (OM (_p (_s (_s (_s OB Os) OK) QN)) (OM (_p (_s (_a (_s OK OB) Os) (_m 3 QN))) (_p (_s OX (_m 4 QN))))))
private abbrev AYn:=(OM (_p Qh) (OM (_p (_s (_s (_s OB Os) OK) QN)) (_p (_s (_a (_s OK OB) Os) QN))))
private abbrev AXq:=(OM (_p (_g SQ)) (oG (_p (_s OB (_n 2))) (_p (_g Os))))
private abbrev AeA:=(_p (_s (_a OB QX) Os))
private abbrev Ae6:=(OM (_p Os) (_p (_a OK Os)))
private abbrev AY3:=(OM (_p (_s UC (_m 8 QN))) (OM (_p (_s Qh (_m 6 QN))) (OM (_p (_a (_a (_s (_s (_m 3 QN) lA) (_m 2 UC)) Os) OB)) (_p (_a (_a (_s (_m 6 QN) (_m 2 UC)) OB) QX)))))
private abbrev AkQ:=(_p (_a (_a (_s Qh UC) OB) QX))
private abbrev AfZ:=(_p (_a (_s OK OB) Os))
private abbrev AmO:=(_p (_s (_s OB Os) OK))
private abbrev AtP:=(OM (_p (_s UC (_m 8 QN))) (OM (_p Qh) (OM (_p (_s (_a (_s (_m 5 QN) OK) OB) Os)) (_p (_s (_a (_s OK OB) Os) (_m 9 QN))))))
private abbrev AvI:=(_p (_a (_s (_s Os (_m 2 UC)) lA) OB))
private abbrev Ay3:=(_p (_s (_s (_a (_m 2 UC) lA) OB) Os))
private abbrev A1w:=(_p (_s (_s (_a (_m 2 OB) QX) (_m 4 SQ)) Os))
private abbrev AwK:=(OM (_p (_s UC (_m 12 QN))) (OM (_p (_s (_m 4 QN) UC)) (_p (_s Rw UC))))
private abbrev BA5:=(OM (_p (_g SQ)) (oG (_p (_s lA (_n 1))) (_p (_s (_n 1) lA))))
private abbrev BB7:=(_p (_s (_a (_a (_s (_a (_m 4 UC) (_m 4 OB)) (_m 2 Xr)) (_m 5 QX)) (_n 2)) (_m 5 Os)))
private abbrev BE7:=(OM (_p (_g SQ)) (_p (_s OB (_n 2))))
private abbrev BJ9:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 OB) (_m 25 Xr)) (_m 15 UC)) (_m 23 QX)) (_m 30 SQ)) (_m 10 Qh)) (_m 21 Xr)) (_m 8 Rw)) (_m 2 OX)) (_m 1 ADV))))
private abbrev BNo:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 62 OB) (_m 62 Xr)) (_m 37 UC)) (_m 57 QX)) (_m 76 SQ)) (_m 25 Qh)) (_m 19 Rw)) (_m 4 OX)) (_m 2 ADV))))
private abbrev BbW:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 10 OK) (_m 66 OB)) (_m 76 Xr)) (_m 45 UC)) (_m 91 QX)) (_m 100 SQ)) (_m 30 Qh)) (_m 31 Rw)) (_m 5 OX))))
private abbrev Bdf:=(_p (_s (_n (-1)) (_a (_a (_a (_s (_a (_s (_s (_a (_m 6 OK) (_m 35 OB)) (_m 40 Xr)) (_m 24 UC)) (_m 52 QX)) (_m 80 SQ)) (_m 16 Qh)) (_m 12 Rw)) (_m 3 OX))))
private abbrev Bm9:=(OM (_p (_s UC (_m 8 QN))) (_p (_s (_m 4 QN) UC)))
private abbrev BsL:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 25 OB) (_m 25 Xr)) (_m 15 UC)) (_m 23 QX)) (_m 30 SQ)) (_m 10 Qh)) (_m 21 (_n 0))) (_m 8 Rw)) (_m 2 OX)) (_m 1 ADV))))
section ProofsMoreEdge72row15_72275
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxm:VY:=⟨758,4986,-5744,-3410,5183,-7000,2274,0,1705,379⟩
private theorem LR (Q:AAj i v k r e w g a c x D h) (S:Ah5 i v k r e w g a c x D h)
 (W:256<=h):0<=uxm.value i v k r e g c x D:=by
 obtain ⟨N,b,F,d,G,T,U,O,f,H,K,P,j⟩:=Q
 obtain ⟨L,V,C,l,m,n,o,B,p,A⟩:=S
 have E:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[VY.value,uxm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=OC hn
 obtain A|A|A:=A
 .omega
 .obtain C|C:=C
  .linarith only[M,K,P,L,C,F,A,E,G,U,O,H]
  .linarith only[M,N,K,P,L,C,F,A,E,G,O,H]
 .obtain B|B|B|B:=B
  .linarith only[M,N,K,L,V,F,B,A,E,G,T,H]
  .linarith only[B,A,E]
  .omega
  .omega
private theorem Lg (A:AAj i v k r e w g a c x D h) (B:Aix i v k r e w g a c x D h)
 (Q:256<=h):0<=uxm.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[VY.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=OC hn
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem Ln (T:AAj i v k r e w g a c x D h) (U:Ah6 i v k r e w g a c x D h)
 (b:256<=h):0<=uxm.value i v k r e g c x D:=by
 obtain ⟨N,d,O,f,E,V,j,F,W,P,G,l,m⟩:=T
 obtain ⟨Q,S,H,n,B,o,p,q,s,t,u,K,L,y,z,Ua,Ub,A⟩:=U
 have C:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[VY.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=OC hn
 obtain A|A|A|A:=A
 .obtain B|B|B:=B
  .omega
  .linarith only[B,A,C]
  .linarith only[M,N,G,S,B,K,L,A,C,E,V,F]
 .obtain H|H:=H
  .omega
  .omega
 .linarith only[M,N,G,Q,O,K,L,A,C,E,F,W,P]
 .linarith only[M,G,Q,S,O,K,L,A,C,E,F,P]
private theorem Lo (W:AAj i v k r e w g a c x D h) (b:Ah9 i v k r e w g a c x D h)
 (f:256<=h):0<=uxm.value i v k r e g c x D:=by
 obtain ⟨H,T,d,j,B,l,m,N,O,K,C,L,U⟩:=W
 obtain ⟨P,n,o,V,p,A,q,s,t,u,y,M,Q,S,E⟩:=b
 have F:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[VY.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=OC hn
 obtain A|A|A|A:=A
 .linarith only[G,H,C,L,V,A,M,Q,S,F,B,N,O]
 .linarith only[G,H,C,P,A,M,Q,S,F,B,N,O,K]
 .obtain E|E:=E
  .have hr:6*g-10*h<=5*r+3*i:=by clear * - N A M O T;omega
   have hk:2*g-r<=2*k+3*i:=by clear * - N M O T;omega
   rcases le_or_gt (1:ℤ) i with lo|lo
   .linarith only[lo,hr,hk,G,C,L,P,E,F,B,K]
   rcases le_or_gt e (0:ℤ) with low|low
   .linarith only[low,hr,hk,G,H,C,L,P,E,F,K]
   have K3:6*g-10*h+1<=5*r:=by clear * - hr lo low B U;omega
   have K2:2*g-r+1<=2*k:=by clear * - hk lo low B U;omega
   linarith only[K3,K2,G,H,C,L,P,E,F,B,K]
  .linarith only[G,H,C,L,P,A,d,M,E,F,B,N,K]
 .linarith only[G,H,C,L,V,A,M,Q,S,F,B,O,K]
theorem Rit (height:256<=h):uxm.AJK h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact LR base cur height
 .exact Lg base cur height
 .exact Ln base cur height
 .exact Lo base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_72275
section ProofsEdgeRefund13x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyU:VY:=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem K8 (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (f:h=128) (W:0<=NB) (P:8*k-4*w-34-31*i<=NB):0<=uyU.value i v k r e g c x D+2*NB:=by
 obtain ⟨K,o,M,p,L,Q,n,j,q,G,N,U,S⟩:=l
 obtain ⟨F,V,b,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-128/\ 0<=128-h:=OC f
 have hg:¬0<g:=OD F f
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*NB by
  simp only[VY.value,uyU,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*NB):=OC hn
 exact AMY 17 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),(0:ℤ),NB] [AYH,ASB,AYn,_q8,_q9,(_p UC),(_p (_g UC)),(_p Rw),BNo,(_p QX),_q0,_q1,(_p OX),AXq,ANZ,(_p OB),_q3,_q4,_q5,AeA,(_p ADV),Ae6,_q2,(_p (_a OK QX))] (_C 11 (-1) (_W 0x43824057) (_J 21 (_J 0 (_W 0x69c71ec05f0b0045f07a5417c7026a59685e1c5c0eae07426a58) (_J 0 (_J 1 (_W oU) (_J 1 (_W 0x42400) (_J 1 (_W kY) (_W iZ)))) (_J 2 (_J 13 (_W oJ) (_C 11 0 (_W 0x2113c62057) (_W rZ))) (_J 2 (_W 0x8020) (_W 0x42bc02))))) (_J 0 (_W 0x1c8d247cc2522286901600260dc9b9690) (_J 0 (_J 1 (_W oU) (_J 1 (_W 0x42400) (_J 1 (_W kY) (_W iZ)))) (_J 2 (_J 13 (_W oJ) (_C 11 0 (_W 0x2113c62057) (_W rZ))) (_J 2 (_W 0x8020) (_W 0x42bc02))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P,Q,S.1,S.2,U,V,W,b,j,n⟩ (by decide+kernel)
private theorem K9 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=128) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=uyU.value i v k r e g c x D+2*NB:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-128/\ 0<=128-h:=OC A
 have hg:0<g:=OD B A
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*NB by
  simp only[VY.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*NB):=OC hn
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem Kj (W:AAj i v k r e w g a c x D h) (b:Ah6 i v k r e w g a c x D h)
 (T:h=128) (M:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=uyU.value i v k r e g c x D+2*NB:=by
 obtain ⟨l,m,G,n,C,O,o,H,d,U,K,p,V⟩:=W
 obtain ⟨P,f,q,Q,A,s,t,u,y,z,Ua,j,N,Ub,Uc,Ud,Ue,B⟩:=b
 have E:0<=h-128/\ 0<=128-h:=OC T
 have hg:0<g:=OD P T
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*NB by
  simp only[VY.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*NB):=OC hn
 exact AMY 24 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),a,NB] [AwK,AY3,_q0,_q8,_q9,ANZ,_q1,_q2,(_p OX),BNo,(_p ADV),AkQ,(_p OB),_q6,_q7,(_p Rw),_q3,_q4,(_p lA),(_p (_s Xr SQ)),AfZ,AmO] (_C 11 (-1) (_W 0x430809e2) (_J 1 (_J 0 (_W jY) (_J 0 (_W 0x52400) (_W 0x18862c2e116008630eb1c0d7962b0cb0d639ce72c724960670b08c058))) (_J 1 (_J 0 (_W jY) (_J 0 (_W 0xbd8e859691268048c84e012102c0f8110) (_W 0x3446584252c14630eb1c0e596294cb0e4399ad2c724960670b08c058))) (_J 1 (_W 0x44434f433287a15e43c92aa9e47338f0268581262c24d9633a8b047ce781182ca44c1e11dc4f0332879) (_W 0x5180b3c92595c22c4b0c61d63811b2c689963d8afe963924b110c59))))) 22 ⟨A,B,C,E.1,E.2,F,G,H,K,L,M,N,O,P,Q,U,V.1,V.2,d,f,j.1,j.2⟩ (by decide+kernel)
private theorem L5 (b:AAj i v k r e w g a c x D h) (d:Ah9 i v k r e w g a c x D h)
 (U:h=128) (K:0<=NB) (Q:8*k-4*w-34-31*i<=NB):0<=uyU.value i v k r e g c x D+2*NB:=by
 obtain ⟨V,l,f,m,B,n,o,L,M,N,C,O,p⟩:=b
 obtain ⟨P,j,q,W,s,A,t,u,y,z,Ua,E,S,T,F⟩:=d
 have G:0<=h-128/\ 0<=128-h:=OC U
 have hg:0<g:=OD P U
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*NB by
  simp only[VY.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*NB):=OC hn
 exact AMY 25 5 [x,r,w,k,h,D,i,v,c,g,e,(0:ℤ),a,NB] [AtP,_q0,(_p OX),AvI,Ay3,BA5,_q8,_q9,BNo,(_p ADV),_q2,(_p lA),(_p Rw),_q5,_q6,ANZ,A1w,BB7,(_p QX),_q7,_q1,(_p (_s Xr SQ))] (_J 0 (_W 0x47a00f251458198c3c09e164a088f24c86784f32c0fc160668b313107a26433c33596179ccf04aea78) (_J 0 (_W 0x4a28b033187813c2c37a1647a00f04c86784f32c0fc160668b237a67a26433c33596179ccf0504478) (_J 0 (_J 5 (_W 0x5887774387c1c2f0e2e471a40083494418e6e4705404d4b0f638) (_W 0x60c74c43bba1c3e0e17873a400834945c8e6e4705406e4b0f638)) (_W 0x124b2c548e588710c0a8fc8e0a8094968088fe9684a4b0f40694b13e38)))) 22 ⟨A,B,C,E.1,E.2,F,G.1,G.2,H,K,L,M,N,O,P,Q,S,T,V,W,f,j⟩ (by decide+kernel)
theorem RfR (height:h=128):uyU.Afq 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact K8 base cur height pos floor
 .exact K9 base cur height pos floor
 .exact Kj base cur height pos floor
 .exact L5 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund13x72
section ProofsTEdgeCost13x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem LC (j:AAj i v k r e w g a c x D h) (l:Ah5 i v k r e w g a c x D h)
 (n:h=128):0<=uyH.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,d,m,f,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have S:0<=h-128/\ 0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[VY.value,uyH,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=OC hn
 exact AMY 16 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2)] [AXq,ASB,(_p Rw),(_p UC),(_p (_g UC)),(OM (_p (_s OB (_n 2))) (OM (_p (_g OB)) (OM (_p (_s Os (_n 2))) (_p (_g Os))))),AYH,BbW,(_p QX),_q3,_q4,_q0,_q5,(_p OX),_q8,_q9,AYn,AeA,_q1,Ae6,(_p OB),_q2,(_p (_a OK QX))] (_C 11 (-1) (_W 0x21408e0057) (_J 6 (_J 19 (_W 0x15206c5607196d41a148258ec1c4638ab2) (_W 0x811cf1c08196dac702c16471c63a1f62c14628e61872b83a)) (_J 6 (_J 1 (_W 0x3c458c700480834a58ead07000231c558291) (_J 1 (_W 0x210fc81) (_J 1 (_C 3 384 (_J 0 (_J 5 (_W 0x409b42904b1d280e03c4238ab0020c638) (_J 5 (_W 0xcb8f409b42924b1c280e0204238ab0020c638) (_J 5 (_W 0x52c76d0a412c742c03c4238ab0020c638) (_W 0xcb8e27b42924b1c2d0e0204238ab0020c638)))) (_W 0x4009e519c00)) (_J 0 (_W 0x102106387ea45a148011e20b4381471562c638) (_C 11 0 (_W 0x211dc009e0) (_W 0x1971c016631e342924b1c5f0e051c558011)))) (_C 3 128 (_J 0 (_J 5 (_W 0x40a2904b1d280e0004388471560d0c638) (_J 5 (_W 0xcb8f40a2924b1c280e0004008471560d0c638) (_J 5 (_W 0x52c78a412c742c0004388471560d0c638) (_W 0xcb8e2ba924b1c2d0e0004008471560d0c638)))) (_W 0x8013c0fca0)) (_J 0 (_W 0x102106387e04948011e20b4381471560d0c638) (_C 11 0 (_W 0x211dc009e0) (_W 0x1971c016631ea924b1c5f0e0004638ab069))))))) (_J 16 (_C 3 0 (_W 0xef1971c9f0166a49ad2c7034007c638ab2) (_J 0 (_W 0x408c18f94934811e20b4381471562c638) (_C 11 0 (_W 0x211fc009e0) (_W 0xcb8e0083f631ca926b4b1c5f0e0004638ab2)))) (_J 16 (_W 0x4207e6) (_W 0x207e1077)))))) 23 ⟨A,B,C,E.1,E.2,F,G,H,K,L.1,L.2,M,N,O,S.1,S.2,U,V,W,b,d,f,m⟩ (by decide+kernel)
private theorem LI (A:AAj i v k r e w g a c x D h) (B:Aix i v k r e w g a c x D h)
 (Q:h=128):0<=uyH.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128/\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[VY.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=OC hn
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem LL (f:AAj i v k r e w g a c x D h) (j:Ah6 i v k r e w g a c x D h)
 (m:h=128):0<=uyH.value i v k r e g c x D:=by
 obtain ⟨G,n,V,o,C,Q,p,H,l,b,E,q,M⟩:=f
 obtain ⟨d,W,A,L,s,t,u,y,z,Ua,Ub,K,N,Uc,O,Ud,Ue,B⟩:=j
 have P:0<=h-128/\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[VY.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=OC hn
 exact AMY 18 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),a] [Bm9,AY3,_q0,(_p OX),BbW,(_p QX),_q2,AfZ,AmO,_q7,_q3,_q4,AkQ,BE7,_q8,_q9,(_p OB),_q1,(_p (_s Xr SQ)),(_p Rw),_q6,(_p lA)] (_J 1 (_W 0x220659751c851591d2e0e408010981c140b01e72c4d1) (_J 1 (_C 11 (-1) (_W 0x434808e2) (_C 3 0 (_J 0 (_W 0xe35c8c6292a49589b03620684b1c8d0) (_W 0xef0971e8b54b1c2b13e07c06801a548090)) (_J 13 (_J 0 (_W 0x2ea390a020658591d2e0e408010981c140b0e31ccd0) (_W 0x20420c711d8c75c4159ad0e00d004148090)) (_C 11 0 (_W 0x2115c208e2) (_J 0 (_W 0x7ac7c2065a0a2b239751c2e0e40801019c2c140b06d1ccd0) (_W 0x233e5e1032f678e17072040080fb160a058150591c410)))))) (_J 1 (_W 0x5d47140389a1c08996c484b32a3bd237422070d07c0a3cb0ea39) (_W 0x37c385c1c08196ee8ac8f008010660502c079cb0ea39)))) 22 ⟨A,B,C,E,F,G,H,K.1,K.2,L,M.1,M.2,N,O,P.1,P.2,Q,V,W,b,d,l⟩ (by decide+kernel)
private theorem LP (U:AAj i v k r e w g a c x D h) (V:Ah9 i v k r e w g a c x D h)
 (b:h=128):0<=uyH.value i v k r e g c x D:=by
 obtain ⟨B,d,W,f,C,j,l,L,M,N,E,O,m⟩:=U
 obtain ⟨P,n,o,T,p,A,q,s,t,u,y,F,Q,S,G⟩:=V
 have H:0<=h-128/\ 0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[VY.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=OC hn
 exact AMY 20 5 [x,r,w,k,h,D,i,v,c,g,e,(0:ℤ),a] [AtP,(_p QX),_q0,(_p OX),AvI,Ay3,BA5,_q8,_q9,BbW,_q2,(_p lA),(_p Rw),_q5,_q6,A1w,BB7,_q7,_q1] (_J 0 (_W 0x11162c02cc7221a59e51c470e94e52d728e2381549607c8b029258) (_J 0 (_W 0x416638a6222c58e51c470e9cb1d728e2381549607c8b021a58) (_J 0 (_J 6 (_W 0x37c38951c4d0e33c70aa3869489b1ce78e0f80bd9631070f238) (_W 0x3363bbe1c4a8e26872aa386948cf1ce78e0f80bd960580b0f238)) (_W 0x7b8030e01c88696344717a39e91072d5e8e23814a960868b0b238)))) 19 ⟨A,B,C,E,F.1,F.2,G,H.1,H.2,K,L,M,N,O,P,Q,S,T,W⟩ (by decide+kernel)
theorem RfD (height:h=128):uyH.AJK h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact LC base cur height
 .exact LI base cur height
 .exact LL base cur height
 .exact LP base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost13x70
section ProofsEdgeRefund12x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyT:VY:=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem K4 (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (f:h=128) (U:0<=NB) (P:8*k-4*w-34-31*i<=NB):0<=uyT.value i v k r e g c x D+1*NB:=by
 obtain ⟨L,o,M,p,K,Q,n,j,q,G,N,V,S⟩:=l
 obtain ⟨F,W,b,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-128/\ 0<=128-h:=OC f
 have hg:¬0<g:=OD F f
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*NB by
  simp only[VY.value,uyT,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*NB):=OC hn
 exact AMY 19 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),(0:ℤ),NB] [AYH,ASB,AYn,_q8,_q9,(_p UC),(_p (_g UC)),(_p Rw),BsL,_q0,(_p QX),_q1,(_p OX),AXq,ANZ,(_p OB),_q3,_q4,(_p ADV),_q5,AeA,Ae6,_q2,(_p (_a OK QX))] (_C 11 (-1) (_W 0x4382504f) (_J 21 (_J 0 (_W oK) (_J 0 (_J 1 (_W tY) (_J 1 (_W 0x42400) (_J 1 (_W yG) (_W yH)))) (_J 2 (_J 13 (_W qY) (_C 11 0 (_W 0x2113c6304f) (_W zI))) (_J 2 (_W 0x8020) (_W 0x42bc02))))) (_J 0 (_W _hc) (_J 0 (_J 1 (_W tY) (_J 1 (_W 0x42400) (_J 1 (_W yG) (_W yH)))) (_J 2 (_J 13 (_W qY) (_C 11 0 (_W 0x2113c6304f) (_W zI))) (_J 2 (_W 0x8020) (_W 0x42bc02))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P,Q,S.1,S.2,U,V,W,b,j,n⟩ (by decide+kernel)
private theorem K5 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=128) (F:0<=NB) (G:8*k-4*w-34-31*i<=NB):0<=uyT.value i v k r e g c x D+1*NB:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-128/\ 0<=128-h:=OC A
 have hg:0<g:=OD B A
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*NB by
  simp only[VY.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*NB):=OC hn
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem K6 (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (U:h=128) (C:0<=NB) (L:8*k-4*w-34-31*i<=NB):0<=uyT.value i v k r e g c x D+1*NB:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0<=h-128/\ 0<=128-h:=OC U
 have hg:0<g:=OD S U
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*NB by
  simp only[VY.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*NB):=OC hn
 exact AMY 20 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),a,NB] [AwK,AY3,(_p ADV),_q0,(_p OX),BJ9,_q1,_q8,_q9,ANZ,(_p OB),_q2,AkQ,BE7,_q7,_q6,(_p QX),(_p Rw),_q3,_q4,(_p lA),AfZ,AmO] (_C 11 (-1) (_W 0x42c11cc3) (_J 1 (_J 0 (_W yF) (_J 0 (_W 0x53400) (_W _he))) (_J 1 (_J 0 (_W yF) (_J 0 (_J 13 (_W 0x73124d8e42922e80090010a8) (_W 0x6b8e41f6520008480010a8)) (_W (MH _he 107 0x1e88007000ea2001403440003 43 0x5)))) (_J 1 (_W _hf) (_W _hg))))) 23 ⟨A,B,C,E,F,G,H,K.1,K.2,L,M,N,O,P,Q,S,V,W,b.1,b.2,j,l.1,l.2⟩ (by decide+kernel)
private theorem K7 (f:AAj i v k r e w g a c x D h) (j:Ah9 i v k r e w g a c x D h)
 (W:h=128) (B:0<=NB) (P:8*k-4*w-34-31*i<=NB):0<=uyT.value i v k r e g c x D+1*NB:=by
 obtain ⟨b,l,d,m,G,n,o,H,K,Q,C,L,p⟩:=f
 obtain ⟨O,q,s,S,t,A,u,y,z,Ua,Ub,E,T,U,M⟩:=j
 have N:0<=h-128/\ 0<=128-h:=OC W
 have hg:0<g:=OD O W
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*NB by
  simp only[VY.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*NB):=OC hn
 exact AMY 24 5 [x,r,w,k,h,D,i,v,c,g,e,(0:ℤ),a,NB] [AtP,(_p ADV),(_p OX),AvI,Ay3,BJ9,_q0,_q2,(_p lA),_q5,BA5,_q8,_q9,_q6,ANZ,(_p Rw),_q7,A1w,BB7,(_p QX),_q1,(_p SQ),(_p Xr)] (_J 0 (_W _hh) (_J 0 (_W (MH _hh 181 0x262a9d955dffc41ae79cb33e85420357c01 10 0x1f89)) (_J 0 (_C 1 358 (_W 0x5e8869d15c1cb78e548770360140a7b84414490) (_J 10 (_W 0x2e43b741d4d31412ccb8e328170a83a1125c02844090) (_W 0x810227922c858011684808b0080010))) (_W 0x16bd2c92099e5778b0b4389ff2c890968743cf38fe58101d3d09f9644074f04fe5852121e58)))) 23 ⟨A,B,C,E.1,E.2,F,G,H,K,L,M,N.1,N.2,O,P,Q,S,T,U,b,d,l,m⟩ (by decide+kernel)
theorem RfQ (height:h=128):uyT.Afq 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact K4 base cur height pos floor
 .exact K5 base cur height pos floor
 .exact K6 base cur height pos floor
 .exact K7 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund12x72
section ProofsEdgeRefund14x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyV:VY:=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem L6 (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (f:h=256) (U:0<=NB) (P:8*k-4*w-34-31*i<=NB):0<=uyV.value i v k r e g c x D+1*NB:=by
 obtain ⟨L,o,M,p,K,Q,n,j,q,G,N,V,S⟩:=l
 obtain ⟨F,W,b,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-256/\ 0<=256-h:=OC f
 have hg:¬0<g:=OD F f
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*NB by
  simp only[VY.value,uyV,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*NB):=OC hn
 exact AMY 20 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),(0:ℤ),NB] [AYH,ASB,AYn,ARF,(_p (_s (_n 256) QN)),(_p UC),(_p (_g UC)),(_p Rw),BsL,_q0,(_p QX),_q1,(_p OX),AXq,ANZ,(_p OB),_q3,_q4,(_p ADV),_q5,AeA,Ae6,_q2,(_p (_a OK QX))] (_C 11 (-1) (_W 0x4382504f) (_J 21 (_J 0 (_W oK) (_J 0 (_J 1 (_W tY) (_J 1 (_W 0x42400) (_J 1 (_W yG) (_W yH)))) (_J 2 (_J 13 (_W qY) (_C 11 0 (_W 0x2113c6304f) (_W zI))) (_J 2 (_W 0x8020) (_W 0x42bc02))))) (_J 0 (_W _hc) (_J 0 (_J 1 (_W tY) (_J 1 (_W 0x42400) (_J 1 (_W yG) (_W yH)))) (_J 2 (_J 13 (_W qY) (_C 11 0 (_W 0x2113c6304f) (_W zI))) (_J 2 (_W 0x8020) (_W 0x42bc02))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P,Q,S.1,S.2,U,V,W,b,j,n⟩ (by decide+kernel)
private theorem L7 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=256) (F:0<=NB) (G:8*k-4*w-34-31*i<=NB):0<=uyV.value i v k r e g c x D+1*NB:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-256/\ 0<=256-h:=OC A
 have hg:0<g:=OD B A
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*NB by
  simp only[VY.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*NB):=OC hn
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem L8 (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (U:h=256) (C:0<=NB) (L:8*k-4*w-34-31*i<=NB):0<=uyV.value i v k r e g c x D+1*NB:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0<=h-256/\ 0<=256-h:=OC U
 have hg:0<g:=OD S U
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*NB by
  simp only[VY.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*NB):=OC hn
 exact AMY 21 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),a,NB] [AwK,AY3,(_p ADV),_q0,(_p OX),BJ9,_q1,ARF,(_p (_s (_n 256) QN)),ANZ,(_p OB),_q2,AkQ,BE7,_q7,_q6,(_p QX),(_p Rw),_q3,_q4,(_p lA),AfZ,AmO] (_C 11 (-1) (_W 0x42c11cc3) (_J 1 (_J 0 (_W yF) (_J 0 (_W 0x53400) (_W _he))) (_J 1 (_J 0 (_W yF) (_J 0 (_J 13 (_W 0x73124d8e42922e80090010a8) (_W 0x6b8e41f6520008480010a8)) (_W (MH _he 107 0x1e88007000ea2001403440003 43 0x5)))) (_J 1 (_W _hf) (_W _hg))))) 23 ⟨A,B,C,E,F,G,H,K.1,K.2,L,M,N,O,P,Q,S,V,W,b.1,b.2,j,l.1,l.2⟩ (by decide+kernel)
private theorem L9 (l:AAj i v k r e w g a c x D h) (m:Ah9 i v k r e w g a c x D h)
 (f:h=256) (C:0<=NB) (P:8*k-4*w-34-31*i<=NB):0<=uyV.value i v k r e g c x D+1*NB:=by
 obtain ⟨Q,n,S,o,O,q,s,E,F,T,G,K,j⟩:=l
 obtain ⟨L,p,t,U,u,A,y,z,Ua,Ub,Uc,B,V,W,M⟩:=m
 have N:0<=h-256/\ 0<=256-h:=OC f
 have hg:0<g:=OD L f
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*NB by
  simp only[VY.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*NB):=OC hn
 exact AMY 25 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),a,NB] [AtP,AvI,Ay3,(_p ADV),_q2,(_p lA),(_p OX),BJ9,_q5,_q6,BA5,ARF,(_p (_s (_n 256) QN)),_q0,ANZ,(_p QX),_q1,(_p Rw),_q7,A1w,BB7,_q3,_q4,(_p SQ),(_p Xr),(_p (_s Xr SQ))] (_J 0 (_W (KB _hh 30 0x40002f7e1f71b947687a73f614bdeedbece0d0848177f4a33c9d181)) (_J 0 (_W 0x48d8b028387919af3d7e8e21a4b22ace795592c99a9619acb03e5e783f72c11b9647cbcf0403678) (_J 0 (_C 10 0 (_W 0x4480107f939a2c008002058340458010) (_C 11 357 (_W 0x813a86d2a69123165022808) (_J 10 (_W 0x1e51c2d0f1c875349d07428259971ce50880a05c2a224b8090) (_W 0xe4010222942c058010004b40458010)))) (_W 0x16bd2daef16168713fe5924133c890968743cf58fe5813f2c13f9604074f2a444074f121e58)))) 26 ⟨A,B.1,B.2,C,E,F,G,H,K,L,M,N.1,N.2,O,P,Q,S,T,U,V,W,j.1,j.2,n,o,p⟩ (by decide+kernel)
theorem RfS (height:h=256):uyV.Afq 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact L6 base cur height pos floor
 .exact L7 base cur height pos floor
 .exact L8 base cur height pos floor
 .exact L9 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund14x72
section ProofsMoreEdge72row15_75231
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxn:VY:=⟨6,35,-40,-24,52,-80,16,0,12,3⟩
private theorem Lq (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (n:256<=h):0<=uxn.value i v k r e g c x D:=by
 obtain ⟨O,o,F,p,A,S,j,Q,q,B,G,V,T⟩:=l
 obtain ⟨C,W,H,U,s,t,u,M,K,L⟩:=m
 have N:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[VY.value,uxn,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have E:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=OC hn
 exact AMY 18 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2)] [_q0,(_p Rw),(_p UC),(_p (_g UC)),Bdf,_q1,(_p OX),Ae6,AYH,AYn,ASB,ARF,(_p QX),_q2,(_p OB),_q3,_q4,AXq,_q5,AeA,(_p (_a OK QX))] (_C 5 (-1) (_J 9 (_Z 21 9) (_J 9 (_J 7 (_W 0x9b14f1e2d0e578735c391092c0b06a0d0ee39ca18e38) (_W 0x46a043a8e098b316e051f400744283d0)) (_J 10 (_W 0x63198be8e220684514278e00744283d0) (_J 10 (_W 0x210004f) (_J 10 (_W 0x62069b317d1c044594278e00744283d0) (_W 0x62069b317d1c041445a78e00744283d0)))))) (_C 11 (-1) (_W 0x43420de0) (_J 8 (_J 7 (_W 0xa78e0db2d0e6b8755c381092c0b06a0d0ee39ca18e38) (_W 0x2341f843a8e1993306e051f400744283d0)) (_J 8 (_W 0x468c63317d1c454494278e00744283d0) (_C 2 0 (_J 17 (_W 0x3d33e385a736394f1c8190760462422689d1) (_C 11 0 (_W 0x2111c00fe0) (_W 0x33e39ea5aa9e39008016c08c44d8e022689d1))) (_W 0x8b09637471241bc7a6c60c7c5c16854538e54c7020058)))))) 21 ⟨A,B,C.1,C.2,E,F,G,H,K,L,M,N,O,Q,S,T.1,T.2,U,V,W,j⟩ (by decide+kernel)
private theorem Ls (A:AAj i v k r e w g a c x D h) (B:Aix i v k r e w g a c x D h)
 (Q:256<=h):0<=uxn.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[VY.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=OC hn
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem Lw (p:AAj i v k r e w g a c x D h) (q:Ah6 i v k r e w g a c x D h)
 (s:256<=h):0<=uxn.value i v k r e g c x D:=by
 obtain ⟨F,t,d,u,G,f,y,M,o,j,B,z,K⟩:=p
 obtain ⟨l,Q,T,N,C,Ua,Ub,Uc,Ud,Ue,Uf,H,V,O,L,Ug,Uh,A⟩:=q
 have S:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[VY.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=OC hn
 exact AMY 19 5 [x,r,w,k,h,D,i,v,c,g,e,((r-e)/2),a] [AY3,(_p OX),AwK,Bdf,(_p QX),_q0,AfZ,AmO,_q3,_q4,BE7,_q2,_q7,(OM (_p (_s Qh UC)) (_p (_s (_a OB QX) QN))),(_p (_s Xr SQ)),ARF,Bm9,AkQ,_q1,(_p OB),(_p Rw),_q6,(_p lA)] (_C 11 (-1) (_W 0x42c13c65) (_J 13 (_J 0 (_J 2 (_C 3 0 (_W 0x3123812f2db62d09a0d42a94b8e6a914050e9) (_J 10 (_W 0x188f213c680514f1cb3268aa004829) (_C 11 0 (_W 0x423b8065) (_C 3 2 (_W 0xc70671c570a0340280f2aa23c4004829) (_W 0xc47964f1e0d00a6cc9a20c7004829))))) (_J 2 (_W 0x2919c20) (_W 0x12e1f4068ad30c087a0ca3800502848))) (_J 0 (_J 16 (_J 2 (_C 10 0 (_W 0x2de3c2e234be88500c0952004829) (_C 2 0 (_J 10 (_W 0xc40144713c680514f1cbf189aa004829) (_C 11 0 (_W 0x423f8065) (_W 0x544711c9c3b00d00a6fc626087004829))) (_W 0x22c259928b51bc70a638831d1b0dd1c880166a128171))) (_J 2 (_W 0x2048ce2) (_W 0x12e234121687d20c086f1c290005029))) (_C 3 0 (_W 0x3123812f2db53515a2d42a94b8e6a914f44d0) (_J 10 (_W 0x188f2c14c28a78e599345500940d0) (_C 11 0 (_W 0x423b8065) (_C 3 2 (_W 0x638338e238510a2140795511e200940d0) (_W 0x623cb278e429853664d106380940d0)))))) (_J 0 (_W 0x16e1c5a8e32a0c51634c709e39967b4466cb0ec3869160dc38) (_W 0x1e20152087d01a21810de38e8094370)))) (_J 0 (_W 0x468b47d02e01403021bc71d012848) (_J 0 (_W 0x85107d03e01403021bc71d012848) (_J 0 (_W 0x1d60aa38ca49e399a1c08996959ad11db2c2b0e1a4586b0) (_W 0xb100a3f40688130c087a0a038094170)))))) 23 ⟨A,B,C,E,F,G,H.1,H.2,K.1,K.2,L,M,N,O,Q,S,T,V,d,f,j,l,o⟩ (by decide+kernel)
private theorem Lx (T:AAj i v k r e w g a c x D h) (U:Ah9 i v k r e w g a c x D h)
 (V:256<=h):0<=uxn.value i v k r e g c x D:=by
 obtain ⟨B,W,C,b,E,d,f,M,F,N,G,O,j⟩:=T
 obtain ⟨Q,l,m,S,n,A,o,p,q,s,t,H,P,u,y⟩:=U
 have K:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[VY.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=OC hn
 exact AMY 18 4 [x,r,w,k,h,D,i,v,c,g,e,(0:ℤ),a] [AtP,(_p QX),_q1,_q0,(_p lA),(_p OX),AvI,Ay3,ARF,Bdf,_q2,(_p Rw),_q5,A1w,_q6,_q7] (_J 0 (_W 0x5a8ad09a3d0515e397e1d0fc1dc709638ac1c490) (_J 0 (_W 0x1020b45a874143d17e1d0fc1dc709638ac1c4d0) (_J 0 (_W 0xb28e53c71942583464b70e058370e31c71a63814a2c6d0) (_W 0x2246584d0322518453874270771c550a01c110)))) 16 ⟨A,B,C,E,F,G,H.1,H.2,K,L,M,N,O,P,Q,S⟩ (by decide+kernel)
theorem Riu (height:256<=h):uxn.AJK h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Lq base cur height
 .exact Ls base cur height
 .exact Lw base cur height
 .exact Lx base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_75231
