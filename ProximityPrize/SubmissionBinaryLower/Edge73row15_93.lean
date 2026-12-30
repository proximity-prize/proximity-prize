import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s (_s (_n 1) QX) Rw))
private abbrev _q1:=(_p (_a (_s (_s (_m 2 OB) OK) (_m 4 Rw)) (_m 3 QX)))
private abbrev _q2:=(_p (_s (_n 1) Qh))
private abbrev _q3:=(_p (_s (_s Os Qh) (_m 2 Xw)))
private abbrev _q4:=(_p (_s (_a (_m 2 Xw) Qh) Os))
private abbrev _q5:=(LF (_s (_s (_s (_m 8 OB) (_m 4 OK)) (_n 34)) (_m 31 QX)) lA)
private abbrev _q6:=(_p (_a QN OX))
private abbrev _q7:=(_p (_a (_s Xr UC) (_m 4 OX)))
private abbrev _q8:=(_p (_s UC (_m 4 OX)))
private abbrev _q9:=(OM (_p QN) (OM (_p (_s (_s (_s Os OK) OB) OX)) (_p (_s (_a (_s OB Os) OK) OX))))
private abbrev ANZ:=(OM (_p QN) (OM (_p (_s (_s (_s Os OK) OB) OX)) (OM (_p (_s (_a (_s OB Os) OK) (_m 3 OX))) (_p (_s SQ (_m 4 OX))))))
private abbrev ARF:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 176 Os) (_m 175 Qh)) (_m 105 UC)) (_m 213 QX)) (_m 213 Rw)) (_m 70 QN)) (_m 53 Xr)) (_m 12 SQ)) (_m 3 lA))))
private abbrev AYH:=(OM (_p (_g Rw)) (oG (_p (_s Os (_n 2))) (_p (_g OK))))
private abbrev ASB:=(OM (_p OK) (_p (_a OB OK)))
private abbrev AYn:=(OM (_p (_s UC (_m 12 OX))) (OM (_p (_s (_m 4 OX) UC)) (_p (_s Xr UC))))
private abbrev AXq:=(OM (_p (_s UC (_m 8 OX))) (OM (_p (_s QN (_m 6 OX))) (OM (_p (_a (_a (_s (_s (_m 3 OX) ADV) (_m 2 UC)) OK) Os)) (_p (_a (_a (_s (_m 6 OX) (_m 2 UC)) Os) QX)))))
private abbrev AeA:=(_p (_a (_a (_s QN UC) Os) QX))
private abbrev Ae6:=(OM (_p (_s UC (_m 8 OX))) (OM (_p QN) (OM (_p (_s (_a (_s (_m 5 OX) OB) Os) OK)) (_p (_s (_a (_s OB Os) OK) (_m 9 OX))))))
private abbrev AY3:=(_p (_a (_s (_s OK (_m 2 UC)) ADV) Os))
private abbrev AkQ:=(_p (_s (_s (_a (_m 2 UC) ADV) Os) OK))
private abbrev AfZ:=(_p (_s (_s (_a (_m 2 Os) QX) (_m 4 Rw)) OK))
private abbrev AmO:=(_p (_s (_a (_a (_s (_a (_m 4 UC) (_m 4 Os)) (_m 2 Qh)) (_m 5 QX)) (_n 2)) (_m 5 OK)))
private abbrev AtP:=(OM (_p (_s (_s (_s Os OK) OB) OX)) (OM (_p (_s (_a (_s OB Os) OK) OX)) (oG (_p (_a (_s OB Os) OK)) (_p (_s (_s Os OK) OB)))))
private abbrev AvI:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 Os) (_m 45 Qh)) (_m 27 UC)) (_m 55 QX)) (_m 55 Rw)) (_m 18 QN)) (_m 55 Qh)) (_m 14 Xr)) (_m 3 SQ)) (_m 1 lA))))
private abbrev Ay3:=(OM (_p (_g Rw)) (oG (_p (_s ADV (_n 1))) (_p (_s (_n 1) ADV))))
private abbrev A1w:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 20 OB) (_m 67 Os)) (_m 87 Qh)) (_m 53 UC)) (_m 103 QX)) (_m 103 Rw)) (_m 36 QN)) (_m 51 Qh)) (_m 26 Xr)) (_m 4 SQ))))
private abbrev AwK:=(OM (_p (_s UC (_m 8 OX))) (_p (_s (_m 4 OX) UC)))
section
section ProofsEdge73row15_93
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyA:VY:=⟨0,176,-175,-105,213,-213,70,0,53,12⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem Kj (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (f:256<=h) (V:0<=NB) (Q:8*k-4*w-34-31*i<=NB):0<=uyA.value i v k r e g c x D+3*NB:=by
 obtain ⟨H,o,K,p,E,O,n,j,q,F,L,S,T⟩:=l
 obtain ⟨C,W,P,M,s,t,u,B,y,A⟩:=m
 have N:0<=h-256:=OC f
 have hg:¬0<g:=OD C f
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*NB by
  simp only[VY.value,uyA,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*NB):=OC hn
 exact AMY 17 5 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2),NB] [_q9,ANZ,(_p UC),(_p (_g UC)),_q2,(_p Xr),ARF,(_p QX),_q0,(_p SQ),AYH,(_p (_s OX (_n 256))),(_p Os),ASB,_q5,_q6,_q3,_q4,(_p lA),(_p (_s (_a Os QX) OK)),_q1,(_p (_a OB QX))] (_C 4 (-1) (_J 0 (_Z 22 0) (_J 0 (_J 13 (_W 0x52c71444abc8f08e5a4721403882b8570e1a0755e38) (_W 0x10a9e40a2bc72d2390a14838f81c02b8570e1a0755e38)) (_J 1 (_W 0x16a85346383a21435070250580570ae1c340e7c81d0) (_J 1 (_W 0x2113c00) (_J 1 (_W 0x2d4fc814d18e024286a0e04a0b00ae15c38681c9d1) (_W 0x2d4fc814d18e02b5070250580570ae1c340e4281d0)))))) (_C 11 (-1) (_W 0x434807e4) (_J 10 (_W 0x115d2c79329ae1d87507014750700ae2d03b) (_C 11 0 (_W 0x421f98a4) (_W 0x115d2d79329ae1e80286a0e06a4b00ae2d03b))))) 22 ⟨A,B,C.1,C.2,E,F,G,H,K,L,M,N,O,P,Q,S,T.1,T.2,V,W,j,n⟩ (by decide+kernel)
private theorem L5 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:256<=h) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=uyA.value i v k r e g c x D+3*NB:=by
 obtain ⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-256:=OC A
 have hg:0<g:=OD B A
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*NB by
  simp only[VY.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*NB):=OC hn
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private theorem L6 (j:AAj i v k r e w g a c x D h) (l:Ah6 i v k r e w g a c x D h)
 (b:256<=h) (d:0<=NB) (K:8*k-4*w-34-31*i<=NB):0<=uyA.value i v k r e g c x D+3*NB:=by
 obtain ⟨C,o,U,p,E,S,q,L,m,f,F,s,M⟩:=j
 obtain ⟨V,O,t,T,A,u,y,z,Ua,Ub,Uc,n,N,Ud,P,Ue,Uf,B⟩:=l
 have H:0<=h-256:=OC b
 have hg:0<g:=OD V b
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*NB by
  simp only[VY.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*NB):=OC hn
 exact AMY 20 5 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2),NB,a] [AYn,AXq,(_p QX),_q2,(_p SQ),ARF,(_p (_s OX (_n 256))),_q5,_q1,_q3,_q4,AeA,(_p (_s Qh Rw)),(OM (_p (_g Rw)) (_p (_s Os (_n 2)))),(_p Os),_q7,_q0,_q8,(_p lA),(_p Xr),(_p ADV),(_p (_a (_s OB Os) OK)),(_p (_s (_s Os OK) OB))] (_C 11 (-1) (_W 0x42238cc3) (_J 1 (_J 0 (_W 0x74c70feb9520e3c8b48e02814240028748e048910) (_J 0 (_W 0x53000) (_W 0xb48e69071e482814478e0014054cb024088570))) (_J 1 (_J 0 (_W 0x74c70feb9520e3c8b48e02814240028748e048910) (_J 0 (_J 13 (_W 0x4574b8555c01a83bae1d8028ea0e3c8550) (_C 11 0 (_W 0x422b88c3) (_W 0x457cba53a638ae42af1d80288d4163c8550))) (_W 0xbd8e690715482814358e0014054cb0b4088570))) (_J 1 (_W 0x3a63913d2c084164730b03205c15d2d528e0581bc961a3281b5162607027a59) (_W 0xd71b01c520f3c905028fa000a15c38fe0d239))))) 23 ⟨A,B,C,E,F,G,H,K,L,M.1,M.2,N,O,P,S,T,U,V,d,f,m,n.1,n.2⟩ (by decide+kernel)
private theorem L7 (V:AAj i v k r e w g a c x D h) (W:Ah9 i v k r e w g a c x D h)
 (T:256<=h) (d:0<=NB) (B:8*k-4*w-34-31*i<=NB):0<=uyA.value i v k r e g c x D+3*NB:=by
 obtain ⟨C,f,b,j,E,l,m,M,F,N,G,O,n⟩:=V
 obtain ⟨P,o,p,U,q,A,s,t,u,y,z,H,Q,S,Ua⟩:=W
 have K:0<=h-256:=OC T
 have hg:0<g:=OD P T
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*NB by
  simp only[VY.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*NB):=OC hn
 exact AMY 24 5 [h,k,r,w,D,e,i,x,v,g,c,(0:ℤ),NB,a] [Ae6,_q5,(_p QX),_q2,(_p ADV),(_p SQ),AY3,AkQ,(_p (_s OX (_n 256))),ARF,_q1,(_p Xr),_q6,_q8,AfZ,AmO,_q7,_q0] (_J 0 (_W 0x17732c680e1730b33ae591af2c35021d73ccf09606bcb13c25816f93c0f6961ac7125e58) (_J 0 (_W 0x1d01c2e61606ecb2ee6581af2c3506ef2ccf09606bcb13c25816f93c0f6961ac713ae58) (_J 0 (_W 0x2f03b2122c0ae960420b1d6386812241e58ca041e5836a2c0701602be58) (_W 0x12c32c098161df0b33ae584af2cb509772cc309606bcb10c25816393c1b6961ac706be58)))) 18 ⟨A,B,C,E,F,G,H.1,H.2,K,L,M,N,O,P,Q,S,U,b⟩ (by decide+kernel)
theorem Rea (height:256<=h):uyA.Afq 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Kj base cur height pos floor
 .exact L5 base cur height pos floor
 .exact L6 base cur height pos floor
 .exact L7 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row15_93
section ProofsEdge73row12_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux9:VY:=⟨0,45,-45,-27,55,-55,18,55,14,3⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem K6 (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (f:h=128) (W:0<=NB) (Q:8*k-4*w-34-31*i<=NB):0<=ux9.value i v k r e g c x D+1*NB:=by
 obtain ⟨K,o,M,p,L,b,n,j,q,G,N,T,P⟩:=l
 obtain ⟨F,U,d,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-128/\ 0<=128-h:=OC f
 have hg:¬0<g:=OD F f
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*NB by
  simp only[VY.value,ux9,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*NB):=OC hn
 exact AMY 14 5 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2),NB] [AtP,ANZ,_q9,(_p (_s OX (_n 128))),(_p (_s (_n 128) OX)),(_p UC),(_p (_g UC)),(_p Xr),(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 Os) (_m 45 Qh)) (_m 27 UC)) (_m 55 QX)) (_m 55 Rw)) (_m 18 QN)) (_m 55 (_n 0))) (_m 14 Xr)) (_m 3 SQ)) (_m 1 lA)))),(_p QX),_q2,_q0,(_p SQ),AYH,_q3,_q4,_q5,_q6,(_p (_s (_a Os QX) OK)),(_p lA),(_p Os),ASB,_q1,(_p (_a OB QX))] (_C 11 (-1) (_W 0x42c84057) (_J 21 (_J 0 (_W 0x24c038611091428288e201208c919470) (_J 0 (_J 1 (_W 0x5f88511945b08e1cc002411964910c8) (_J 1 (_W 0x42400) (_J 1 (_W 0x5f8850220328b611c398004823289c9) (_W 0x1511e85022017e56c1239800482320928c8)))) (_J 2 (_J 13 (_W 0x2b23c2470b60556c0024119912) (_C 11 0 (_W 0x2117c22057) (_W 0x56470fc91c4a2d8b68e0024119912))) (_J 2 (_W 0x8020) (_W 0x42bc02))))) (_J 0 (_W 0x2911cc880ca1d8470a6001208c919470) (_J 0 (_J 1 (_W 0x5f88511945b08e1cc002411964910c8) (_J 1 (_W 0x42400) (_J 1 (_W 0x5f8850220328b611c398004823289c9) (_W 0x1511e85022017e56c1239800482320928c8)))) (_J 2 (_J 13 (_W 0x2b23c2470b60556c0024119912) (_C 11 0 (_W 0x2117c22057) (_W 0x56470fc91c4a2d8b68e0024119912))) (_J 2 (_W 0x8020) (_W 0x42bc02))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P.1,P.2,Q,T,U,W,b,d,j,n⟩ (by decide+kernel)
private theorem K7 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=128) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=ux9.value i v k r e g c x D+1*NB:=by
 obtain ⟨G,U,H,V,W,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-128/\ 0<=128-h:=OC A
 have hg:0<g:=OD B A
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*NB by
  simp only[VY.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*NB):=OC hn
 linarith only[S,F,G,M,N,B,O,H,P,Q,K,L]
private theorem K8 (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (W:h=128) (P:0<=NB) (M:8*k-4*w-34-31*i<=NB):0<=ux9.value i v k r e g c x D+1*NB:=by
 obtain ⟨K,n,L,o,j,N,p,O,l,T,C,q,b⟩:=d
 obtain ⟨U,E,s,Q,A,t,u,y,z,Ua,Ub,m,H,Uc,Ud,Ue,Uf,B⟩:=f
 have F:0<=h-128/\ 0<=128-h:=OC W
 have hg:0<g:=OD U W
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*NB by
  simp only[VY.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*NB):=OC hn
 exact AMY 23 5 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2),NB,a] [AYn,AXq,(_p SQ),(_p (_s Qh Rw)),(_p (_s OX (_n 128))),(_p (_s (_n 128) OX)),AvI,AeA,(_p QX),_q0,_q5,(_p Os),_q1,(_p lA),_q7,(_p Xr),_q8,_q3,_q4,_q2,(_p ADV),(_p (_a (_s OB Os) OK)),(_p (_s (_s Os OK) OB))] (_C 2 172 (_J 1 (_J 0 (_W 0x1122908c009c0d81100a40102968) (_J 0 (_W 0x52800) (_W 0xa423002703604402f40081434090))) (_J 1 (_C 11 (-1) (_W 0x4300605f) (_J 0 (_W 0x1122908c009c0d81100a40102968) (_J 0 (_W 0x2b23e8e424096c456c0a088070) (_W 0xa42d002704a01c02a40081434090)))) (_J 1 (_W 0x1d262c53e967ef0b6363a786c72cb70e15c8b21ca2dcb0f6393d403c26b9605ccb1f7859) (_W 0x1b6d343812238e24402fe3802050a239)))) (_W 0x28c1fb4740e38288e08801a88102a)) 23 ⟨A,B,C,E,F.1,F.2,G,H,K,L,M,N,O,P,Q,T,U,b.1,b.2,j,l,m.1,m.2⟩ (by decide+kernel)
private theorem K9 (f:AAj i v k r e w g a c x D h) (j:Ah9 i v k r e w g a c x D h)
 (U:h=128) (G:0<=NB) (O:8*k-4*w-34-31*i<=NB):0<=ux9.value i v k r e g c x D+1*NB:=by
 obtain ⟨V,l,W,P,m,n,o,H,K,L,B,M,p⟩:=f
 obtain ⟨N,b,q,d,s,A,t,u,y,z,Ua,C,Q,S,E⟩:=j
 have T:0<=h-128/\ 0<=128-h:=OC U
 have hg:0<g:=OD N U
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*NB by
  simp only[VY.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*NB):=OC hn
 exact AMY 25 5 [h,k,r,w,D,e,i,x,v,g,c,(0:ℤ),NB,a] [Ae6,(_p SQ),AY3,AkQ,Ay3,AvI,(_p lA),_q1,(_p ADV),(_p Xr),_q6,_q8,_q5,(_p Qh),AfZ,AmO,(_p (_s OX (_n 128))),(_p (_s (_n 128) OX)),(_p QX),_q0,(_p (_s Qh Rw)),_q7] (_J 0 (_W 0x477dcf9096e783562c0b0b1e07054f03aa5926873c93649e1d5cb09a382232d13649e19acb048c678) (_J 0 (_W 0x466bcf06ac5816163c0e0a9e0754b0cd6591df73c13649e1d5cb09a382232d13649e19acb04d0e78) (_J 0 (_J 4 (_W 0x408a5646044048230e8003a51814110) (_W 0x4087437646044048f40008c51814110)) (_W 0x1721cd7215d2c450c01c768e0588869617871d03a165d0388e0ee38)))) 22 ⟨A,B,C.1,C.2,E,F,G,H,K,L,M,N,O,P,Q,S,T.1,T.2,V,W,b,d⟩ (by decide+kernel)
theorem ReZ (height:h=128):ux9.Afq 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact K6 base cur height pos floor
 .exact K7 base cur height pos floor
 .exact K8 base cur height pos floor
 .exact K9 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row12_94
end
section
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux7:VY:=⟨20,67,-87,-53,103,-103,36,51,26,4⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem K2 (n:AAj i v k r e w g a c x D h) (o:Ah5 i v k r e w g a c x D h)
 (l:h=4) (q:0<=NB) (s:8*k-4*w-34-31*i<=NB):0<=ux7.value i v k r e g c x D+0*NB:=by
 obtain ⟨H,t,P,u,K,m,p,b,y,F,M,N,O⟩:=n
 obtain ⟨E,d,W,A,V,z,Q,B,C,S⟩:=o
 have L:0<=h-4/\ 0<=4-h:=OC l
 have hg:¬0<g:=OD E l
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x by
  simp only[VY.value,ux7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x):=OC hn
 exact AMY 15 5 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2)] [AYH,ANZ,AtP,(_p UC),(_p (_g UC)),(_p Xr),(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 20 OB) (_m 67 Os)) (_m 87 Qh)) (_m 53 UC)) (_m 103 QX)) (_m 103 Rw)) (_m 36 QN)) (_m 51 (_n 0))) (_m 26 Xr)) (_m 4 SQ)))),(_p QX),_q2,(_p (_s OX (_n 4))),(_p (_s (_n 4) OX)),(_p SQ),_q6,_q3,_q4,_q0,(OM (_p (_s Os (_n 2))) (OM (_p (_g Os)) (OM (_p (_s OK (_n 2))) (_p (_g OK))))),_q9,(OM (_p (_g Rw)) (OM (_p OK) (_p (_s (_a OB OK) (_n 1))))),ASB,_q1,(_p (_s (_a Os QX) OK)),(_p Os),(_p (_a OB QX))] (_C 11 (-1) (_W 0x21207e5047) (_J 2 (_J 19 (_W 0xe20e9d87038a5b76566382a334381b22cb4408e0420b229c5a) (_J 18 (_W 0x950dc1c720f5ac70145707020858f81c14268e27873903a) (_J 18 (_W 0x2cc388d1c720f63c70345ec702b658661c24338e34c722165a) (_W 0x951dc1d720e9ac701457070208581dd2c14268e27873903a)))) (_J 2 (_C 1 8 (_J 1 (_J 0 (_W 0xc28e8a83fe6292540a8290e00842b89506a0cc38) (_W 0x4a857661da4950561c668e00842b89506a0ac38)) (_J 1 (_W 0x43801) (_J 1 (_W 0x6e4710a3acd1eb30e798350492452c1510210ae59a39) (_J 0 (_J 16 (_W 0x4aa7336a6ac38521c01085712a090cc38) (_J 16 (_W 0xd68e8aa152561c354521c01085712a090cc38) (_J 16 (_W 0x55879ccda9ab0e06801085712a090cc38) (_W 0xd68e1f952561c354661c01085712a090cc38)))) (_C 11 0 (_W 0x2119ca07e0) (_W 0xd68e0a857661cab0e1aa668e00842b895049)))))) (_J 0 (_W 0x12a10a38afcc1a8243512a0cc380210ae6cc38) (_J 1 (_W 0x4a84f661da52b0e3347004215c9a8730) (_J 1 (_W 0x43801) (_J 1 (_W 0x4a857661d350493a0ac38cd1c01085722a0ac38) (_W 0x25427b30e9a8951561c668e00842b924730)))))) (_J 17 (_C 1 0 (_W 0xf20e4adcb26c598751e3b15b2c8d3661c24338e34c72cc3a) (_J 0 (_W 0x4a8c28f9a9f314a2a0cc380210ae6cc38) (_C 11 0 (_W 0x211bca07e0) (_W 0xd68e0a84f6a2cc39561ca5e68e00842b8952)))) (_J 17 (_W 0x40fcc2) (_W 0x103f03f04f)))))) 24 ⟨A,B,C,E.1,E.2,F,G,H,K,L.1,L.2,M,N,O.1,O.2,P,Q,S,V,W,b,d,m,p⟩ (by decide+kernel)
private theorem K3 (N:AAj i v k r e w g a c x D h) (O:Aix i v k r e w g a c x D h)
 (C:h=4) (V:0<=NB) (W:8*k-4*w-34-31*i<=NB):0<=ux7.value i v k r e g c x D+0*NB:=by
 obtain ⟨E,b,P,d,F,f,Q,S,j,G,H,K,l⟩:=N
 obtain ⟨B,T,m,n,o,p,q,s,t,u,y,U,A,z,Ua,Ub⟩:=O
 have L:0<=h-4/\ 0<=4-h:=OC C
 have hg:0<g:=OD B C
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[VY.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=OC hn
 obtain A|A:=A
 .linarith only[M,E,H,K,B,T,U,A,L,F,S,G]
 .linarith only[M,E,H,K,B,P,A,L,F,Q,G]
private theorem K4 (u:AAj i v k r e w g a c x D h) (y:Ah6 i v k r e w g a c x D h)
 (s:h=4) (z:0<=NB) (Ua:8*k-4*w-34-31*i<=NB):0<=ux7.value i v k r e g c x D+0*NB:=by
 obtain ⟨G,t,N,Ub,M,o,Uc,K,n,b,E,Ud,L⟩:=u
 obtain ⟨U,V,d,P,A,Ue,Uf,Ug,Uh,Ui,Uj,H,O,S,W,Uk,f,B⟩:=y
 have C:0<=h-4/\ 0<=4-h:=OC s
 have hg:0<g:=OD U s
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[VY.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=OC hn
 exact AMY 16 6 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2),(0:ℤ),a] [AYn,AXq,(_p (_s OX (_n 4))),(_p (_s (_n 4) OX)),(_p SQ),A1w,(_p QX),(_p (_a (_s OB Os) OK)),(_p (_s (_s Os OK) OB)),_q1,_q3,_q4,_q2,_q0,AeA,_q7,(OM (_p (_s QN UC)) (_p (_s (_a Os QX) OX))),_q8,(_p (_s Qh Rw)),(OM (_p (_g Rw)) (_p (_s Os (_n 2)))),(_p Xr),AwK,(OM (_p (_s UC (_m 8 OX))) (_p (_s QN (_m 2 OX)))),(_p ADV),(_p Os),(_p Rw)] (_C 11 (-1) (_W 0x2120be005f) (_J 16 (_J 1 (_J 0 (_J 19 (_W 0x3ae396ce41da68e1ac76d6382a254230705014428a30) (_W 0x3b83a6b1c268e79070d63a2a2540774b05014428a30)) (_J 0 (_W 0x52000) (_W 0xf08e1ff20edac73be39701c1512a11838280a3ae384609a38))) (_J 1 (_J 19 (_J 0 (_W 0x3ae396ce41da68e1ac76d6382a254230705014428a30) (_J 0 (_W 0x1d71cb80f390769a3c6b1c1512a1f038280a2141ac70a038) (_W 0x75c72b539078a03b6b1c1512a14e38280a342384609a38))) (_J 0 (_W 0x3b83a6b1c268e79070d63a2a2540774b05014428a30) (_J 0 (_W 0xee0ed3473c8386b1d1512a03ba58280a2141ac70a038) (_W 0xee0e94075c8386b1d1512a03ba58280a342384609a38)))) (_J 1 (_W 0x77075023a1642c598e95871663a6a1c388e4460b0d0544bf0b1b839) (_W 0x29a3a1862c358eb9070d63a2a2540400b050147b471b839)))) (_C 11 1 (_J 1 (_J 0 (_W 0x900962b8b89613470d638e41c0b6160400b2544a89405117d2ca30) (_J 0 (_W 0x52000) (_W 0xb80e5ac71c8386b1d1512a020058280a2290584609a38))) (_J 1 (_J 0 (_W 0x900962b8b89613470d638e41c0b6160400b2544a89405117d2ca30) (_J 0 (_W 0xf20e770709a3a1502d1512a0940a028f40e1ac70a038) (_W 0xc58e54071c8386b1d1512a020058280a225a584609a38))) (_J 1 (_W 0x25825b1712d5a8e89b0b5f6387e04b8581602cd48e31c7550945574b02e259) (_W 0x8481f8580008e101)))) (_C 3 5 (_J 22 (_J 0 (_W 0x1e11c476a4d1c358e37c74e0382a25405b0b05014428a30) (_J 0 (_W 0x213e920) (_W 0xf08f119b5b58e37c74e0382a25405b0b0501475c729a38))) (_C 1 4 (_C 8 0 (_J 1 (_W 0x79075ae38aed09a386b1db58e0a8950871c140505a1ca31) (_J 1 (_J 21 (_W 0xf20eb5c7a8d1a13470d63b6b1c1512a10e38280a0b43b) (_W 0x79075ae3d501e380e13478d6382a25421c7050145f070d639)) (_J 1 (_W 0x5587db838b31cc08eac079663a6a1c388e70470d0544650b1b839) (_W 0x59872541fa12541d3516a854068012588531)))) (_C 10 7 (_C 11 3 (_J 1 (_W 0x20fe0ce901) (_J 1 (_W 0xa80ec6e4b11dc0753c39731d6e0e0a895016c2c140510a0d639) (_J 1 (_W 0x5587a2e45811f2ce78e84f4b823e5acd1c520e7347190b44b78b02e459) (_W 0x848338580008e101)))) (_W 0x42720a2b90a80103f)) (_J 0 (_W 0x3c2388fc83a4d1c358e77c72e0382a254230705014428a30) (_J 0 (_W 0x53477c2388ed6d638df1d380e0a895016c2c14050cb1d530) (_W 0x784711da119358e37c74e0382a25405b0b050145ac729a38))))) (_C 8 0 (_J 1 (_W 0x59870547485f420d45a559f300242d1e9) (_J 1 (_W 0x59870547e857484208cda9fd0024491e9) (_J 1 (_W 0x5587db838b31cc08eac079663a6a1c388e70470d0544650b1b839) (_W 0x598705423a128e4d45aab5002444ab1)))) (_C 11 3 (_J 1 (_J 0 (_W 0x2547485f420d419870d2acea47004949e8) (_J 0 (_W 0x52000) (_W 0x784711dadac71be3a701c1512a02d858280a3ae384609a38))) (_J 1 (_J 0 (_W 0x2547485f420d419870d2acea47004949e8) (_J 0 (_W 0x951851c47564847e9733ae1c012521a8230) (_W 0x222e588eb4d4071883a8b1c1512a02d858280a342384609a38))) (_J 1 (_W 0x6b470ff90711e39671d7a8f39870ac39661c3e8e5987090344920b1c839) (_W 0x840338580008e101)))) (_J 21 (_W 0xf08e27a32e41d268e1ac73be39701c1512a11838280a0be3b) (_W 0x30a392acd41192b2423f4b99d70e0091163b)))))) (_W 0x5c0743d08a310fa04c3e9530d2411910e3b))))) 26 ⟨A,B,C.1,C.2,E,F,G,H.1,H.2,K,L.1,L.2,M,N,O,P,S,U,V,W,b,d,f,n,o,t⟩ (by decide+kernel)
private theorem K5 (n:AAj i v k r e w g a c x D h) (o:Ah9 i v k r e w g a c x D h)
 (l:h=4) (q:0<=NB) (s:8*k-4*w-34-31*i<=NB):0<=ux7.value i v k r e g c x D+0*NB:=by
 obtain ⟨N,m,U,t,H,u,y,K,L,S,E,M,j⟩:=n
 obtain ⟨O,p,V,T,z,B,Ua,Ub,Uc,Ud,A,F,b,f,d⟩:=o
 have C:0<=h-4/\ 0<=4-h:=OC l
 have hg:0<g:=OD O l
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[VY.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=OC hn
 exact AMY 18 5 [h,k,r,w,D,e,i,x,v,g,c,((r-e)/2),(0:ℤ),a] [(OM (_p (_s UC (_m 8 OX))) (OM (_p QN) (OM (_p (_s (_a (_s OX OB) Os) OK)) (_p (_s (_a (_s OB Os) OK) (_m 5 OX)))))),Ae6,(_p (_s OX (_n 4))),(_p (_s (_n 4) OX)),(_p SQ),AY3,AkQ,A1w,_q2,_q1,(_p ADV),_q6,(_p QX),_q8,(_p Xr),_q7,_q0,AwK,AfZ,Ay3,AmO,_q3,_q4,(_p Rw),(_p (_s Qh Rw))] (_J 1 (_W 0x871bc1d09b9689b4b035e581752c3b8e0654b01445d4b134543cb02e659) (_J 1 (_W 0x21c6f07626e58ca04da591752c3b8e0654b01445d4b1347bc7035e59) (_J 1 (_C 2 11 (_C 6 0 (_W 0x9434a44f8a2819509009) (_J 0 (_W 0x2cc38561c4f671dc78e39070cc388f1c24f20e068b24961f4702ba58) (_J 0 (_W 0x24da5d0e3783b1372c6521752c3b8e0654b01445d4b1347bc7235e58) (_J 0 (_W 0x2cc38561c57671c7a8e63c71c838661c478e1279070344b24b2fa38) (_C 3 21 (_W 0xb50e334713d9872841e072d415872d402ac38492232c950) (_W 0x12909ae2e281109)))))) (_J 0 (_W 0x55871023a1182c598e37070d438b31c34ee0e0a8a50961c47026458) (_J 0 (_W 0x2adb19b38e0086e0e5b8711423c7092dc381a5911e38) (_J 0 (_W 0x558730238b01c08c162cc71b8386a1c598e1a77070544674b2e238) (_J 17 (_W 0x44c8b0ac38811d08c162cc71b8386a1c598e1a77070545284b0e239) (_C 11 5 (_W 0x210206f047) (_J 19 (_W 0x75c70e03b6b1cf20e540729a3af81c358e4a8950502832d150) (_W 0x25435473ec9a877cc168212861c3530151481332d150)))))))) (_W 0xbb0e4e78b4616589b1cc4496143cb0642594212c3513212c478e603cb059e59)))) 25 ⟨A,B,C.1,C.2,E,F.1,F.2,G,H,K,L,M,N,O,S,T,U,V,b,d,f,j.1,j.2,m,p⟩ (by decide+kernel)
theorem Rda (height:h=4):ux7.Afq 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact K2 base cur height pos floor
 .exact K3 base cur height pos floor
 .exact K4 base cur height pos floor
 .exact K5 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end
