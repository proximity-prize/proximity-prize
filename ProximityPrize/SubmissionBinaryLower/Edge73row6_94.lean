import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s Qh (_n 16)))
private abbrev _q1:=(_p (_s (_n 16) Qh))
private abbrev _q2:=(_p (_s (_s Os Rw) (_m 2 Xr)))
private abbrev _q3:=(_p (_s (_a (_m 2 Xr) Rw) Os))
private abbrev _q4:=(_p (_s (_n 1) Rw))
private abbrev _q5:=(_p (_s (_s (_n 1) OX) OB))
private abbrev _q6:=(_p (_a (_s (_s (_m 2 QN) OK) (_m 4 OB)) (_m 3 OX)))
private abbrev _q7:=(_p (_a (_s Xw UC) (_m 4 Qh)))
private abbrev _q8:=(_p (_s UC (_m 4 Qh)))
private abbrev _q9:=(LF (_s (_s (_s (_m 8 QN) (_m 4 OK)) (_n 34)) (_m 31 OX)) ADV)
private abbrev ANZ:=(OM (_p (_s (_s (_s Os OK) QN) Qh)) (OM (_p (_s (_a (_s QN Os) OK) Qh)) (oG (_p (_a (_s QN Os) OK)) (_p (_s (_s Os OK) QN)))))
private abbrev ARF:=(OM (_p QX) (OM (_p (_s (_s (_s Os OK) QN) Qh)) (OM (_p (_s (_a (_s QN Os) OK) (_m 3 Qh))) (_p (_s SQ (_m 4 Qh))))))
private abbrev AYH:=(OM (_p QX) (OM (_p (_s (_s (_s Os OK) QN) Qh)) (_p (_s (_a (_s QN Os) OK) Qh))))
private abbrev ASB:=(OM (_p (_g OB)) (oG (_p (_s Os (_n 2))) (_p (_g OK))))
private abbrev AYn:=(OM (_p (_s UC (_m 12 Qh))) (OM (_p (_s (_m 4 Qh) UC)) (_p (_s Xw UC))))
private abbrev AXq:=(OM (_p (_s UC (_m 8 Qh))) (OM (_p (_s QX (_m 6 Qh))) (OM (_p (_a (_a (_s (_s (_m 3 Qh) lA) (_m 2 UC)) OK) Os)) (_p (_a (_a (_s (_m 6 Qh) (_m 2 UC)) Os) OX)))))
private abbrev AeA:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 Os) (_m 45 Rw)) (_m 27 UC)) (_m 39 OX)) (_m 55 OB)) (_m 18 QX)) (_m 38 Rw)) (_m 14 Xw)) (_m 4 SQ)) (_m 1 ADV))))
private abbrev Ae6:=(OM (_p (_s UC (_m 8 Qh))) (OM (_p QX) (OM (_p (_s (_a (_s (_m 5 Qh) QN) Os) OK)) (_p (_s (_a (_s QN Os) OK) (_m 9 Qh))))))
private abbrev AY3:=(OM (_p (_g OB)) (oG (_p (_s lA (_n 1))) (_p (_s (_n 1) lA))))
private abbrev AkQ:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 3 QN) (_m 16 Os)) (_m 19 Rw)) (_m 11 UC)) (_m 25 OX)) (_m 38 OB)) (_m 8 QX)) (_m 7 Rw)) (_m 5 Xw)) (_m 2 SQ))))
section ProofsEdge73row6_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvn:VY:=⟨0,45,-45,-27,39,-55,18,38,14,4⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem K6 (j:AAj i v k r e w g a c x D h) (l:Ah5 i v k r e w g a c x D h)
 (d:h=16) (W:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=uvn.value i v k r e g c x D+1*NB:=by
 obtain ⟨L,o,N,p,M,m,n,f,q,H,O,U,F⟩:=j
 obtain ⟨G,V,b,P,s,t,u,B,A,C⟩:=l
 have E:0<=h-16/\ 0<=16-h:=OC d
 have hg:¬0<g:=OD G d
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*NB by
  simp only[VY.value,uvn,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*NB):=OC hn
 exact AMY 15 5 [i,v,r,w,k,h,D,x,e,g,((r-e)/2),c,(0:ℤ),NB] [ANZ,ARF,AYH,_q0,_q1,_q2,_q3,(_p UC),(_p (_g UC)),(_p Xw),(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_s (_a (_s (_s (_m 45 Os) (_m 45 Rw)) (_m 27 UC)) (_m 39 OX)) (_m 55 OB)) (_m 18 QX)) (_m 38 (_n 0))) (_m 14 Xw)) (_m 4 SQ)) (_m 1 ADV)))),(_p OX),_q4,_q5,(_p SQ),ASB,_q9,(_p (_a QX Qh)),(_p (_s (_a Os OX) OK)),(_p ADV),(OM (_p OK) (_p (_a QN OK))),_q6,(_p Os),(_p (_a QN OX))] (_C 10 (-1) (_W 0x42413ca6) (_J 20 (_J 0 (_W 0x2fc399e02225869591d1504e1c700e5a3c8430f21875c038) (_J 0 (_J 1 (_W 0x1511e8510a45b048a6001208c9f8e4910c8) (_J 1 (_W 0x42400) (_J 1 (_W 0x1511e850220148b60914c00241193f189c9) (_W 0x1511e8502202b60914c00241193f18948c8)))) (_J 2 (_J 15 (_W 0x2b23c1db04a76001208ca39112) (_C 10 0 (_W 0x422f88a6) (_W 0x56470fc8916c5747001208ca39112))) (_J 2 (_W 0x8020) (_W 0x42bc02))))) (_J 0 (_W 0x2911c8880521d847066001208d119470) (_J 0 (_J 1 (_W 0x1511e8510a45b048a6001208c9f8e4910c8) (_J 1 (_W 0x42400) (_J 1 (_W 0x1511e850220148b60914c00241193f189c9) (_W 0x1511e8502202b60914c00241193f18948c8)))) (_J 2 (_J 15 (_W 0x2b23c1db04a76001208ca39112) (_C 10 0 (_W 0x422f88a6) (_W 0x56470fc8916c5747001208ca39112))) (_J 2 (_W 0x8020) (_W 0x42bc02))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G.1,G.2,H,K,L,M,N,O,P,S,U,V,W,b,f,m,n⟩ (by decide+kernel)
private theorem K7 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=16) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=uvn.value i v k r e g c x D+1*NB:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-16/\ 0<=16-h:=OC A
 have hg:0<g:=OD B A
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*NB by
  simp only[VY.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*NB):=OC hn
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem K8 (f:AAj i v k r e w g a c x D h) (j:Ah6 i v k r e w g a c x D h)
 (b:h=16) (H:0<=NB) (O:8*k-4*w-34-31*i<=NB):0<=uvn.value i v k r e g c x D+1*NB:=by
 obtain ⟨P,n,L,o,C,Q,p,S,l,d,E,q,T⟩:=f
 obtain ⟨W,U,s,V,A,t,u,y,z,Ua,Ub,m,K,Uc,M,Ud,Ue,B⟩:=j
 have G:0<=h-16/\ 0<=16-h:=OC b
 have hg:0<g:=OD W b
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*NB by
  simp only[VY.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*NB):=OC hn
 exact AMY 21 5 [i,v,r,w,k,h,D,x,e,g,((r-e)/2),c,a,NB] [AYn,AXq,_q4,(_p SQ),AeA,_q0,_q1,(_p ADV),(_p (_a (_a (_s QX UC) Os) OX)),_q5,(OM (_p (_g OB)) (_p (_s Os (_n 2)))),_q9,(_p OX),(_p Os),_q6,_q2,_q3,(_p (_s Rw OB)),_q7,_q8,(_p Xw),(_p lA),(_p (_a (_s QN Os) OK)),(_p (_s (_s Os OK) QN))] (_C 10 (-1) (_W 0x210fc40ae2) (_J 1 (_J 0 (_W 0xd951216c51917322014802433168) (_J 0 (_W 0x52c00) (_W 0x8f2484621320449e80120e834090))) (_J 1 (_J 0 (_W 0xd951216c51917322014802433168) (_J 0 (_J 10 (_W 0x89512552e41d8db21012488070) (_W 0x44aae8e6385b110122a088070)) (_W 0x992485a211e01c94801213834090))) (_J 1 (_W 0x71c4b225547810213c0d7b1f24d0b57c391a8c3c0a5e9e19c7267b4781262c24d962040b0255479) (_W 0x4ce4b14bc5cc31d4f199c2c21296008a1296318758e0670b0c7059))))) 24 ⟨A,B,C,E,F,G.1,G.2,H,K,L,M,O,P,Q,S,T.1,T.2,U,V,W,d,l,m.1,m.2⟩ (by decide+kernel)
private theorem K9 (l:AAj i v k r e w g a c x D h) (m:Ah9 i v k r e w g a c x D h)
 (f:h=16) (H:0<=NB) (Q:8*k-4*w-34-31*i<=NB):0<=uvn.value i v k r e g c x D+1*NB:=by
 obtain ⟨S,n,T,o,O,q,s,C,E,P,F,K,j⟩:=l
 obtain ⟨L,p,t,U,u,A,y,z,Ua,Ub,Uc,B,V,W,M⟩:=m
 have N:0<=h-16/\ 0<=16-h:=OC f
 have hg:0<g:=OD L f
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*NB by
  simp only[VY.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*NB):=OC hn
 exact AMY 22 5 [i,v,r,w,k,h,D,x,e,g,((r-e)/2),c,a,NB] [Ae6,(_p (_a (_s (_s OK (_m 2 UC)) lA) Os)),(_p (_s (_s (_a (_m 2 UC) lA) Os) OK)),_q6,(_p lA),(_p SQ),AeA,(_p ADV),(_p (_a QX Qh)),_q8,AY3,_q0,_q1,_q4,(_p Xw),_q9,(_p OX),_q5,_q7,(_p (_s (_s (_a (_m 2 Os) OX) (_m 4 OB)) OK)),(_p (_s (_a (_a (_s (_a (_m 4 UC) (_m 4 Os)) (_m 2 Rw)) (_m 5 OX)) (_n 2)) (_m 5 OK))),_q2,_q3,(_p OB),(_p Rw),(_p (_s Rw OB))] (_J 0 (_W 0x4958b0322c781df73d08a966934b3096e7a26873c08696088cb111e5824c93c22b9649324f048c678) (_J 0 (_W 0x4958b0322c7b1152c0efb9e2934b2335e7966b2c88696088cb111e5824c93c22b9649324f04d0e78) (_J 0 (_C 8 0 (_W 0x14204c238511288c088000908c3a518110) (_C 10 21 (_W 0x813a86c2b69123185012808) (_J 10 (_W 0x8cc9628879983a531ce10ec8f4b222a596b1c44441d07601c5d8210) (_W 0x4982b1121548c11811000127a518110)))) (_W 0x1567d41e070e4381542c8b05e1d0ae968434b22c32808c168460b0ee38)))) 26 ⟨A,B.1,B.2,C,E,F,G,H,K,L,M,N.1,N.2,O,P,Q,S,T,U,V,W,j.1,j.2,n,o,p⟩ (by decide+kernel)
theorem Mxe (height:h=16):uvn.Afq 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact K6 base cur height pos floor
 .exact K7 base cur height pos floor
 .exact K8 base cur height pos floor
 .exact K9 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row6_94
section ProofsEdge73row6_40
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def utb:VY:=⟨3,16,-19,-11,25,-38,8,7,5,2⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem K2 (j:AAj i v k r e w g a c x D h) (l:Ah5 i v k r e w g a c x D h)
 (f:h=16) (o:0<=NB) (p:8*k-4*w-34-31*i<=NB):0<=utb.value i v k r e g c x D+0*NB:=by
 obtain ⟨O,q,P,s,G,m,n,V,t,H,N,S,C⟩:=j
 obtain ⟨E,W,T,B,u,y,z,F,A,K⟩:=l
 have L:0<=h-16/\ 0<=16-h:=OC f
 have hg:¬0<g:=OD E f
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x by
  simp only[VY.value,utb,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x):=OC hn
 exact AMY 13 5 [i,v,r,w,k,h,D,x,e,g,((r-e)/2),c] [ANZ,ASB,_q2,_q3,(_p UC),(_p (_g UC)),ARF,_q4,(_p Xw),AYH,_q0,_q1,(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 3 QN) (_m 16 Os)) (_m 19 Rw)) (_m 11 UC)) (_m 25 OX)) (_m 38 OB)) (_m 8 QX)) (_m 7 (_n 0))) (_m 5 Xw)) (_m 2 SQ)))),(_p SQ),(_p OX),_q5,(_p (_a QX Qh)),(OM (_p OK) (_p (_a QN OK))),_q6,(_p (_s (_a Os OX) OK)),(_p Os),(_p (_a QN OX))] (_C 10 (-1) (_W 0x42419c63) (_J 0 (_J 17 (_W 0x1aa8a0f6387a02440834bd13e0bc39b689e38) (_W 0x100f0c862174020392d04c41a0d0)) (_J 0 (_J 6 (_W 0x15a456e43280404a5a0a320190d128) (_J 6 (_W 0x42ca0) (_J 6 (_J 1 (_W 0x2b48ab24c804042d050500c868391) (_C 10 0 (_W 0x42438c21) (_W 0x2e40bb21c86b008085a4a019132))) (_W 0x15a45590e432884a5a0a020190d128)))) (_J 9 (_C 3 0 (_J 1 (_W 0x94b907e7c020590d40c89839028) (_C 10 0 (_W 0x424b8c21) (_W 0xb91288ee4358040b21a81913128))) (_W 0x4e80b00bea0908164341110642)) (_J 9 (_W 0x4008e0) (_W 0x20ce004f)))))) 22 ⟨A,B,C.1,C.2,E.1,E.2,F,G,H,K,L.1,L.2,M,N,O,P,S,T,V,W,m,n⟩ (by decide+kernel)
private theorem K3 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=16) (S:0<=NB) (T:8*k-4*w-34-31*i<=NB):0<=utb.value i v k r e g c x D+0*NB:=by
 obtain ⟨F,U,G,V,H,W,K,b,d,L,M,N,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0<=h-16/\ 0<=16-h:=OC A
 have hg:0<g:=OD B A
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[VY.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have Q:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=OC hn
 linarith only[Q,F,M,N,B,G,O,P,H,K,L]
private theorem K4 (f:AAj i v k r e w g a c x D h) (j:Ah6 i v k r e w g a c x D h)
 (b:h=16) (l:0<=NB) (m:8*k-4*w-34-31*i<=NB):0<=utb.value i v k r e g c x D+0*NB:=by
 obtain ⟨E,n,N,o,L,W,p,F,d,U,G,q,V⟩:=f
 obtain ⟨P,Q,s,S,B,t,u,y,z,Ua,Ub,H,O,M,Uc,Ud,Ue,A⟩:=j
 have C:0<=h-16/\ 0<=16-h:=OC b
 have hg:0<g:=OD P b
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[VY.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=OC hn
 exact AMY 15 5 [i,v,r,w,k,h,D,x,e,g,((r-e)/2),c,a] [AXq,AYn,_q0,_q1,(_p OX),_q6,(_p SQ),(_p (_a (_s QN Os) OK)),(_p (_s (_s Os OK) QN)),AkQ,_q4,(OM (_p (_s QX UC)) (_p (_s (_a Os OX) Qh))),_q5,(_p (_a (_a (_s QX UC) Os) OX)),_q8,(_p (_s Rw OB)),_q7,(_p Xw),_q2,_q3,(_p Os),(_p lA)] (_C 10 (-1) (_W 0x2120047057) (_J 11 (_J 0 (_J 1 (_W 0xb131e2d0d49c324200805314809) (_J 1 (_W 0x52000) (_W 0xf6311ca920100400488d06808))) (_J 0 (_J 1 (_W 0xb131e2d0d49c324200805314809) (_J 1 (_W 0x5898f1686289c0200801914888c8) (_W 0x41a3118a920100400688506808))) (_J 0 (_W 0x1a667c95872ca387a1941a1388103214039c21cd30) (_W 0x2d4ac58864050080200ec4c88f0)))) (_J 0 (_W 0x16ac8621d0140200803b16908) (_J 0 (_W 0xb544310060140200803b12908) (_J 0 (_W 0x5199f2760f421473941a03881012160394a1ca30) (_W 0xb50b0c8622140200803b189e8)))))) 22 ⟨A,B,C.1,C.2,E,F,G,H.1,H.2,K,L,M,N,O,P,Q,S,U,V.1,V.2,W,d⟩ (by decide+kernel)
private theorem K5 (m:AAj i v k r e w g a c x D h) (n:Ah9 i v k r e w g a c x D h)
 (f:h=16) (o:0<=NB) (p:8*k-4*w-34-31*i<=NB):0<=utb.value i v k r e g c x D+0*NB:=by
 obtain ⟨K,q,L,s,C,t,u,O,T,P,E,M,j⟩:=m
 obtain ⟨Q,l,U,S,y,A,z,Ua,Ub,Uc,N,B,V,Ud,F⟩:=n
 have G:0<=h-16/\ 0<=16-h:=OC f
 have hg:0<g:=OD Q f
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[VY.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=OC hn
 exact AMY 15 5 [i,v,r,w,k,h,D,x,e,g,((r-e)/2),c,a] [Ae6,(_p (_a (_s (_s OK (_m 2 UC)) lA) Os)),(_p (_s (_s (_a (_m 2 UC) lA) Os) OK)),_q4,(_p SQ),AY3,_q0,_q1,AkQ,(_p OX),_q5,(_p (_a QX Qh)),(OM (_p (_s UC (_m 8 Qh))) (OM (_p QX) (OM (_p (_s (_a (_s Qh QN) Os) OK)) (_p (_s (_a (_s QN Os) OK) (_m 5 Qh)))))),_q6,(_p Xw),_q8,_q7,(_p lA),(OM (_p (_s UC (_m 8 Qh))) (_p (_s (_m 4 Qh) UC))),(_p (_s (_s (_a (_m 2 Os) OX) (_m 4 OB)) OK)),_q2,_q3,(_p (_s Rw OB))] (_J 0 (_W 0xa71720a4ba668258e2a471132e390a1f45c83d0) (_J 0 (_W 0xa58e938b91020a43ad747112f4428498e5c84d0) (_J 0 (_C 2 44 (_W 0x4da9d16e0d1d390121de210144e80b0) (_J 5 (_W 0x2154a1a82724980178a90080a2500) (_C 4 42 (_W 0x4d84f4a0040888d04909ce07c120e89f0a8) (_J 12 (_W 0x4f9190fa0f4194714038691222c53002194698270) (_J 12 (_W 0x2d798040a068ad0de0140c120e8831) (_J 12 (_W 0x10613da1a72321c86b00a46404051c9) (_C 10 22 (_W 0xa40c3422394042400) (_J 18 (_W 0x7e89f2322f4194714038691222c53002194698270) (_W 0x62894811322145aca321285700672092a))))))))) (_W 0x4c8870a9ca3a08413870529c621a8870e8)))) 23 ⟨A,B.1,B.2,C,E,F,G.1,G.2,H,K,L,M,N,O,P,Q,S,T,U,V,j.1,j.2,l⟩ (by decide+kernel)
theorem Jmh (height:h=16):utb.Afq 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact K2 base cur height pos floor
 .exact K3 base cur height pos floor
 .exact K4 base cur height pos floor
 .exact K5 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row6_40
