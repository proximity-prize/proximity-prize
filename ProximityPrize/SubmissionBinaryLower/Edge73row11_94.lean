import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
private def KB (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def MH (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def Qt (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def oU:=0x1e532e8cb96657cb0c421472e5258871c4d7160249a5849a2d08796043cb062259
private def kY:=0x794cba32e583112cb10851cb949621c709c380926961268b4a4443cb12be58
private def iZ:=0x11972c3f3112c4af96189bd8962d18b0124d2c24d168c8087962147118258
private def oJ:=0x1f632e314851cbd8965810b003112c126961268bb2be58
private def rZ:=0xfb1961fb1295f2cc28e5ec4b3ec8580188960934b09345e
private def jY:=0xfb1961fb0216c934b2f625a6212be5a0428e520c44b18838
private def oK:=0x1b5253c0f659e1ec8b10ff27a1adef4cb321c6054c6301ee13c888e5a604437d305acc78
private def tY:=0x278a5d2752cb58e1a88f1161989b4163a013238fa02665afa19a3a
private def yG:=0x5ac70d48814b19a38f21c740264722665a021f40788b04ea58
private def yH:=0x140b2c3f6b1c3512052ce68e3c871d00991c899968087d06604ea58
private def qY:=0x477cb0fc578b0d47bc7022a58cd1cf40264722665a021f43c8704ea58
private def zI:=0x5ac7c4ea5a6a440a58cd1c1ea163a0132391332d010fa249c58
private def _hc:=0x502cb0fff9102967347022a58e804c8e3e8099968083506604ea58
private def yF:=0x5ac7c4ea5d2052c668e0f50b1d00991c7d01332d0106a049c59
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s (_n 1) OX))
private abbrev _q1:=(LF (_s (_s (_s (_m 8 Qh) (_m 4 Os)) (_n 34)) (_m 31 Xr)) QX)
private abbrev _q2:=(_p (_s (_s (_n 1) Xr) OK))
private abbrev _q3:=(_p (_a (_s (_s (_m 2 Qh) Os) (_m 4 OK)) (_m 3 Xr)))
private abbrev _q4:=(_p (_s (_s OB OX) (_m 2 lA)))
private abbrev _q5:=(_p (_s (_a (_m 2 lA) OX) OB))
private abbrev _q6:=(_p (_a (_s UC Xw) (_m 4 QN)))
private abbrev _q7:=(_p (_s Xw (_m 4 QN)))
private abbrev _q8:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 1970 OB) (_m 1970 OX)) (_m 1179 Xw)) (_m 1541 Xr)) (_m 2400 OK)) (_m 786 Rw)) (_m 590 UC)) (_m 134 SQ)) (_m 34 QX))))
private abbrev _q9:=(OM (_p (_s Xw (_m 8 QN))) (_p (_s (_m 4 QN) Xw)))
private abbrev ANZ:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_m 519 OB) (_m 518 OX)) (_m 308 Xw)) (_m 630 Xr)) (_m 630 OK)) (_m 206 Rw)) (_m 154 UC)) (_m 36 SQ)) (_m 9 QX))))
private abbrev ARF:=(OM (_p (_g OK)) (oG (_p (_s OB (_n 2))) (_p (_g Os))))
private abbrev AYH:=(OM (_p Rw) (OM (_p (_s (_s (_s OB Os) Qh) QN)) (OM (_p (_s (_a (_s Qh OB) Os) (_m 3 QN))) (_p (_s SQ (_m 4 QN))))))
private abbrev ASB:=(OM (_p (_s (_s (_s OB Os) Qh) QN)) (OM (_p (_s (_a (_s Qh OB) Os) QN)) (oG (_p (_a (_s Qh OB) Os)) (_p (_s (_s OB Os) Qh)))))
private abbrev AYn:=(OM (_p Rw) (OM (_p (_s (_s (_s OB Os) Qh) QN)) (_p (_s (_a (_s Qh OB) Os) QN))))
private abbrev AXq:=(OM (_p (_s Xw (_m 12 QN))) (OM (_p (_s (_m 4 QN) Xw)) (_p (_s UC Xw))))
private abbrev AeA:=(OM (_p (_s Xw (_m 8 QN))) (OM (_p (_s Rw (_m 6 QN))) (OM (_p (_a (_a (_s (_s (_m 3 QN) ADV) (_m 2 Xw)) Os) OB)) (_p (_a (_a (_s (_m 6 QN) (_m 2 Xw)) OB) Xr)))))
private abbrev Ae6:=(OM (_p (_s Xw (_m 8 QN))) (OM (_p Rw) (OM (_p (_s (_a (_s (_m 5 QN) Qh) OB) Os)) (_p (_s (_a (_s Qh OB) Os) (_m 9 QN))))))
private abbrev AY3:=(_p (_s (_a (_a (_s (_a (_m 4 Xw) (_m 4 OB)) (_m 2 OX)) (_m 5 Xr)) (_n 2)) (_m 5 Os)))
section ProofsEdge73row11_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvm:VY:=⟨0,1970,-1970,-1179,1541,-2400,786,0,590,134⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem K2 (j:AAj i v k r e w g a c x D h) (l:Ah5 i v k r e w g a c x D h)
 (d:h=64) (W:0<=NB) (P:8*k-4*w-34-31*i<=NB):0<=uvm.value i v k r e g c x D+34*NB:=by
 obtain ⟨L,o,Q,p,M,m,n,f,q,G,O,S,N⟩:=j
 obtain ⟨F,V,b,A,s,t,u,B,C,H⟩:=l
 have E:0<=h-64/\ 0<=64-h:=OC d
 have hg:¬0<g:=OD F d
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*NB by
  simp only[VY.value,uvm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*NB):=OC hn
 exact AMY 21 5 [e,r,w,v,h,k,NB,x,D,c,i,g,((r-e)/2)] [ARF,AYH,ASB,(_p (_s QN (_n 64))),(_p (_s (_n 64) QN)),(_p Xw),(_p (_g Xw)),(_p UC),AYn,_q8,(_p Xr),_q0,_q4,_q5,(_p SQ),_q1,_q2,(_p (_a Rw QN)),(_p (_s (_a OB Xr) Os)),(_p QX),(OM (_p Os) (_p (_a Qh Os))),_q3,(_p OB),(_p (_a Qh Xr))] (_C 12 (-1) (_W 0x21208e105f) (_J 20 (_J 2 (_W 0x117133cbd9160b8b0f15239f592c08099e4a74b44cf27969b852c0b831e85c7cf04cf27a) (_J 2 (_J 1 (_W oU) (_J 1 (_W 0x42001) (_J 1 (_J 0 (_W kY) (_W (MH kY 105 0x3c2ae4788b491eb32434ecc48d0472bb3083 10 0xcf))) (_J 0 (_W (KB kY 26 0xbde39f5c60c900239d494091dea82f37498a3)) (_W iZ))))) (_J 8 (_J 0 (_W oJ) (_C 12 0 (_W 0x211bc20ae0) (_W rZ))) (_J 8 (_W 0x9002) (_W 0x421c83))))) (_J 2 (_W 0xc38e1ec4b46225873f2c310851d3d8961e38b0124d2c24d16927cb0f625a) (_J 2 (_J 1 (_W oU) (_J 1 (_W 0x42001) (_J 1 (_J 0 (_W kY) (_W (KB iZ 26 0x7fc1ff054e9a785494091dea82f37498a3))) (_J 0 (_W (KB kY 26 0xbde39f5c60c900239d494091dea82f37498a3)) (_W iZ))))) (_J 8 (_J 0 (_W oJ) (_C 12 0 (_W 0x211bc20ae0) (_W rZ))) (_J 8 (_W 0x9002) (_W 0x421c83))))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N.1,N.2,O,P,Q,S,V,W,b,f,m,n⟩ (by decide+kernel)
private theorem K3 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=64) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=uvm.value i v k r e g c x D+34*NB:=by
 obtain ⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-64/\ 0<=64-h:=OC A
 have hg:0<g:=OD B A
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*NB by
  simp only[VY.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*NB):=OC hn
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private theorem K4 (n:AAj i v k r e w g a c x D h) (o:Ah6 i v k r e w g a c x D h)
 (l:h=64) (L:0<=NB) (Q:8*k-4*w-34-31*i<=NB):0<=uvm.value i v k r e g c x D+34*NB:=by
 obtain ⟨U,s,N,t,G,d,u,S,p,m,E,y,O⟩:=n
 obtain ⟨f,W,H,P,A,z,Ua,Ub,Uc,Ud,Ue,q,T,B,K,Uf,Ug,M⟩:=o
 have C:0<=h-64/\ 0<=64-h:=OC l
 have hg:0<g:=OD f l
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*NB by
  simp only[VY.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*NB):=OC hn
 exact AMY 28 5 [e,r,w,v,h,k,NB,x,D,c,i,g,((r-e)/2),a] [AXq,(OM (_p (_s Rw Xw)) (_p (_s (_a OB Xr) QN))),(_p (_s QN (_n 64))),(_p (_s (_n 64) QN)),(_p SQ),_q8,_q0,_q9,(OM (_p (_g OK)) (_p (_s OB (_n 2)))),(_p QX),AeA,_q2,_q4,_q5,_q6,_q1,_q3,(_p (_a (_a (_s Rw Xw) OB) Xr)),(_p Xr),(_p (_s OX OK)),(_p OB),_q7,(_p UC),(_p ADV),(_p (_a (_s Qh OB) Os)),(_p (_s (_s OB Os) Qh))] (_C 12 (-1) (_W 0x8698c6) (_J 10 (_J 0 (_J 1 (_J 8 (_W jY) (_C 12 0 (_W 0x42379026) (_W (MH jY 156 0x3c4b 68 0x2f7e07549)))) (_W oK)) (_J 0 (_W 0x207e920) (_W 0x527cb08f8593112c438e189961163107785c580428e589cb249a58))) (_J 10 (_J 8 (_J 7 (_J 0 (_J 1 (_W jY) (_W oK)) (_J 0 (_W 0x48920) (_W 0x527cb462258871c3132c22d23e1631070f62580428e589cb249a58))) (_W (Qt jY 4 0 0x353007d4a91da2406d20a12bf))) (_C 12 0 (_W 0x42379026) (_J 7 (_J 1 (_J 0 (_W (MH jY 163 0x3ec6598919267 69 0x200001)) (_J 0 (_W 0x48920) (_W 0x51f0b262258871c3132c22d24f963107185c580428e589cb249a58))) (_W (Qt oK 4 1 0x198833464001a411243ff621ba7fc6892092f))) (_W 0x1f632c3f95f2c30216c934b2f62593112c31124c2c4af96010a3c)))) (_J 10 (_W 0x4886fd326653e982a7e14c2503026ce26f53030bb6981d3e3da5b17a60cca7d313dc5a8de1d4c09316269a4f31d3469a) (_W 0x187f93c0e39626ed494f03d96787b22d8d6f7a604437d30cc871815318c07b84f36ee67a))))) 26 ⟨A,B,C.1,C.2,E,F,G,H,K,L,M,N,O.1,O.2,P,Q,S,T,U,W,d,f,m,p,q.1,q.2⟩ (by decide+kernel)
private theorem K5 (m:AAj i v k r e w g a c x D h) (n:Ah9 i v k r e w g a c x D h)
 (f:h=64) (K:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=uvm.value i v k r e g c x D+34*NB:=by
 obtain ⟨o,j,T,q,B,s,t,N,E,U,F,L,l⟩:=m
 obtain ⟨O,p,P,Q,u,A,y,z,Ua,Ub,Uc,G,V,W,Ud⟩:=n
 have C:0<=h-64/\ 0<=64-h:=OC f
 have hg:0<g:=OD O f
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*NB by
  simp only[VY.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*NB):=OC hn
 exact AMY 29 5 [e,r,w,v,h,k,NB,x,D,c,i,g,((r-e)/2),a] [Ae6,_q0,(_p (_s QN (_n 64))),(_p (_s (_n 64) QN)),(_p ADV),(_p SQ),(_p (_a (_s (_s Os (_m 2 Xw)) ADV) OB)),(_p (_s (_s (_a (_m 2 Xw) ADV) OB) Os)),_q8,(_p QX),(_p (_a Rw QN)),_q3,_q7,_q9,_q6,_q1,_q2,(_p UC),(_p (_s (_s (_a (_m 2 OB) Xr) (_m 4 OK)) Os)),AY3,(_p OK),_q4,_q5,(_p Xr),(_p (_s OX OK))] (_J 0 (_W 0x51804f0698769a1dc23c1d99ca69dc2cf09dbca9818d23c0cd1652a91531ae42784aa454c884e2cae2f3b0530915c898) (_J 0 (_W 0x51804f069876983b3394c8ee11eb5ea8f0ee167918d23c0cd1652a91531ae42784aa454c9af55a62f3b05309dbca98) (_J 0 (_C 5 166 (_C 10 0 (_W 0x111103c7b1970559cf449a5cac82c3d8960c44b0c402f6258851c3d8964a044f0f6259) (_C 2 333 (_W 0x5ec4b1ec8588e49a5895f2dd64164c44b0c402f6258851c3d8964a044f0f6259) (_W 0x245547e1e0c3df981664dcb5a2c58c472c438e125264b042e584992c5a069e47b1cf0345a78))) (_J 13 (_W 0x173f73c24f1621fe4f033228996d493c5a929e0cd8b18c4441a5303dc278110694cb33c6a6071815316b3678) (_C 12 89 (_W 0xa4082278684250100) (_W 0x7d8cb32be586042cbd8978934b04985a3112c3101428e455f4f32be59)))) (_W 0x111ec3c18de1e0a984f0a496783fb2c0d609ed706cf2a456e34f1f66585b8d3cabdd9e30c04f03fbe78)))) 25 ⟨A,B,C.1,C.2,E,F,G.1,G.2,H,K,L,N,O,P,Q,S,T,U,V,W,j,l.1,l.2,o,p⟩ (by decide+kernel)
theorem Mxd (height:h=64):uvm.Afq 34 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact K2 base cur height pos floor
 .exact K3 base cur height pos floor
 .exact K4 base cur height pos floor
 .exact K5 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row11_94
section ProofsEdge73row9_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvo:VY:=⟨0,519,-518,-308,630,-630,206,0,154,36⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem K6 (m:AAj i v k r e w g a c x D h) (n:Ah5 i v k r e w g a c x D h)
 (j:h=32) (d:0<=NB) (L:8*k-4*w-34-31*i<=NB):0<=uvo.value i v k r e g c x D+9*NB:=by
 obtain ⟨M,p,V,q,O,l,o,f,s,H,Q,N,P⟩:=m
 obtain ⟨F,S,W,A,t,u,B,C,G,U⟩:=n
 have E:0<=h-32/\ 0<=32-h:=OC j
 have hg:¬0<g:=OD F j
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*NB by
  simp only[VY.value,uvo,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*NB):=OC hn
 exact AMY 19 5 [e,r,w,v,h,k,NB,x,D,c,i,g,((r-e)/2)] [ARF,(OM (_p (_s OB (_n 2))) (OM (_p (_g OB)) (OM (_p (_s Os (_n 2))) (_p (_g Os))))),AYH,(_p (_s QN (_n 32))),(_p (_s (_n 32) QN)),(_p Xw),(_p (_g Xw)),ASB,(_p UC),ANZ,_q1,(_p Xr),(_p (_a Rw QN)),_q0,_q4,_q5,(_p SQ),(_p (_s (_a OB Xr) Os)),AYn,_q2,(OM (_p Os) (_p (_a Qh Os))),(_p QX),_q3,(_p OB),(_p (_a Qh Xr))] (_C 12 (-1) (_W 0x21207e106f) (_J 20 (_J 7 (_W 0x5160b25c8588e1a0e58b91d598ea874b080a5a683012c51116180cb4c385b) (_J 7 (_J 2 (_W tY) (_J 2 (_W 0x46102) (_J 2 (_J 0 (_J 1 (_W yG) (_J 1 (_W yH) (_J 1 (_W qY) (_W (KB yH 110 0x44279cc2527d90c95f8a39b9e73))))) (_W zI)) (_J 0 (_J 1 (_W (KB yG 49 0x34a16cc302ed408de3390f5e9000000009)) (_J 1 (_W (KB yH 39 0x24a76c4312ed408de3390f5e9000000009)) (_J 1 (_W (KB qY 45 0x28521eb287618155e7390f5e9000000009)) (_W _hc)))) (_W (KB zI 28 0x74a16cc302de915bc63390f5e9000000009)))))) (_J 18 (_J 0 (_W 0x42205cb402205233659fa28165a4e82c8409996499cba9ce58) (_C 12 0 (_W 0x2119c20ce0) (_W 0x605cb2160220509ce5819b2cfd140b2d4e8164204ccb24ce5e))) (_J 18 (_W 0x415c63) (_W 0x207e0ee3))))) (_J 7 (_W 0x16a240c581e52d3522052c668e0b60b1d00991c1031604ccb42705b) (_J 7 (_J 2 (_W tY) (_J 2 (_W 0x46102) (_J 2 (_J 1 (_J 0 (_W yG) (_W (KB zI 0 0x200001))) (_J 1 (_J 0 (_W yH) (_Z 0 1)) (_J 1 (_J 0 (_W qY) (_Z 26 1)) (_J 0 (_W (KB yH 110 0x44279cc2527d90c95f8a39b9e73)) (_W zI))))) (_J 1 (_J 0 (_W (KB yG 49 0x34a16cc302ed408de3390f5e9000000009)) (_W yF)) (_J 1 (_J 0 (_W (KB _hc 121 0x884f3984a46095f8a39b9e73)) (_Z 0 1)) (_J 1 (_J 0 (_W (KB qY 45 0x28521eb287618155e7390f5e9000000009)) (_Z 26 1)) (_J 0 (_W _hc) (_W (KB yF 0 0x200001))))))))) (_J 18 (_J 0 (_W 0x140b2c87ab3472d44814b44ea5904c8e44ccba4ea58) (_C 12 0 (_W 0x2119c20ce0) (_W 0x140b2f7493a9633472d44814b49d65904c8e44ccba0))) (_J 18 (_W 0x415c63) (_W 0x207e0ee3))))))) 25 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P.1,P.2,Q,S,U,V,W,d,f,l,o⟩ (by decide+kernel)
private theorem K7 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=32) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=uvo.value i v k r e g c x D+9*NB:=by
 obtain ⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-32/\ 0<=32-h:=OC A
 have hg:0<g:=OD B A
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*NB by
  simp only[VY.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*NB):=OC hn
 linarith only[S,F,G,N,O,B,H,P,Q,K,L,M]
private theorem K8 (l:AAj i v k r e w g a c x D h) (m:Ah6 i v k r e w g a c x D h)
 (f:h=32) (T:0<=NB) (O:8*k-4*w-34-31*i<=NB):0<=uvo.value i v k r e g c x D+9*NB:=by
 obtain ⟨L,p,P,q,G,W,s,Q,n,j,E,t,b⟩:=l
 obtain ⟨d,U,S,N,A,u,y,z,Ua,Ub,Uc,o,M,K,C,Ud,Ue,H⟩:=m
 have B:0<=h-32/\ 0<=32-h:=OC f
 have hg:0<g:=OD d f
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*NB by
  simp only[VY.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*NB):=OC hn
 exact AMY 19 5 [e,r,w,v,h,k,NB,x,D,c,i,g,((r-e)/2),a] [AXq,(_p (_s QN (_n 32))),(_p (_s (_n 32) QN)),(OM (_p (_g OK)) (_p (_s OB (_n 2)))),(_p SQ),ANZ,_q0,AeA,(OM (_p (_s Rw Xw)) (_p (_s (_a OB Xr) QN))),(_p Xr),(_p (_a (_a (_s Rw Xw) OB) Xr)),_q6,_q1,_q2,_q3,_q9,(_p QX),(_p (_s OX OK)),(_p OB),_q4,_q5,_q7,(_p UC),(_p ADV),(_p (_a (_s Qh OB) Os)),(_p (_s (_s OB Os) Qh))] (_C 12 (-1) (_W 0x43420be6) (_J 7 (_J 0 (_J 8 (_J 3 (_W 0x502cbc40a5aec991c009d0b1983a03502752ce4550) (_W 0x24ea58ec991c93a96334728f65803502062ce4550)) (_W 0x2d40794b1d13238cd1c688e04e0b240a5803521402c550)) (_J 0 (_W 0x4a900) (_W 0x89c160794b4d47a73470dc6a81f59600d4867cb13238))) (_J 7 (_J 3 (_J 0 (_W 0x49c4bc2705aec991c668e069cb5983803502752ce4550) (_J 0 (_W 0x140b2f1029603d932392752ce68e40d409d4b2913238) (_W 0x22d85b6a3d33238581cd502052c01a80f29644dcb13238))) (_J 15 (_J 8 (_J 0 (_W 0x3d44ea59991ca75963347240a5803502062ce4550) (_J 0 (_W 0x20de900) (_W 0x3541a80f2963a734704145a2052c01a809c16467cb13238))) (_W 0x3a239aa0d4044cb1d13238cd1c89c164b5cb006a4e039)) (_W 0xf44c8e49d4b332394eb2ce68e0814b006a040c5949))) (_J 7 (_W 0x938964ea8b0602585572d8d39687b0b05e2588e280a5a3aa2c5e2961a2cc754bc59) (_W 0xcc8e082cb7a23a6a022658e9cd1d09c160b5cb006a5b239))))) 26 ⟨A,B.1,B.2,C,E,F,G,H,K,L,M,N,O,P,Q,S,T,U,W,b.1,b.2,d,j,n,o.1,o.2⟩ (by decide+kernel)
private theorem K9 (d:AAj i v k r e w g a c x D h) (f:Ah9 i v k r e w g a c x D h)
 (b:h=32) (Q:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=uvo.value i v k r e g c x D+9*NB:=by
 obtain ⟨H,j,l,m,B,n,o,K,L,O,C,M,p⟩:=d
 obtain ⟨P,q,s,T,t,A,u,y,z,Ua,Ub,E,U,V,N⟩:=f
 have F:0<=h-32/\ 0<=32-h:=OC b
 have hg:0<g:=OD P b
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*NB by
  simp only[VY.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*NB):=OC hn
 exact AMY 20 5 [e,r,w,v,h,k,NB,x,D,c,i,g,(0:ℤ),a] [Ae6,_q0,(_p SQ),(_p (_a (_s (_s Os (_m 2 Xw)) ADV) OB)),(_p (_s (_s (_a (_m 2 Xw) ADV) OB) Os)),(_p (_s QN (_n 32))),(_p (_s (_n 32) QN)),ANZ,(_p Xr),_q3,(_p ADV),(_p (_a Rw QN)),(OM (_p (_g OK)) (oG (_p (_s ADV (_n 1))) (_p (_s (_n 1) ADV)))),(_p UC),_q7,(_p QX),_q1,_q6,(_p (_s (_s (_a (_m 2 OB) Xr) (_m 4 OK)) Os)),AY3,(_p OK),_q2] (_J 0 (_W 0xb30e0b60b073658b289a6584db2c6b8e35471122176794db2c6b8e2d54b08fe58) (_J 0 (_W 0xb30e0b60b36478c707365a4db2c6b8e354711271e594db2c6b8e2d54b09a658) (_J 0 (_C 1 89 (_W 0x9091674479d076e58991ce68e09d4b1a2390aee9649d4b0d40814b034658) (_J 12 (_W 0xa49970734b28c98b4b04d258e61c260e19e8b0519465ae61c358e1844b13238) (_W 0xa1897638312960c04b0c28584052c9031629a8b0d296396142c598e2874b081a58))) (_W 0xcb0e0ec0b02b658b2447e594d32c20d964654b1129d65941b2c6b8e2bd4b035e58)))) 22 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N,O,P,Q,S,T,U,V,j,l⟩ (by decide+kernel)
theorem Mxf (height:h=32):uvo.Afq 9 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact K6 base cur height pos floor
 .exact K7 base cur height pos floor
 .exact K8 base cur height pos floor
 .exact K9 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row9_94
