import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
local notation "OC" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
private def KB (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def MH (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def oU:=0x4ca84f681c59beb2eef040e2c103965034b0011e03d0ca81e23bcb24aae78
private def kY:=0x150013d8d679e92fc8f05047867940e2c30b961038b21404f60f11e058
private def iZ:=0x91e19e0f0a0f2359e7850013cfe4960a0b0f4f281c586172c207164b124f31e058
private def oJ:=0x961e9e08f0cf1fd45a23c33c478160f01cf05481c586172c2071651e1cf2359e78
private def rZ:=0x17e943c0d829e0b2bcf2a0027950013c1dcd9e14004f042dc78691c33c4c17491e289cb0e69c78
private def jY:=0x8d829e23a1381e0fa3cf1626c7b5fcb3cafe59e14dccf0bf967829663c54bff51e78dcb06cc878
private def oK:=0xd0019f57f2cf4a0027b3c283c8d679e06b48f647867940e2c1473021e985cb081c58
private def tY:=0x98e96c638b12b258170a3d0b751e0227d878e062cb81960c74b037cc78
private def yG:=0xdce162564b4e06593d12c09f61e3640b01491092c12b160638b021259
private def yH:=0x123133c916f1e4bb04f0818279163194c1f721e068a0f0676278693ee43c3e516092ecf0b57478
private def qY:=0x12c72c4f7ca2c499161c0cb35725aae82c256163004b01ae82c0c71618ecb12b258
private def zI:=0x137a63c116f1e08c4cf05d827840c13cc58e9e0fb90f034507833b13c349f721e1f28b2497678
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s OX (_n 16)))
private abbrev _q1:=(_p (_s (_n 16) OX))
private abbrev _q2:=(_p (_s (_s (_n 1) QX) OK))
private abbrev _q3:=(_p (_a (_s (_s (_m 2 Qh) OB) (_m 4 OK)) (_m 3 QX)))
private abbrev _q4:=(_p (_s (_s Os QN) (_m 2 Xw)))
private abbrev _q5:=(_p (_s (_a (_m 2 Xw) QN) Os))
private abbrev _q6:=(_p (_s (_n 1) QN))
private abbrev _q7:=(_p (_a Rw OX))
private abbrev _q8:=(_p (_s QN OK))
private abbrev _q9:=(_p (_a (_s Xr UC) (_m 4 OX)))
private abbrev ANZ:=(_p (_s UC (_m 4 OX)))
private abbrev ARF:=(OM (_p (_s UC (_m 8 OX))) (_p (_s (_m 4 OX) UC)))
private abbrev AYH:=(OM (_p (_g OK)) (oG (_p (_s Os (_n 2))) (_p (_g OB))))
private abbrev ASB:=(OM (_p (_s (_s (_s Os OB) Qh) OX)) (OM (_p (_s (_a (_s Qh Os) OB) OX)) (oG (_p (_a (_s Qh Os) OB)) (_p (_s (_s Os OB) Qh)))))
private abbrev AYn:=(OM (_p Rw) (OM (_p (_s (_s (_s Os OB) Qh) OX)) (_p (_s (_a (_s Qh Os) OB) OX))))
private abbrev AXq:=(OM (_p Rw) (OM (_p (_s (_s (_s Os OB) Qh) OX)) (OM (_p (_s (_a (_s Qh Os) OB) (_m 3 OX))) (_p (_s SQ (_m 4 OX))))))
private abbrev AeA:=(OM (_p (_s Os (_n 2))) (OM (_p (_g Os)) (OM (_p (_s OB (_n 2))) (_p (_g OB)))))
private abbrev Ae6:=(OM (_p OB) (_p (_a Qh OB)))
private abbrev AY3:=(OM (_p (_s UC (_m 12 OX))) (OM (_p (_s (_m 4 OX) UC)) (_p (_s Xr UC))))
private abbrev AkQ:=(OM (_p (_s Rw UC)) (_p (_s (_a Os QX) OX)))
private abbrev AfZ:=(OM (_p (_s UC (_m 8 OX))) (OM (_p (_s Rw (_m 6 OX))) (OM (_p (_a (_a (_s (_s (_m 3 OX) lA) (_m 2 UC)) OB) Os)) (_p (_a (_a (_s (_m 6 OX) (_m 2 UC)) Os) QX)))))
private abbrev AmO:=(_p (_a (_a (_s Rw UC) Os) QX))
private abbrev AtP:=(OM (_p (_s UC (_m 8 OX))) (OM (_p Rw) (OM (_p (_s (_a (_s OX Qh) Os) OB)) (_p (_s (_a (_s Qh Os) OB) (_m 5 OX))))))
private abbrev AvI:=(OM (_p (_s UC (_m 8 OX))) (OM (_p Rw) (OM (_p (_s (_a (_s (_m 5 OX) Qh) Os) OB)) (_p (_s (_a (_s Qh Os) OB) (_m 9 OX))))))
private abbrev Ay3:=(_p (_a (_s (_s OB (_m 2 UC)) lA) Os))
private abbrev A1w:=(_p (_s (_s (_a (_m 2 UC) lA) Os) OB))
private abbrev AwK:=(OM (_p (_g OK)) (oG (_p (_s lA (_n 1))) (_p (_s (_n 1) lA))))
private abbrev BA5:=(_p (_s (_s (_a (_m 2 Os) QX) (_m 4 OK)) OB))
private abbrev BB7:=(_p (_s (_a (_a (_s (_a (_m 4 UC) (_m 4 Os)) (_m 2 QN)) (_m 5 QX)) (_n 2)) (_m 5 OB)))
private abbrev BE7:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 1039 Qh) (_m 6481 Os)) (_m 7519 QN)) (_m 4577 UC)) (_m 1039 QX)) (_m 9560 OK)) (_m 3052 Rw)) (_m 14000 QN)) (_m 2288 Xr)) (_m 520 SQ))))
private abbrev BJ9:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 2 Qh) (_m 13 Os)) (_m 15 QN)) (_m 9 UC)) (_m 18 QX)) (_m 19 OK)) (_m 6 Rw)) (_m 18 QN)) (_m 5 Xr)) (_m 2 SQ))))
private abbrev BNo:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 798 Qh) (_m 5101 Os)) (_m 5899 QN)) (_m 3591 UC)) (_m 6665 QX)) (_m 7143 OK)) (_m 2394 Rw)) (_m 11000 QN)) (_m 1796 Xr)) (_m 399 SQ))))
section ProofsMoreEdge72row5_72345
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur2:VY:=⟨1039,6481,-7519,-4577,1039,-9560,3052,14000,2288,520⟩
private theorem Kj (j:AAj i v k r e w g a c x D h) (l:Ah5 i v k r e w g a c x D h)
 (p:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain ⟨U,m,Q,q,H,n,o,S,s,C,L,V,E⟩:=j
 obtain ⟨F,d,W,A,t,u,O,M,B,K⟩:=l
 have N:0<=h-16/\ 0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x by
  simp only[VY.value,ur2,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x):=OC hn
 exact AMY 22 5 [h,w,r,v,e,k,i,x,D,g,c,((r-e)/2)] [AYH,ASB,(_p Xr),_q4,_q5,(_p UC),(_p (_g UC)),(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 1039 Qh) (_m 6481 Os)) (_m 7519 QN)) (_m 4577 UC)) (_m 1039 QX)) (_m 9560 OK)) (_m 3052 Rw)) (_m 14000 (_n 0))) (_m 2288 Xr)) (_m 520 SQ)))),_q6,AYn,(_p SQ),AXq,_q0,_q1,AeA,_q2,_q3,(_p QX),_q7,Ae6,(_p (_s (_a Os QX) OB)),(_p OK),(_p Os),(_p (_a Qh QX))] (_C 11 (-1) (_W 0x4241bc64) (_J 1 (_J 19 (_W 0xbd689ee2a6cf0773679c062c454d9e90be0f344e5992da3c342cb21ecb2bcf0fd2879) (_W 0xa8009e08f0cf0bf967840e2c2fe59e8a0b8f2c2e59581c3c141ad11ec6b3cf097e479)) (_J 1 (_J 11 (_W 0x265427b40e2d12ab9e4955cf481c58beb2c103965034b0011e03d0ca81e23bcb081c59) (_J 11 (_W 0x21009e1) (_J 11 (_J 0 (_W oU) (_C 11 0 (_W 0x42478c60) (_W 0x9d5e9e1038bd7d65829663c92ab9eb7820716081cb4011e03d0eaf1e23bcb20))) (_J 0 (_W (KB oU 25 0xe03048098280280bb83d83a9f646fc419c201)) (_C 11 0 (_W 0x42478c60) (_W 0x9d5e9e1038bd7d65829663c92ab9eb9810396c023c07a1d5e3c477961038b00)))))) (_J 9 (_C 5 0 (_J 0 (_J 14 (_W 0x281c5950013db0b9608f0cf0b038782835a23d8d679e1038b0bf9678) (_J 14 (_W 0x36072787e81c5981a2db0b9608f0cf2506b447a581c3c0d679e1038b0bf9678) (_J 14 (_W 0x8ca81ecf5a0f9d5e5828003c14001ec81cb17d6581d5e3c004780f71de5a) (_W 0x6068b36072787e81c5981a2db0b9608f0cf2506b447a581c3c0d679e30a4b0bf9678)))) (_W 0x8031c00)) (_J 0 (_W (KB oU 122 0x1328921f943c7c5ebcab9824013d801)) (_C 11 0 (_W 0x424f8c60) (_W 0x5d5ecf1034589ea58c78025559f103cb02fae790823c13d1d5e9e0477cf103659)))) (_J 9 (_W 0x4407e1) (_W 0x20ce204f)))))) 24 ⟨A,B,C,E.1,E.2,F.1,F.2,G,H,K,L,M,N.1,N.2,O,Q,S,U,V,W,d,m,n,o⟩ (by decide+kernel)
private theorem L5 (A:AAj i v k r e w g a c x D h) (B:Aix i v k r e w g a c x D h)
 (Q:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[VY.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=OC hn
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem L6 (b:AAj i v k r e w g a c x D h) (d:Ah6 i v k r e w g a c x D h)
 (m:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain ⟨U,f,N,Q,j,T,n,E,l,V,F,o,p⟩:=b
 obtain ⟨W,L,P,O,A,q,s,t,u,y,z,G,S,H,B,Ua,Ub,M⟩:=d
 have C:0<=h-16/\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[VY.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=OC hn
 exact AMY 22 5 [h,w,r,v,e,k,i,x,D,g,c,(0:ℤ),a] [AY3,(OM (_p (_g OK)) (_p (_s Os (_n 2)))),_q0,_q1,_q3,(_p SQ),(_p (_a (_s Qh Os) OB)),(_p (_s (_s Os OB) Qh)),AkQ,BE7,_q8,AfZ,_q2,_q9,ARF,(_p QN),AmO,(_p Os),(_p QX),(_p Xr),ANZ,(_p OK),_q6,(_p lA)] (_J 11 (_J 0 (_J 8 (_J 1 (_W kY) (_W (MH kY 162 0x222f07c780000001439 30 0x43d9))) (_W iZ)) (_J 0 (_W 0x208e920) (_W oJ))) (_J 11 (_J 14 (_J 0 (_J 8 (_J 1 (_W kY) (_W (MH kY 178 0x89ec1f52b3806122e03 30 0x43d9))) (_W iZ)) (_J 0 (_W 0x20be920) (_W (KB oJ 146 0xab307d566621)))) (_J 1 (_W 0x150013d0d691e06b3cf24786784bf23c1520716185cb081c590a027b079) (_W 0x227b07b1ad23c0d679e04f60f04786784bf23c1520716185cb081c590a0a00279))) (_J 11 (_W 0x12c3d3c996960eac8f0595e7a3b9b3c3f4a1e99f64f0587a796916ba3cd139605608f2cc227a) (_W 0xa34e1e06b3cf44786783c283d28009e0b0f4f1f92582a40e2c30b961038b221fe7a)))) 24 ⟨A,B,C.1,C.2,E,F,G.1,G.2,H,K,L,M,N,O,P,Q,S,T,U,V,W,f,j,l⟩ (by decide+kernel)
private theorem L7 (p:AAj i v k r e w g a c x D h) (q:Ah9 i v k r e w g a c x D h)
 (u:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain ⟨s,S,H,T,t,y,z,G,M,U,B,K,d⟩:=p
 obtain ⟨W,l,N,O,Ua,C,Ub,Uc,Ud,Ue,A,L,f,o,b⟩:=q
 have E:0<=h-16/\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[VY.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=OC hn
 exact AMY 24 5 [h,w,r,v,e,k,i,x,D,g,c,((r-e)/2),a] [AtP,(_p SQ),AvI,_q0,_q1,BE7,_q3,_q2,_q7,Ay3,A1w,(_p lA),ARF,_q9,(_p OK),(_p QN),(_p Xr),ANZ,AwK,_q4,_q5,BA5,_q8,BB7,(_p QX),_q6] (_J 2 (_W 0x16f72c8cd51f69754f26b3e7948af3ca4579e11e1cf0915e78c2c2c44f0639e0ff64f185e59) (_J 2 (_W 0x12e923dd1c960d67cf12fca7845af3d1d5f9e4eafcf2757e78c2c2c4494739e11e1cf185e59) (_J 2 (_C 2 44 (_W 0xb4478aaa29292810900a) (_C 4 0 (_C 11 22 (_W 0x420050a7) (_J 0 (_W rZ) (_J 0 (_W 0x1469e3da1381f4d67cf0aae87b35a23c9ad11e4d688f033fc78888a333c8dd19e30bcb08f0e78) (_J 0 (_W jY) (_J 12 (_W (KB rZ 0 0x2469e01000000b5cd001ae6800e2de0048720ff04f6d73823383ff2d221)) (_W oK)))))) (_J 0 (_W (KB rZ 283 0x17c69141f)) (_J 0 (_W 0x8ca87a618eecf884e07c8eff3e47839e63c1cf31e0e782f2c3c0d093113c8eb49e081fcf17d7e78) (_J 0 (_W (KB jY 204 0x5519802560770fdf3fc011f7207)) (_J 12 (_W 0xbf4a1e338d829e0b2bcf0e69c7850013ca8009e0ee6cf0a00278216e3c348e19e260ba48f144e59) (_C 5 41 (_C 6 0 (_W 0x97001e0b800f032a0782a003c5f1d673c4779623c0b77d65910af3c0c81cb0215e78) (_C 5 40 (_W 0x97001e86540f0540078be96d0788ef2c47816efacb05c007810af3c0c81cb0215e78) (_W 0x5038b052cc7919503c0ca81e33c779623c0b77d65825573c814dbcf440e59))) (_J 18 (_W 0x119fe3c19509e3b7cb303a5d4aaf3c88ef9f04780f223c07817d73d04389e1e44780f081e59) (_C 11 22 (_W 0xa4883024010fca502) (_W (KB oK 173 0xec7c6060fca00b61481))))))))))) (_W 0x17282c911e9f06898f119cc7912883c98df9e4c6fcf077367831bf3cb498711e05128f144e59)))) 26 ⟨A,B,C,E.1,E.2,F,G,H,K,L.1,L.2,M,N,O,S,T,U,W,b,d.1,d.2,f,l,o,s,t⟩ (by decide+kernel)
theorem H9u (height:h=16):ur2.AJK h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Kj base cur height
 .exact L5 base cur height
 .exact L6 base cur height
 .exact L7 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row5_72345
section ProofsTEdgeCost4x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem K2 (j:AAj i v k r e w g a c x D h) (l:Ah5 i v k r e w g a c x D h)
 (n:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain ⟨H,o,V,p,M,f,m,d,q,C,K,N,L⟩:=j
 obtain ⟨E,W,b,A,s,t,O,B,F,P⟩:=l
 have Q:0<=h-16/\ 0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x by
  simp only[VY.value,uyM,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x):=OC hn
 exact AMY 13 5 [h,w,r,v,e,k,i,x,D,g,c,((r-e)/2)] [AYH,AXq,(_p Xr),(_p UC),(_p (_g UC)),ASB,(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 2 Qh) (_m 13 Os)) (_m 15 QN)) (_m 9 UC)) (_m 18 QX)) (_m 19 OK)) (_m 6 Rw)) (_m 18 (_n 0))) (_m 5 Xr)) (_m 2 SQ)))),(_p QX),(_p SQ),_q4,_q5,_q6,_q7,AeA,AYn,_q0,_q1,_q2,(_p (_s (_a Os QX) OB)),Ae6,_q3,(_p Os),(_p (_a Qh QX))] (_C 11 (-1) (_W 0x21209e0057) (_J 5 (_J 19 (_W 0x558990561cd4b32520943a022d1bc2389f2) (_W 0x210fc6789722211ca21807050ec1188b2)) (_J 5 (_J 1 (_W 0x28502098858487008660008e96889) (_J 1 (_W 0x2113c61) (_J 1 (_C 5 48 (_J 0 (_J 13 (_W 0x2181c22059040d00f4b404130) (_J 13 (_W 0x2a5030222858040d00f4b404130) (_J 13 (_W 0x22d038440b208280f4b404130) (_W 0x15213c222858041100f4b404130)))) (_W 0x4008e51bc00)) (_J 0 (_W 0x21085a2e202438041100f4b4930) (_C 11 0 (_W 0x211dc009e0) (_W 0x152010fc9a450b0086e01e96809)))) (_W 0x28502098a54404871660008e96809)))) (_J 14 (_C 5 0 (_W 0x19e2ee390604d4ea650c8160904c1a8952) (_J 0 (_W 0x1094211e282438041100f4b4930) (_C 11 0 (_W 0x211fc009e0) (_W 0x1520111c99460b0086e0008e96a)))) (_J 14 (_W 0x4008e5) (_W 0x208e0077)))))) 23 ⟨A,B,C,E.1,E.2,F,G,H,K,L.1,L.2,M,N,O,P,Q.1,Q.2,V,W,b,d,f,m⟩ (by decide+kernel)
private theorem K3 (A:AAj i v k r e w g a c x D h) (B:Aix i v k r e w g a c x D h)
 (Q:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[VY.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=OC hn
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem K4 (b:AAj i v k r e w g a c x D h) (d:Ah6 i v k r e w g a c x D h)
 (j:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain ⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain ⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0<=h-16/\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[VY.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=OC hn
 exact AMY 14 5 [h,w,r,v,e,k,i,x,D,g,c,((r-e)/2),a] [AfZ,AY3,(_p QX),_q3,(_p SQ),_q8,(_p (_a (_s Qh Os) OB)),(_p (_s (_s Os OB) Qh)),_q0,_q1,BJ9,_q2,AmO,AkQ,(_p Os),_q9,(_p Xr),ANZ,_q4,_q5,(_p lA),_q6] (_J 13 (_J 0 (_J 1 (_W 0x4581b1220f40a4288474440479089) (_J 1 (_W 0x53800) (_W 0x4d89107a05334423a22023c80b088))) (_J 0 (_C 11 (-1) (_W 0x42024077) (_J 1 (_W 0x19266c8591101e052144216844044b089) (_J 1 (_W 0x14f1dbd216032b089e1101134028110) (_W 0x14e2141e814b5108e888084b1c0b088)))) (_J 0 (_W 0x5f97303e4a442834c80e0e88b00203c298bf0) (_W 0x3fc0591117a05324423a2202258bf0)))) (_J 0 (_W 0x4589b0220f40a418847444044b188) (_J 0 (_W 0x8b14e0141e814b4847444044b188) (_J 0 (_W 0x1364ac0f9a906a0d36c0288b00200c3589b0) (_W 0x2dc0599107a05204423a22022589b0))))) 22 ⟨A,B,C,E,F,G,H.1,H.2,K.1,K.2,L,M,N,O,P,Q,S,T,V.1,V.2,W,f⟩ (by decide+kernel)
private theorem K5 (j:AAj i v k r e w g a c x D h) (l:Ah9 i v k r e w g a c x D h)
 (o:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain ⟨E,m,n,T,p,q,s,F,M,O,B,K,f⟩:=j
 obtain ⟨U,P,Q,S,t,A,u,y,z,Ua,G,L,V,b,N⟩:=l
 have H:0<=h-16/\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[VY.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=OC hn
 exact AMY 15 5 [h,w,r,v,e,k,i,x,D,g,c,((r-e)/2),a] [AvI,(_p SQ),BJ9,(_p QX),_q3,AtP,_q0,_q1,_q7,Ay3,A1w,(_p lA),AwK,(_p Xr),_q8,ARF,_q9,(_p QN),ANZ,BA5,BB7,_q4,_q5,(_p OK),_q2] (_J 0 (_W 0x208e2e432a691d21f4441cb21420470140e87d0) (_J 0 (_W 0x823805072794748e929a21420470140e87d0) (_J 0 (_J 12 (_C 2 44 (_W 0x8716c36056d23446844b5189004010) (_J 5 (_W 0x4f88b10a0fc5f8291f51c6901e0ec1a0081d0) (_J 5 (_W 0xb6d435f40b11a234c88342d0288848) (_J 5 (_W 0x5b98b03e0141f8bf0522ba383a03c1d834011) (_J 15 (_W 0x4f8690162141f8bf0523ea391e0ec1a0081d0) (_C 11 22 (_W 0x488512ed16014a79910731c84044d02889) (_W 0x2a23c7e601601427a910731c84044d02889))))))) (_W 0x2155b98b03e0fc9f82900a1e14c1a0081d0)) (_W 0x830aa1cc08e3293b8e664733238d71cdf8e8694b0d43e87d0)))) 25 ⟨A,B,C,E,F,G,H.1,H.2,K,L.1,L.2,M,N,O,P,Q,S,T,U,V,b,f.1,f.2,m,n⟩ (by decide+kernel)
theorem RfJ (height:h=16):uyM.AJK h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact K2 base cur height
 .exact K3 base cur height
 .exact K4 base cur height
 .exact K5 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur1:VY:=⟨798,5101,-5899,-3591,6665,-7143,2394,11000,1796,399⟩
private theorem K6 (j:AAj i v k r e w g a c x D h) (l:Ah5 i v k r e w g a c x D h)
 (n:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0<=h-16/\ 0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x by
  simp only[VY.value,ur1,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x):=OC hn
 exact AMY 21 5 [h,w,r,v,e,k,i,x,D,g,c,((r-e)/2)] [AYH,AXq,(_p Xr),(_p UC),(_p (_g UC)),AeA,ASB,(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_a (_s (_s (_a (_m 798 Qh) (_m 5101 Os)) (_m 5899 QN)) (_m 3591 UC)) (_m 6665 QX)) (_m 7143 OK)) (_m 2394 Rw)) (_m 11000 (_n 0))) (_m 1796 Xr)) (_m 399 SQ)))),(_p QX),_q4,_q5,_q6,_q7,(_p SQ),_q0,_q1,AYn,(_p (_s (_a Os QX) OB)),_q2,Ae6,_q3,(_p Os),(_p (_a Qh QX))] (_C 11 (-1) (_W 0x21209e0057) (_J 6 (_J 19 (_W 0x9ab61e47b90f1050a78fee2d9a6f1e1f28b05d827873363db431d01e51888f246267a) (_W 0x11092c0a7b1e05ef8f75245818e2c4ac9605c28f45d5278009f61e7818b2e065a)) (_J 6 (_J 1 (_W 0x24fb27c1be63c18e968c74b031c5931d2c89f61e0cb44f0031d2cf03165c0cb12b259) (_J 1 (_W 0x210fc81) (_J 1 (_C 5 48 (_J 0 (_J 5 (_W tY) (_J 5 (_W (KB tY 93 0x970a9b8b3fd52d9d1ccbedb3d4f65e127f100f11)) (_J 5 (_W (KB tY 123 0x26d8e54b674732fb2cf53db4171)) (_W (KB tY 93 0x258ed33fd2d9d1ccbedb3d4f65d2aff100f11))))) (_W 0x4009e519c00)) (_J 0 (_W 0x98e9609f64f0fe564b231c589592c18e9644fb0f03410781703165c0cb237cc78) (_C 11 0 (_W 0x211dc009e0) (_W 0x970a9e0c74bc37cc7c18e2c4ac9685c28f06bde781703165c0cb063a59)))) (_C 5 16 (_J 0 (_J 5 (_W (MH tY 113 0xf1ae008298fdb324f65bcb559 34 0x293)) (_J 5 (_W (MH tY 93 0x970a9b8b3fda377d34e26378e6b9bbaeca490f11 34 0x293)) (_J 5 (_W (MH tY 113 0x9b639a377d14e263692f7e5bcb559 34 0x293)) (_W (MH tY 93 0x258ed33cc377d34e2637881a9bbaeca490f11 34 0x293))))) (_W 0x8013c0fca0)) (_J 0 (_W 0x98e9609f64f0fcc74b52b25831d2c89f61e06820f02e062cb81960638b037cc78) (_C 11 0 (_W 0x211dc009e0) (_W 0x970a9e0c74bc37cc7d9592d0b851e0d7bcf0031d2cf03165c0cb031c59))))))) (_J 16 (_C 5 0 (_W 0xa39e1e6e15cf3edc581be63d92b39e98ecb6b85678146e3c240df31e4e06cf2381e7a) (_J 0 (_W 0x98e9649f64fd2b25a18e2c98e9644fb0f03410781703165c0cb237cc78) (_C 11 0 (_W 0x211fc009e0) (_W 0x4b854f063a587e37cc799592d0c716c5c28f06bde78018e967818b2e065a)))) (_J 16 (_W 0x4207e6) (_W 0x207e1077)))))) 23 ⟨A,B,C,E.1,E.2,F,G,H,K,L.1,L.2,M,N,O,T.1,T.2,U,V,W,b,d,f,m⟩ (by decide+kernel)
private theorem K7 (A:AAj i v k r e w g a c x D h) (B:Aix i v k r e w g a c x D h)
 (Q:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[VY.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=OC hn
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem K8 (j:AAj i v k r e w g a c x D h) (l:Ah6 i v k r e w g a c x D h)
 (n:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain ⟨K,m,Q,b,d,T,o,B,f,U,C,p,q⟩:=j
 obtain ⟨V,L,N,O,E,s,t,u,y,z,Ua,F,S,P,M,Ub,Uc,A⟩:=l
 have G:0<=h-16/\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[VY.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=OC hn
 exact AMY 23 5 [h,w,r,v,e,k,i,x,D,g,c,(0:ℤ),a] [AfZ,_q3,(_p SQ),AY3,(_p (_a (_s Qh Os) OB)),(_p (_s (_s Os OB) Qh)),_q0,_q1,BNo,(_p QX),_q8,(OM (_p (_g OK)) (_p (_s Os (_n 2)))),ARF,_q9,AkQ,_q2,AmO,(_p Os),(_p Xr),ANZ,(_p QN),_q6,(_p lA),(_p OK)] (_C 1 17 (_J 14 (_J 0 (_J 3 (_J 11 (_W yG) (_W (KB yG 102 0x279560cd07515217d372cbb25a5ff972c1))) (_J 3 (_W 0x52840) (_W 0x13d12ddce162564ba2f7c78d902c044adcf2212587032c0c7160424b04ac58))) (_J 0 (_J 12 (_J 3 (_J 11 (_W yG) (_W (KB yG 102 0x279560cd07515217d372cbb25a5ff972c1))) (_J 3 (_W 0x4a943) (_W 0x1b9c2c4ac960f44b44ac5913ec3c08b11e02256e791092c381960638b021259))) (_J 11 (_W 0x8a7b1edc0cb0e04583d12c09f61e05ba8f031092c8c7160424b12b258) (_W 0x9e8965c0cb0e045814f63c09f61e06af0f031092c8c7160424b12b258))) (_J 0 (_W 0x13ee43ca0609e199a0f046267b2ec13d916f1e0cec4f0d3b9e87824bb3d3e516068a0f07dc878) (_W 0x125403c381968f44b12b25b13ec3c2e296022e72791092c8c7160424b029ec78)))) (_J 0 (_W 0x19592c1e8962e70b0e065a13ec3c2e29602488591092c8c7160424b04ac58) (_J 0 (_J 12 (_W 0x19592c1e8962e70b0e06582562c89f61e1714b012442c884964638b021259) (_W 0x13d12f0a7b1e1c0cb0e045917be3c0f9960229ec791092c8c7160424b12b258)) (_J 0 (_W 0x1dac2c89b39e875d4f1c0e5912b33e93ec9e05598f012773e781bd2d18e960ff0b026ce78) (_W 0x1128c3c381966564b07a25c13ec3c2e2960290a591092c8c7160424b173858))))) (_W 0x916b1e1aa8b44fb2794ad2c89599e1ed0b32b25c0825673c8a929e8c74b1b6059)) 24 ⟨A,B,C,E,F.1,F.2,G.1,G.2,H,K,L,M,N,O,P,Q,S,T,U,V,b,d,f,m⟩ (by decide+kernel)
private theorem K9 (m:AAj i v k r e w g a c x D h) (n:Ah9 i v k r e w g a c x D h)
 (p:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain ⟨G,l,o,M,q,s,t,H,K,O,C,N,b⟩:=m
 obtain ⟨Q,P,U,S,u,B,y,z,Ua,Ub,A,E,f,j,V⟩:=n
 have L:0<=h-16/\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[VY.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=OC hn
 exact AMY 25 5 [h,w,r,v,e,k,i,x,D,g,c,((r-e)/2),a] [AtP,AvI,(_p SQ),Ay3,A1w,BNo,(_p QX),_q3,(_p lA),_q0,_q1,(_p QN),_q7,(_p Xr),_q8,ANZ,_q9,ARF,AwK,_q4,_q5,BA5,BB7,(_p OK),_q2] (_J 1 (_W 0xc3b1630c08f9f91e7b150a74c16f20a65087dd3024ae298381b3c109cca61a8892b8a60e06cf02593699) (_J 1 (_W 0xc3b1630c08fa601679fc8f3c96f20a6700bcf024ae298381b3c109cca61a8892b8a60e06cf02a14e99) (_J 1 (_C 2 44 (_W 0xb414543f8d1205032909) (_C 11 22 (_J 0 (_W yH) (_J 0 (_W qY) (_J 0 (_W zI) (_C 5 41 (_W 0x2e8f078ef1b3c7c8d9e4a374f4ef1a7b2a173d9c0d9e51538f22a107834113cc48a841e2564b23e1078) (_J 18 (_W 0x22884784fb33c19d29f09f64f26f9a7ce072c09599e56358f3c0c5934113c04f03160c74b1c0c59) (_W 0x259a87813ecf4ecfb39e6ed38f420cca99381f3c25679e84f509326f9a7828dd3c64dda71e31dcb1070079)))))) (_J 0 (_W yH) (_J 0 (_W qY) (_J 0 (_W zI) (_J 17 (_W (MH zI 159 0x29380bfa13edf507787ab0b4bf899a5e8e8047 0 0x2000001)) (_W 0x253da7e14f63cb81161c0cb22f7c799592c08921e0f10cf42125816ea3c08638b221258))))))) (_W 0x8a771e3ec78f8cb267a96fb3c0a853a60bdcc532215fe98f3913c922bca61a8f9c89e0e06cf0e06e79)))) 25 ⟨A,B,C,E.1,E.2,F,G,H,K,L.1,L.2,M,N,O,P,Q,S,U,V,b.1,b.2,f,j,l,o⟩ (by decide+kernel)
theorem H9t (height:h=16):ur1.AJK h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact K6 base cur height
 .exact K7 base cur height
 .exact K8 base cur height
 .exact K9 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost4x70
