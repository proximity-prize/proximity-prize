import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 2098 _v1) (_m 1902 _v2)) (_m 4000 _v8)) (_m 926 _v3)) (_m 1123 _v7)) (_m 6344 _v4)) (_m 1384 _v6)) (_m 4680 _v5)) (_m 538 (_m 2 _v0))) (_m 1560 _v9))))
private abbrev _q1:=(_p (_s (_s _v2 _v8) (_m 2 _v10)))
private abbrev _q2:=(_p (_g (_s (_s _v2 _v8) (_m 2 _v10))))
private abbrev _q3:=(_p (_s (_s (_n 1) _v4) _v5))
private abbrev _q4:=(_p (_s (_a (_s (_s (_m 2 _v1) _v3) (_m 4 _v5)) (_m 3 _v4)) _v6))
private abbrev _q5:=(_p (_g (_s _v7 (_m 8 _v12))))
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem uCHJ (spill:2*w<=r+2*i \/ w+e<=r+g+i) (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0 -> u%4=3 -> -1<=y) :
  0<=2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y:=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd0 zd4
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have mt:=mtr g0
  have avoid:¬(r=1 /\ w=1):=fun p=>mz g0 p.1 p.2
  have hu0:=h0z g0
  have hu3:=adj g0
  have h0: 0<= i:=by clear * - ii;omega
  have h1: 0<= i-b:=by clear * - bi;omega
  have h2: 0<= b:=by clear * - bn;omega
  have h3: 0<= v:=by clear * - vn;omega
  have h4: 0<= 1-i-v:=by clear * - iv;omega
  have h6: 0<= 1-e:=by clear * - eu;omega
  have h7: 0<= r:=by clear * - rn;omega
  have h8: 0<= k+i:=by clear * - ki;omega
  have h9: 0<= 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0<= a:=by clear * - an;omega
  have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0<= 2*(u-z/2)-k+r-w /\ 0<= -(2*(u-z/2)-k+r-w):=by clear * - ord zd4;omega
  have h15: 0<= D+1:=by clear * - lo;omega
  have h16: 0<= g /\ 0<= -(g):=by clear * - g0;omega
  have h17: 0<= r+i-w:=by clear * - wi;omega
  have h18: 0<= w \/ 0<= k+w:=by clear * - zero;omega
  have h19: 0<= -v \/ 0<= r-2 /\ 0<= -w:=by clear * - z3 iv ii;omega
  have h21: 0<= 2*D+k-r+w \/ 0<= 2*D-k+r-w:=by clear * - zl;omega
  have h22: 0<= -v \/ 0<= k-1+2*w /\ 0<= 1-2*w-k \/ 0<= 2*k-2-r+2*w:=by clear * - mt iv ii;omega
  have h23: 0<= -r \/ 0<= r-2 \/ 0<= -w \/ 0<= w-2:=by clear * - avoid;omega
  have h24: 0<= k-a-2*g+2*w \/ 0<= 2*k-r+2*w:=by clear * - ms;omega
  have h27: 0<= y+2:=by clear * - hl;omega
  have h28: 0<= (u-z/2)-4*((u-z/2)/4) /\ 0<= 3-(u-z/2)+4*((u-z/2)/4):=by clear * - ii;omega
  have h30: 0<= (u-z/2)-4*((u-z/2)/4)-1 \/ 0<= y:=by clear * - hu0 zd4;omega
  have h31: 0<= r+2*i-2*w \/ 0<= r+i-w-e:=by clear * - spill g0;omega
  have h32: 0<= 4*((u-z/2)/4)-(u-z/2)+2 \/ 0<= y+1:=by clear * - hu3 zd4;omega
  have h33: 0<= k-r+w-1 \/ 0<= -1-k+r-w \/ 0<= y:=by clear * - hu0 zd4 ord;omega
  by_contra! bad64
  have bad: 0<= -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  exact _goL 20 6 [D,k,r,w,i,v,b,g,e,y,((r-e)/2),a,(0:ℤ),u,(z/2),((u-z/2)/4)] [_q0,(_p _v4),(_p (_s _v4 _v6)),(_p _v11),_q1,_q2,(_p (_s (_a (_s (_m 2 (_s _v13 _v14)) _v1) _v2) _v3)),(_p (_g (_s (_a (_s (_m 2 (_s _v13 _v14)) _v1) _v2) _v3))),(_p (_a _v0 (_n 1))),(_p _v7),(_p (_g _v7)),(_p (_s (_a _v2 _v4) _v3)),(_al (_p _v3) (_p (_a _v1 _v3))),(_al (_p (_g _v5)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v3)))),(_p _v6),(_al (_p (_a (_s (_a (_m 2 _v0) _v1) _v2) _v3)) (_p (_s (_a (_s (_m 2 _v0) _v1) _v2) _v3))),(_al (_p (_g _v5)) (_al (_bo (_p (_a (_s _v1 (_n 1)) (_m 2 _v3))) (_p (_s (_s (_n 1) (_m 2 _v3)) _v1))) (_p (_a (_s (_s (_m 2 _v1) (_n 2)) _v2) (_m 2 _v3))))),(_al (_p (_g _v2)) (_al (_p (_s _v2 (_n 2))) (_al (_p (_g _v3)) (_p (_s _v3 (_n 2)))))),(_al (_p (_a (_s (_s _v1 _v11) (_m 2 _v7)) (_m 2 _v3))) (_p (_a (_s (_m 2 _v1) _v2) (_m 2 _v3)))),(_p (_a _v9 (_n 2))),(_p (_s (_s _v13 _v14) (_m 4 _v15))),(_p (_a (_s (_n 3) (_s _v13 _v14)) (_m 4 _v15))),(_p _v5),(_al (_p (_s (_s (_s _v13 _v14) (_m 4 _v15)) (_n 1))) (_p _v9)),(_al (_p (_s (_a _v2 (_m 2 _v4)) (_m 2 _v3))) (_p (_s (_s (_a _v2 _v4) _v3) _v8))),(_al (_p (_a (_s (_m 4 _v15) (_s _v13 _v14)) (_n 2))) (_p (_a _v9 (_n 1)))),(_al (_p (_s (_a (_s _v1 _v2) _v3) (_n 1))) (_al (_p (_s (_a (_s (_n (-1)) _v1) _v2) _v3)) (_p _v9))),_q3,(_p (_s (_n 1) _v8)),(_p _v2),(_p (_a _v1 _v4)),_q4] (_C 10 (-1) (_W 0x428016e5) (_C 2 0 (_J 23 (_C 15 (-1) (_J 12 (_W 0x39021100111ca6) (_W 0x3900be111ca6)) (_J 13 (_W 0x2831e78bcf2c0f9f9e2388319ed85cba248e79bcf2c2311650ccb10625af9f2cab3961e3cb00) (_Z 13 33))) (_J 15 (_J 13 (_W 0x630cb03e7e7830b2c3f6172c3f2192cb0b964aacb08c45df9f2c92d962a6cb00) (_Z 13 33)) (_J 13 (_W 0xd259607cfcf0306587432f30b961f90c9670dcb48c45df9f2c9f196244cb00) (_Z 13 33)))) (_E (_s _v13 _v14) (-1) (_J 12 (_C 15 (-1) (_J 13 (_J 18 (_C 2 1 (_W 0x1094b110608e14143) (_C 10 0 (_W 0x21007e16e5) (_J 25 (_C 10 1 (_W 0x485bcf5825e7b5672c447964815cf460967a3572d30b9633dcb11c5630f08665918253c085b9e73dcb40) (_W 0xf6d979060b5062588ec2e5d1e32c3d0e5188b28665b76d2c8a7162cb4b00)) (_E (_s _v13 _v14) (-2) (_W 0x11db73f491962250b23e7e7ac2f2f231175ff4b70ce59edb2d2311606acb17c45808) (_C 1 0 (_W 0x93739e06f6cf090de7d18c73d553968491cf4588e787f11e5bd282ce4d9637b4b4486e7b28) (_W 0x1bcf2cbcf969cecbb79e5a6172c5f12473d2311650ccb273a593cf2cab39604d7cf00)))))) (_J 25 (_W 0x2f2de7b3ef2d7cf968796cfac2e587bf2e143969188b286659f2d2d8bb962dfcb00) (_W 0x11e5b3d1f796be7cb4c2e5e7bf2e143969188b286659f2d2d8bb962dfcb00))) (_C 10 0 (_W 0x1088e0ee07e5) (_J 25 (_C 10 1 (_W 0x5dfcb4b2de7b4912c51d9644d7cf42cb67d6172f610965188b286659b2d2c1df96b54720) (_W 0x73dcb4f1e5b4912d49196878cbac2e5e1e52ca311650ccb3e23967b2cea8e28ecb00)) (_E (_s _v13 _v14) (-2) (_W 0xf6d979244b0cf659f9f2d30b9633c30965188b28665976d2dea8e0efcb00) (_C 5 0 (_W 0x4491cf020c6781f3f3c5e7962bb0b963ba311650ccb10625af9f2cab39604d7cf00) (_W 0xe7b973b6cb4f9e5af9f2d30b962b933966e7cb28c4594332cbb697055cb00)))))) (_W 0x14806f0a7)) (_C 15 (-1) (_C 10 0 (_W 0x848683f9405) (_C 5 0 (_J 25 (_C 10 1 (_W 0x8567082339405) (_W 0xf6d960a1cba7de5a8312c476172f288e5188b28665b76d2c8bb962dfcb00)) (_E (_s _v13 _v14) (-2) (_W 0xf6d960a1cba7de5af9f2d30b9633bdf965188b28665976d2d8bb962dfcb00) (_C 1 0 (_W 0x93739e06f6cf290de7c18c73d553968491cf4588e787f11e5bd282ce4d9637b4b4486e7b28) (_W 0x1bcf2c89239e1e7cb2e765dbcf2d30b963ba311650ccb273a593cf2cab39604d7cf00)))) (_J 16 (_Z 16 37) (_J 16 (_C 3 (-1) (_W 0x8db79f3b6cbbf3e5812473c3f6172d7cf975188b28665976d2dab3960969cf00) (_W 0x16808ad19467077)) (_W 0x8f2d9e8fbcb5f3e582872c3f6172d3df975188b286659f2d2d8bb96381cb00))))) (_W 0x14806f0a7))) (_J 13 (_J 24 (_C 4 0 (_C 1 0 (_W 0x840424023843843f) (_J 17 (_Z 17 33) (_J 17 (_C 10 0 (_W 0x1088e0ae0be5) (_J 15 (_W 0x226de7ac2f2eaf396d79cb8c2e5b2192c89239e9188b4c2e5a9b72cab3961e3cb00) (_W 0x226de7a14973eaf396d79cb8c2e5b2192c89239e9188b54965a9b72cab3961e3cb00))) (_J 17 (_J 23 (_C 15 (-1) (_W 0x14a0670af) (_W 0x2831e7bf9f2e7cf970418cf6c2e59bcf2d89239e9188b2866588312e2b39604d7cf00)) (_J 15 (_W 0x585cb530e5cf9f2e30b9756dcb24325912473d231161fab39604d7cf00) (_W 0x692cb4aa65cf9f2e30b97460cb24325912473d231161fab39604d7cf00))) (_W 0x1bdf2c08319f7e7cb7f3e5c6172c89b79ec491cf48c4594332c41897159cb20))))) (_C 1 (-1) (_W 0x109482850423b843f) (_J 23 (_C 15 (-1) (_W 0x14a0670af) (_W 0x2831e7978f2ccdb973e7cb6bce5810633db0b974491cf48c4594332c41897159cb20)) (_W 0x60c4b1f825959e2e7cf96c738b0c2e589e248e7a4622ca1997559cb20)))) (_J 26 (_E (_s _v13 _v14) 0 (_W 0x1088e13e6) (_W 0x110633c9e7970f3cb779e5c6172e89239e9188b2866588312e2b3961e3cb00)) (_J 26 (_W 0x843f09703f) (_J 15 (_W 0xe17960f3cb879e596172cde7962390c964491cf48c45a6172e2b3961e3cb00) (_W 0x8a4b9e0f3cb879e596172cde7962390c964491cf48c45aa4b2e2b3961e3cb00))))) (_C 10 0 (_W 0x1087e0ee07e5) (_J 15 (_W 0x8f9f9e2f3cb185e5e12473c3f6172d90c971188b4c2e5af9f2cab3960969cf00) (_W 0x8f9f9e2f3cb0292e7e12473c3f6172d90c971188b54965af9f2cab3960969cf00))))))) 32 ⟨bad,h0,h1,h10,h11.1,h11.2,h12.1,h12.2,h15,h16.1,h16.2,h17,h18,h19,h2,h21,h22,h23,h24,h27,h28.1,h28.2,h3,h30,h31,h32,h33,h4,h6,h7,h8,h9⟩ (by decide +kernel)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have h0: 0<= i:=by clear * - ii;omega
  have h1: 0<= i-b:=by clear * - bi;omega
  have h4: 0<= 1-i-v:=by clear * - iv;omega
  have h6: 0<= 1-e:=by clear * - eu;omega
  have h8: 0<= k+i:=by clear * - ki;omega
  have h9: 0<= 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h15: 0<= D+1:=by clear * - lo;omega
  have h16: 0<= g-8:=by clear * - ge gd0;omega
  have h17: 0<= g-8*(g/8) /\ 0<= -(g-8*(g/8)):=by clear * - gd0;omega
  have h20: 0<= r-g:=by clear * - gr;omega
  have h21: 0<= w+r-2*g \/ 0<= r+i-2*g:=by clear * - far;omega
  have h28: 0<= y+2:=by clear * - hl;omega
  by_contra! bad64
  have bad: 0<= -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  exact _goL 18 5 [D,k,r,w,i,v,b,g,e,y,((r-e)/2),(0:ℤ),(g/8)] [_q0,(_p _v4),(_p (_s _v4 _v6)),_q1,_q2,(_p (_a _v0 (_n 1))),(_p (_s _v7 (_n 8))),(_p (_s _v7 (_m 8 _v12))),_q5,(_p (_s _v2 _v7)),(_al (_p (_s (_a _v3 _v2) (_m 2 _v7))) (_p (_s (_a _v2 _v4) (_m 2 _v7)))),(_p (_a _v9 (_n 2))),_q3,(_p (_s (_n 1) _v8)),(_p (_a _v1 _v4)),_q4] (_J 10 (_C 10 3 (_W 0x10a18824) (_C 12 1 (_W 0x236ce78de52c20c1662b0b03c6586172c3d0e4db0b4866596f22c0a7163444b00) (_W 0x11c2f3ca0c167e7cb03c6586172c3d0e1bc8b270a594332d0a7163444b00))) (_W 0x9ce963d471f3e583cf2c30b961db4b74f0584332d0e4961e3cb00)) 16 ⟨bad,h0,h1,h11.1,h11.2,h15,h16,h17.1,h17.2,h20,h21,h28,h4,h6,h8,h9⟩ (by decide +kernel)
 .have near:=hnu un np
  have h0: 0<= i:=by clear * - ii;omega
  have h1: 0<= i-b:=by clear * - bi;omega
  have h2: 0<= b:=by clear * - bn;omega
  have h3: 0<= v:=by clear * - vn;omega
  have h4: 0<= 1-i-v:=by clear * - iv;omega
  have h6: 0<= 1-e:=by clear * - eu;omega
  have h7: 0<= r:=by clear * - rn;omega
  have h8: 0<= k+i:=by clear * - ki;omega
  have h9: 0<= 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0<= a:=by clear * - an;omega
  have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h16: 0<= g-8:=by clear * - ge gd0;omega
  have h17: 0<= g-8*(g/8) /\ 0<= -(g-8*(g/8)):=by clear * - gd0;omega
  have h19: 0<= e-v:=by clear * - ve iv ii en;omega
  have h20: 0<= k-r+w /\ 0<= -(k-r+w):=by clear * - kn;omega
  have h23: 0<= -v \/ 0<= r-2:=by clear * - vr iv ii;omega
  have h24: 0<= 2*n-a-2*g+w+r \/ 0<= 4*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0<= r+i-g+2*D:=by clear * - lg;omega
  have h34: 0<= y-n+2:=by clear * - near;omega
  have h35: 0<= 3-n \/ 0<= y-3:=by clear * - near;omega
  by_contra! bad64
  have bad: 0<= -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  exact _goL 19 6 [D,k,r,w,i,v,b,g,e,y,((r-e)/2),a,(g/8),(0:ℤ),(0:ℤ),(0:ℤ),n] [_q0,(_p _v4),(_p (_s _v4 _v6)),(_p _v11),_q1,_q2,(_p (_s _v7 (_n 8))),(_p (_s _v7 (_m 8 _v12))),_q5,(_p (_s _v8 _v5)),(_p _v6),(_p (_a (_s _v1 _v2) _v3)),(_p (_g (_a (_s _v1 _v2) _v3))),(_al (_p (_g _v5)) (_p (_s _v2 (_n 2)))),(_al (_p (_a (_a (_s (_s (_m 2 _v16) _v11) (_m 2 _v7)) _v3) _v2)) (_p (_a (_a (_s (_m 4 _v16) (_m 2 _v7)) _v2) _v4))),(_p (_a (_s (_a _v2 _v4) _v7) (_m 2 _v0))),(_p _v5),(_p (_a (_s _v9 _v16) (_n 2))),(_al (_p (_s (_n 3) _v16)) (_p (_s _v9 (_n 3)))),_q3,(_p (_s (_n 1) _v8)),(_p _v2),(_p (_a _v1 _v4)),_q4] (_J 14 (_W 0xa48960494b1343e7cb4c2e592192c18596485cba79c5a30b2c6a8e1becb00) (_J 18 (_C 1 0 (_W 0x14672c2b396be7cb14e38165f3c30b960ffcb04325871d2d0e4972fc8ba0) (_C 4 0 (_C 10 1 (_W 0x841029607e105) (_C 0 1 (_W 0x183f2d9f796be7cb050e596172cb1c960614b4a23c4e22d8bb96191cb00) (_C 7 8 (_C 16 2 (_W 0x118e73ca1996cfbcb5f3e582872cb0b969efcb4a23cb1c2d8bb96191cb00) (_W 0x2c2e584622c219963dfcb47de5a7df2c14396585cbaa23e7bf2c8bb96381cb00)) (_W 0xd8e1610ccb67de5af9f2c143960639cf0c2e5a7bf2d288e238bb96191cb00)))) (_W 0x121d73c5e796fe7cb0248e78bf1c30b964864b036a5939d2e89116d59cb20))) (_C 10 (-1) (_W 0x42800ee5) (_J 13 (_C 2 0 (_C 12 1 (_W 0x2248e789f92c0f9f9e0fbcb8c2e5a2192c94396544744905bf9f2c8bb962594b00) (_W 0x585cb16fe581f3f3c1f797585cb2432581852c1439654477843af9f2c8bb961f7cb00)) (_C 7 8 (_C 0 3 (_C 1 (-1) (_W 0x24132796da2c0de79e45ab4f45dbe7912473c91ef9e1934b77a6586752c4f28) (_C 10 0 (_W 0x11f1f3c5e79608a2cfc3e5e796172d09af9e4491cf073a5defc2c7c796959cb20) (_W 0x1b4b2d124168fbcb53f2596172d10c964a1cb2a23e5a52c8bb962594b00))) (_C 1 0 (_C 4 0 (_W 0x941504c980057) (_W 0x6dfcb2866584622c3df964fbcb5f3e596172e14396544711c5dcb20)) (_W 0x6f3cb0866584622c1e7973e7cb2c2e5c12473c1ce9627ab39604d7cf00))) (_C 12 1 (_W 0x1c808f047) (_C 16 7 (_W 0x220fe7848173d9f796be7cb4c2e592192c2d2960a1cb2a23b9022e0bb960efcb00) (_C 0 7 (_C 1 (-1) (_W 0x9604655580057) (_C 4 0 (_C 10 0 (_W 0x108084e7100fc25) (_C 12 2 (_W 0x4491cf16965b6172e1f796a7e4b4c2e592192c94396544744905b5a52c8bb962594b00) (_W 0x24e2e7b83f2e9f796be7cb4c2e596392c0c2960a1cb2a23b4e22e0bb960efcb00))) (_W 0xeeb162858b0922586172e490ebe7cb4c2e594622cffd960c28b13d350b20))) (_C 1 (-1) (_W 0x9604655580057) (_C 4 0 (_C 1 0 (_W 0x941684c980057) (_C 12 2 (_W 0x2462e78bcf2d21996185cb479e5cf9f2d30b96c491cf073a5b4622eab39604d7cf00) (_W 0xb0b962f3cbd353e7cb4c2e592192c0c2960491cf073a5cc21e2b3963efcb00))) (_W 0x88411e2f3cb030a5bf21e7cf96985cb22ac581852c09239e0e74b13d59cb20)))))))) (_C 10 0 (_W 0x430c07e5) (_C 0 2 (_W 0xda5968fbcb5f3e582872c30b969efcb6a23c35c2d8bb96191cb00) (_C 12 1 (_W 0x2462e784332c7bf964fbcb4fbe582872c30b97944748c45b7bf2c8bb96381cb00) (_C 1 2 (_C 5 0 (_C 0 6 (_W 0x307e582872c938b9ecfbcb5f3e5a6172cb1c960614b4a23b4e22e0bb960efcb00) (_C 16 7 (_W 0x231ce784332c143965639cf67de5af9f2d30b969efcb4a23bb1c2e0bb960efcb00) (_C 12 2 (_W 0x48c5cf0c2e584332c14396fdfcb27de5a7df2d30b97544748c45b7bf2c8bb962dfcb00) (_W 0x585cb450e5b83f2c9f796adfcb4c2e592192c0c29694477843a41f2c8bb961f7cb00)))) (_W 0x1c82a091943f00084)) (_W 0x1bcf2c30b9657c79ede5812473cb0b964864b030a5939d2e610ea68ab3960881cf00))))))))) 24 ⟨bad,h0,h1,h10,h11.1,h11.2,h16,h17.1,h17.2,h19,h2,h20.1,h20.2,h23,h24,h25,h3,h34,h35,h4,h6,h7,h8,h9⟩ (by decide +kernel)
 .have h0: 0<= i:=by clear * - ii;omega
  have h1: 0<= i-b:=by clear * - bi;omega
  have h2: 0<= b:=by clear * - bn;omega
  have h3: 0<= v:=by clear * - vn;omega
  have h4: 0<= 1-i-v:=by clear * - iv;omega
  have h6: 0<= 1-e:=by clear * - eu;omega
  have h9: 0<= 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0<= a:=by clear * - an;omega
  have h11: 0<= r-e-2*((r-e)/2) /\ 0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0<= 2*u-z-k+r-w /\ 0<= -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0<= D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0<= u-2*(u/2) /\ 0<= 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0<= D+1:=by clear * - lo;omega
  have h16: 0<= g-8:=by clear * - ge gd0;omega
  have h17: 0<= g-8*(g/8) /\ 0<= -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0<= z /\ 0<= -(z):=by clear * - zz;omega
  have h20: 0<= w-2*g-a+r /\ 0<= -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0<= 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0<= 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0<= -v \/ 0<= a-1 /\ 0<= 1-a:=by clear * - va iv ii;omega
  have h27: 0<= y+2:=by clear * - hl;omega
  have h28: 0<= u-4*(u/4) /\ 0<= 3-u+4*(u/4):=by clear * - ii;omega
  have h29: 0<= u-4*(u/4)-1 \/ 0<= y+1:=by clear * - hu1;omega
  have h30: 0<= y \/ 0<= g-9 \/ 0<= -u \/ 0<= u-4*(u/4)-2 \/ 0<= 4*(u/4)-u:=by clear * - hs ge gd0;omega
  by_contra! bad64
  have bad: 0<= -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  exact _goL 23 6 [D,k,r,w,i,v,b,g,e,y,((r-e)/2),a,(g/8),u,(0:ℤ),(0:ℤ),(0:ℤ),(u/4),(u/2),z] [_q0,(_p _v4),(_p (_s _v4 _v6)),(_p _v11),_q1,_q2,(_p (_s (_a (_s (_s (_m 2 _v13) _v19) _v1) _v2) _v3)),(_p (_g (_s (_a (_s (_s (_m 2 _v13) _v19) _v1) _v2) _v3))),(_p (_s (_a _v0 _v13) (_m 2 _v18))),(_p (_s _v13 (_m 2 _v18))),(_p (_a (_s (_n 1) _v13) (_m 2 _v18))),(_p (_a _v0 (_n 1))),(_p (_s _v7 (_n 8))),(_p (_s _v7 (_m 8 _v12))),_q5,(_p _v19),(_p (_g _v19)),(_p _v6),(_p (_a (_s (_s _v3 (_m 2 _v7)) _v11) _v2)),(_p (_g (_a (_s (_s _v3 (_m 2 _v7)) _v11) _v2))),(_p (_s (_s (_a (_m 2 _v2) _v4) (_m 4 _v5)) _v3)),(_p (_s (_a (_a (_s (_a (_m 4 _v7) (_m 4 _v2)) (_m 2 _v8)) (_m 5 _v4)) (_n 2)) (_m 5 _v3))),(_al (_p (_g _v5)) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11)))),(_p (_a _v9 (_n 2))),(_p (_s _v13 (_m 4 _v17))),(_p (_a (_s (_n 3) _v13) (_m 4 _v17))),(_al (_p (_s (_s _v13 (_m 4 _v17)) (_n 1))) (_p (_a _v9 (_n 1)))),(_p _v5),(_al (_p _v9) (_al (_p (_s _v7 (_n 9))) (_al (_p (_g _v13)) (_al (_p (_s (_s _v13 (_m 4 _v17)) (_n 2))) (_p (_s (_m 4 _v17) _v13)))))),_q3,(_p (_s (_n 1) _v8)),_q4] (_C 18 0 (_W 0x4de5cf036de784e1f3d092b9ec79dcf82e7e78671cef29686240f02a06781bcb3def29685cfcf2532e7868) (_C 10 2 (_C 17 0 (_W 0x11a00440d053529c5010a8d08692b) (_C 17 1 (_J 28 (_C 1 4 (_W 0x7d04b9fa4581f3f3ce179608c5cfc42c59aad2c281173254b10ce587f55a5a08) (_W 0x30625a5e273d1f599e585cb0766e7e135f3cfe09746c80f08665d2f133cfe096159cb20)) (_J 28 (_W 0xc5140021b820ce523) (_J 28 (_W 0x29a30c7) (_J 28 (_C 18 2 (_W 0x1094d08f057) (_W 0x120c73d1eaf9e8b93cf4766e7b6172d09af9e5e3cb30625babc2d6179610ccb1062591eaf3cbc796159cb20)) (_W 0x8d10220682848a88e5010a8d08692b))))) (_W 0x8831fa65d28cf4c6ae7a161b3d20c79e0617cf35785817ce3c8f1f9e4831cf8219e7b20c73c9d289e478fcf02b3e7948))) (_C 1 4 (_C 4 0 (_W 0x8a7b9e0619cf30ce58f3f2c7cf968aadcf6c2e5c9872c4eb960864b7d585b4332c10c96e61cb40) (_C 12 1 (_W 0x123173c703967dfcb028e583ef2c3ef960a1cbac2e5e511ca31168e3cb54638511d3df9645dcb20) (_W 0x153c73cef296ac2cb1f3e5885b2c91219ed85cb8eda585a32dd3c1650ccb0fddb4b40))) (_J 22 (_C 7 8 (_C 18 1 (_C 2 7 (_W 0x1084907f108242c43) (_W 0x4f3cb1cee584622c5e796fe7cbcc2e5812473f1ce96d0ccb0e765b39d2dab39604d7cf00)) (_C 17 0 (_W 0xa4045707f04f) (_J 26 (_J 28 (_W 0x8a3961188b3efe593ef2c3ef96585cba50e5d511e1c796a8c70a23a7bf2c8bb962dfcb00) (_J 28 (_Z 28 35) (_J 28 (_W 0x843f09704f) (_J 28 (_C 18 2 (_W 0x84244708f057) (_W 0x68f9cf48a5c793dbf3d0bcf9f879dcf0b6ce78bcf2e147c9f8f3bcf02a067828f93d0f6f9e46c1cf04b9e7868)) (_Z 26 28))))) (_J 28 (_W 0x8a3961188b3efe593ef2c3ef96585cba50e5d511e1c796a8c70a23a7bf2c8bb962dfcb00) (_J 28 (_Z 28 35) (_J 28 (_W 0x843f09704f) (_J 28 (_W 0x451f3d328a5c793dbf3d0bcf9e547ccf23cee7b5b673c5e7970a3e4f82a067b28f93d0f6f9e46c1cf04b9e7868) (_C 17 1 (_W 0xf1f96619cb08c459f7f2c9f7961f7cb271e596172d9439754470fd0ccb0a23a7bf2c8bb962dfcb00) (_W 0x451f3d348a5c793dbf3d0bcf9ec79dcf2a3e6795b673c5e7970a3e4f82a067b28f93d0f6f9e46c1cf04b9e7868))))))))) (_C 12 1 (_W 0x1c80a7077) (_C 2 10 (_W 0x4a06b05b824089e3) (_C 1 9 (_W 0x8c7c9e216cb0eb2e7c18c73c176f9e8b11cf6248e7cded2c44796fac8b3936587fbda5a28) (_C 18 4 (_C 10 5 (_W 0xa424046a845f104282c0123) (_W 0x4c484f036ce787e380478452e3d12d96c923cf9a505a6d92d8c9b9e36ccb6db25918903c6941611b0b078727888)) (_C 1 10 (_C 4 0 (_W 0x941424946913c060903f) (_C 12 2 (_W 0x24a2e7883f2c25b96219cb328e5d5672c7bf968d5cb6c2e591a8432594a22ea19960864bc0) (_W 0xa9e39e7794b11ec2cb1f3e5885b2c91219ed85cb8eda585a32dd3c1650ccb0fddb4b40))) (_C 8 0 (_W 0x47cfcf673c5d8312dcf596f0bcb46d8594622f433961fa31160a74b025dc7808) (_C 3 22 (_C 4 0 (_C 18 5 (_C 13 10 (_W 0x23ab27c18903c08679e1f8929607cfcfd85e581ff73da3116a9e0bd0ce59a782d2311626a4b048e67808) (_C 7 16 (_C 1 11 (_W 0x5a12008b48583f91a23b43f) (_W 0x6f3cb08c459e772f1e797be7cbcc2e5812473f1ce96d0ccb0e765b39d2dab39604d7cf00)) (_W 0x235b87810633d0db79e2ffcf97985cb0248e7bf9f2cc189710ccb70625bf9f2c2b39604d7cf00))) (_W 0x11895f4cabbd1e2fd52a9f9247cf31285836d73c95bd9e5895cfd247e78326f3c312b9ecadecf081be7886be3c050)) (_W 0x49afcf173c5910633d53c1787cfcfd85e58248f3da3117a19cb0fd188b159e5908)) (_C 2 11 (_W 0x2860c781b203c88319e278f9f9e9d9bcf785e5a26bf3ca3117a19cb0fd188b159e5908) (_C 10 5 (_W 0x2100ce18e5) (_C 12 2 (_W 0x918b9e3b6cb2f438ae830588312f30b96078cb0fd188b48665e76d2c8a7162cb4b00) (_C 0 (-1) (_C 7 26 (_C 12 3 (_C 18 7 (_W 0x4de5cf7890e78de36de784e1f3d092b9ec79dcf82e7e78671cef29646240f22a06781bcb3def29685cfcf2532e7868) (_W 0x449c1d30577ae996daf3c7f712b3f1b6b9e76e4b05242793732ca4e09e55de8fb27067849c13d9b9960c29cf0813678e8)) (_W 0x1c810f06f)) (_W 0x273c58ff894582b2f3f09239e475cb02d459c132f64d961fe09960fb0b02dcc7828)) (_W 0x726cb039ee78df894582b2f3f09239e475cb02d459c132e1cf1627e09960fb0b02dcc7828))))))))))))) (_C 18 1 (_C 10 3 (_W 0x148491843f1884121600d) (_W 0x98909e06d9cf8380478452e3d12d96c923cf1a505bd282d36c96c64dcf1b665b6d92c8c481e51b0b078727888)) (_C 17 0 (_W 0xa4045707f04f) (_J 26 (_C 13 6 (_C 18 2 (_C 12 1 (_J 28 (_W 0x296e583c72ec95965244b1612596172e8f296c794b5e238961d21996078cb7e2394952cea8e28ecb00) (_J 28 (_W 0xe45f06f077) (_J 28 (_W 0x843f09704f) (_J 28 (_W 0x84a44708f057) (_Z 26 28))))) (_W 0x7121cf06f2e787e36de784e1f3d092b9ec79dcf02e7e7b173f3c338e7794b231207915033c0de59ef794b8532e7868)) (_C 12 1 (_W 0x32dee7820c73db9e9646dccf43ca5e6172d248961cf4b50625912de3e6179610ccb10625adb92cab3963b34b00) (_W 0xe2439e0a81cf0619e7e1b6f3c270f9e8495cf63cee78173f3d8b9f9e19c73bca5918903e0a819e7794b8532e7868))) (_C 12 1 (_W 0x196f73c08319e9cf4b236e67a1e52f30b969244b0e7a5a8312c896f1e90ccb70625adb92cab3963b34b00) (_C 18 4 (_W 0x4de5cf1890e787e36de784e1f3d092b9ec79dcf02e7e7b173f3c338e7794b231207915033c0de59ef794b8532e7868) (_C 2 10 (_W 0x9d0d9e219cb02524e987e6165919c73c89d79ed85cb048c6787cf2d12319e4864b44a487c4332c10c97096cb20) (_C 18 5 (_C 4 0 (_C 10 5 (_W 0x1220d73423d43f68136443fed) (_C 12 2 (_W 0x29bae7818673dc33970aacb66165836b2c30b97585cb65565a2192ccdd1750ccb04325ac332c92d9604d7cf00) (_W 0x7121cf46f2e78ae36de784e1f3d092b9ec79dcf02e7e7b173f3c338e7794b231207915033c0de59ef794b8532e7868))) (_W 0x27872781b673c0c481e278e011e176fcf44b65b248f3c69416f4a0b4db25b19373c6d996db64b68d85988)) (_C 12 2 (_W 0x4aef5d3024e0e98bee2567e36d73c1b99636e4b05242793732ca4e09e55de8f8db5e7825d33c24e09f0c29cf0813678e8) (_W 0x473dcf17f128b0565e7e12473c60996075cb02d459c132e1cf16726cb11cfb0b02dcc7828))))))) (_C 13 4 (_W 0x93759e4c9bcf46242791c023c22971e896cb0491e7bd282de94169b64bc326e796d92c8c481e51b0b078727888) (_C 7 8 (_J 28 (_W 0x24f45db0f2ca0c16285cb2c2e5df31cbc0e7cc7c8665e5872c8a7162ad0b00) (_J 28 (_Z 28 39) (_J 28 (_Z 28 38) (_J 28 (_W 0x112de3ca0c79e5cf4b236e67a1e52c88319e585cba9225873d2d4189710ccb70625adb92cab3963b34b00) (_C 17 1 (_W 0x14904f0e7) (_W 0x1418f3c096f1edcf4b236e67a1e52db0b964418cf69225873d2d4189710ccb70625adb92cab3963b34b00)))))) (_C 12 1 (_W 0x1c80c7077) (_C 10 5 (_W 0x189693c0cf5ba6238a3e1e1f5a8f63cee7b3a4c3c55a160970b274987c33d63c8a819f512d0f4d145968) (_W 0x8adc9e278c4a9e137b0f6491e7b121e3c13d160b54b2243c7e19373f56e165f64b067ac7888)))))))))))) 32 ⟨bad,h0,h1,h10,h11.1,h11.2,h12.1,h12.2,h13,h14.1,h14.2,h15,h16,h17.1,h17.2,h18.1,h18.2,h2,h20.1,h20.2,h21,h22,h23,h27,h28.1,h28.2,h29,h3,h30,h4,h6,h9⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
