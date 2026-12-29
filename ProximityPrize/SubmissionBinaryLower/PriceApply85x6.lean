import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x13
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x14
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x16
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x17
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x18
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x19
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x20
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x5
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceLift85x0
import ProximityPrize.SubmissionBinaryLower.PriceLift85x1
import ProximityPrize.SubmissionBinaryLower.PriceLift85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85x11
import ProximityPrize.SubmissionBinaryLower.PriceLift85x2
import ProximityPrize.SubmissionBinaryLower.PriceLift85x3
import ProximityPrize.SubmissionBinaryLower.PriceLift85x4
import ProximityPrize.SubmissionBinaryLower.PriceLift85x5
import ProximityPrize.SubmissionBinaryLower.PriceLift85x6
import ProximityPrize.SubmissionBinaryLower.PriceLift85x7
import ProximityPrize.SubmissionBinaryLower.PriceLift85x8
import ProximityPrize.SubmissionBinaryLower.PriceLift85x9
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
import ProximityPrize.SubmissionBinaryLower.G5Gates77Bridge
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
private theorem wcc (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
section
open uga FQ RationalRows
private theorem packedMode2048 (z:wb9) (ha:z.x20=z.x8-z.x27)
 (jet:u1Y 2048 .psi z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14
  ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
  (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr z.mix z.back) :
 seen (coords z) g5D124:=by
 obtain ⟨mode,J,⟨jf,⟨d,minD,_,_,je,jd,_⟩,_⟩,pay⟩:=jet
 norm_num at minD
 cases mode with
 | e =>
  have b:J+8192<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19)):=by linear_combination je rfl+2*minD
  exact Or.inl ⟨qic z J b pay,⟨qi5 z J b pay,qiZ z J b pay⟩⟩
 | d =>
  have b:J+4096<=(2*(z.x18-z.x19)+(z.x15-2*z.x19)):=by linear_combination jd rfl+minD
  have projected:holds (coords z) gratezV0Q2048:=by
   have h:=qiY z J b pay
   change 15119786063872+((-1873136)*z.cr+((86870662)*z.db+((131681874)*z.dt+((50747398)*z.du+((-79106098)*z.joint+((-1033135)*z.sr+((-11175309)*z.x10+((-13772646)*z.x14+((22350479)*z.x15+((-28396780)*z.x17+((14391031)*z.x18+((-87488769)*z.x19+((8846377)*z.x27+((-36123717)*z.x4+((-6389896)*z.x5+((101494547)*z.x6+((-8846377)*z.x8)))))))))))))))))<=0 at h
   change 15119786063872+((-1873136)*z.cr+((86870662)*z.db+((131681874)*z.dt+((50747398)*z.du+((-79106098)*z.joint+((-1033135)*z.sr+((-11175309)*z.x10+((-13772646)*z.x14+((22350479)*z.x15+((-28396780)*z.x17+((14391031)*z.x18+((-87488769)*z.x19+((-8846377)*z.x20+((-36123717)*z.x4+((-6389896)*z.x5+((101494547)*z.x6))))))))))))))))<=0
   rw [ha]
   linear_combination h
  exact Or.inr (Or.inl ⟨qmO z J b pay,⟨qm6 z J b pay,projected⟩⟩)
 | z =>
  have b:J<=0:=jf
  exact Or.inr (Or.inr ⟨qmb z J b pay,⟨qof z J b pay,qiG z J b pay⟩⟩)
end
theorem uDff {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 16 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 16 d C S74->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 16 d C->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have a8:=wii q gate.cross15
 have a9:=wg1 q gate.crossPlus73
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a132:=uuD q mn
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a263:=uAZn q b.s
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a354:=xF5 q (by simpa only [q,wcc] using duo)
 have a363:=qDi q (by simpa only [q,wcc] using duo)
 have a597:=uCKJ q (by simpa only [q,wcc] using duo) rfl (by norm_num [q])
 have a692:=uCK7 q (by simpa only [q,wcc] using spduo)
 have a694:=uCK8 q (by simpa only [q,wcc] using duo) rfl
 have a698:=uCLB q (by simpa only [q,wcc] using duo) rfl (by norm_num [q])
 have a890:=uAga q (by simpa only [q,wcc] using duo)
 have a966:=uml q geo.tr.1
 have a1001:=uqG q geo.tr.1
 have a1005:=uyi q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB68 (z:=q) ⟨⟨⟨⟨⟨a19,⟨a8,(uCK9 q (by simpa only [q,wcc] using duo))⟩⟩,⟨a597,⟨a307,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨a115,⟨a118,a350⟩⟩⟩⟩,⟨⟨⟨a337,⟨a320,a294⟩⟩,⟨a302,⟨a300,a131⟩⟩⟩,⟨⟨a345,⟨(ugS q bad),a132⟩⟩,⟨⟨(ujJ q gFee pos),a890⟩,⟨a354,a363⟩⟩⟩⟩⟩,⟨(g5gG2rankpair76 q (band.g2Rank16 rfl).1),(g5gG2rankuA2fStrict q (band.g2Rank16 rfl).2.2)⟩⟩
  ·exact uB69 (z:=q) ⟨⟨⟨⟨⟨a19,⟨a8,(uCK9 q (by simpa only [q,wcc] using duo))⟩⟩,⟨a597,⟨a327,a307⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨a300,⟨a134,a131⟩⟩⟩,⟨⟨a345,⟨(ugS q bad),a132⟩⟩,⟨⟨(ujK q gFee neg),a890⟩,⟨a354,a363⟩⟩⟩⟩⟩,⟨(g5gG2rankpair76 q (band.g2Rank16 rfl).1),(g5gG2rankuA2fStrict q (band.g2Rank16 rfl).2.2)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7A (z:=q) ⟨⟨⟨⟨⟨(wfk q gate.short63),⟨a19,a8⟩⟩,⟨⟨(uCK9 q (by simpa only [q,wcc] using duo)),a597⟩,⟨a327,a307⟩⟩⟩,⟨⟨⟨a331,a348⟩,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨⟨(by change q.dt<=0;norm_num[q]),a349⟩,⟨a298,a293⟩⟩⟩,⟨⟨⟨a134,a131⟩,⟨a345,(uf9 q bad)⟩⟩,⟨⟨a132,(ujJ q gFee pos)⟩,⟨a354,a363⟩⟩⟩⟩⟩,(g5bandg5D113 q band)⟩
  ·exact uB7B (z:=q) ⟨⟨⟨⟨⟨(wfk q gate.short63),⟨a19,a8⟩⟩,⟨⟨(uCK9 q (by simpa only [q,wcc] using duo)),a597⟩,⟨a327,a307⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨⟨(by change q.dt<=0;norm_num[q]),a349⟩,⟨a298,a293⟩⟩⟩,⟨⟨⟨a134,a131⟩,⟨a345,(uf9 q bad)⟩⟩,⟨⟨a132,(ujK q gFee neg)⟩,⟨a354,a363⟩⟩⟩⟩⟩,(g5bandg5D113 q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7C (z:=q) a12 a298 (g5EvenOk q gate.crossEven75) a363 a13 (weX q bad) a115 a118 a127 a130 a131 a132 a134 (ujJ q gFee pos) a294 a302 a307 a320 a327 a337 a345 a348 a349 a350 a354 a698 a890
  ·exact uB7D (z:=q) a12 a293 a298 (g5EvenOk q gate.crossEven75) a363 a13 (weX q bad) a115 a118 a127 a130 a131 a132 a134 (ujK q gFee neg) a294 a302 a307 a320 a327 a337 a345 a348 a349 a350 a354 a698 a890
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7E (z:=q) ⟨⟨⟨⟨⟨a19,⟨a20,a597⟩⟩,⟨a327,⟨a307,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,a300⟩⟩,⟨⟨a293,a134⟩,⟨a131,a345⟩⟩⟩,⟨⟨(ugA q bad),⟨a132,(uqA q b.hz)⟩⟩,⟨⟨(ujJ q gFee pos),a890⟩,⟨a354,a363⟩⟩⟩⟩⟩,(g5bandg5D113 q band)⟩
  ·exact uB7F (z:=q) ⟨⟨⟨⟨⟨a19,⟨a8,a597⟩⟩,⟨a327,⟨a307,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,a300⟩⟩,⟨a293,⟨a134,a131⟩⟩⟩,⟨⟨a345,⟨(ugA q bad),a132⟩⟩,⟨⟨(ujK q gFee neg),a890⟩,⟨a354,a363⟩⟩⟩⟩⟩,(g5bandg5D113 q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7G (z:=q) a9 (wcX q gate.crossFour73) a115 a118 a127 a130 a131 a132 a134 (ujJ q gFee pos) (ugL q bad) a294 a298 a302 a307 a320 a327 a337 a348 a349 a354 a363
  ·exact uB7H (z:=q) a9 (wcX q gate.crossFour73) a115 a118 a127 a130 a131 a134 (ujK q gFee neg) (ugL q bad) a293 a294 a298 a302 a307 a320 a327 a337 a348 a349 a354 a363
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7I (z:=q) ⟨⟨a597,⟨a331,a300⟩⟩,(qyI q band)⟩ a12 (g5EvenOk q gate.crossEven75) a298 a363 a13 a115 a118 a127 a130 a131 a132 a134 (ujJ q gFee pos) (ugK77_weak q bad) a294 a302 a307 a320 a327 a337 a345 a348 a349 a350 a354 a698 a890
  ·exact uB7J (z:=q) ⟨⟨a597,a300⟩,(qyI q band)⟩ a12 (g5EvenOk q gate.crossEven75) a293 a298 a363 a13 a115 a118 a127 a130 a131 a132 a134 (ujK q gFee neg) (ugK77_weak q bad) a294 a302 a307 a320 a327 a337 a345 a348 a349 a350 a354 a698 a890
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7K (z:=q) a298 a363 a12 a13 a115 a118 a127 a130 a131 a132 a134 (ujJ q gFee pos) (ugJ77_weak q bad) a294 a302 a307 a320 a327 a337 a345 a348 a350 a354 a698 a890
  ·exact uB7L (z:=q) a293 a298 a363 a12 a13 a115 a118 a127 a130 a131 a132 a134 (ujK q gFee neg) (ugJ77_weak q bad) a294 a302 a307 a320 a327 a337 a345 a348 a350 a354 a698 a890
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7M (z:=q) ⟨⟨⟨⟨⟨a19,⟨a8,(uCK9 q (by simpa only [q,wcc] using duo))⟩⟩,⟨a597,⟨a307,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨a115,⟨a118,a350⟩⟩⟩⟩,⟨⟨⟨a337,⟨a320,a294⟩⟩,⟨a302,⟨a300,a131⟩⟩⟩,⟨⟨a345,⟨(ugC q bad),a132⟩⟩,⟨⟨(ujJ q gFee pos),a890⟩,⟨a354,a363⟩⟩⟩⟩⟩,⟨(g5gG2rankpair76 q (band.g2Rank16 rfl).1),(g5gG2rankuA2fStrict q (band.g2Rank16 rfl).2.2)⟩⟩
  ·exact uB7N (z:=q) ⟨⟨⟨⟨⟨a19,⟨a8,(uCK9 q (by simpa only [q,wcc] using duo))⟩⟩,⟨a597,⟨a327,a307⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨a300,⟨a134,a131⟩⟩⟩,⟨⟨a345,⟨(ugC q bad),a132⟩⟩,⟨⟨(ujK q gFee neg),a890⟩,⟨a354,a363⟩⟩⟩⟩⟩,⟨(g5gG2rankpair76 q (band.g2Rank16 rfl).1),(g5gG2rankuA2fStrict q (band.g2Rank16 rfl).2.2)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7O (z:=q) a350 a363 a890 (qPY q (by simpa only [q,wcc] using duo)) a12 a13 a127 a130 a131 a132 a134 (ujJ q gFee pos) (ugE q bad) a294 a298 a302 a307 a320 (ubz q pos) a327 a337 a345 a348 a354 a597 a698
  ·exact uB7P (z:=q) a127 a132 a134 a350 a890 (qPY q (by simpa only [q,wcc] using duo)) a12 a13 a130 a131 a140 (ujK q gFee neg) (ugE q bad) a293 a294 a298 a302 a307 a320 a327 a333 a337 a345 a348 a354 a363 a597 a698
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBts (z:=q) a134 a320 a327 (qPY q (by simpa only [q,wcc] using duo)) (uCK9 q (by simpa only [q,wcc] using duo)) a8 a19 a115 a118 a127 a130 a131 a132 (ujJ q gFee pos) (ugB q bad) a294 a300 a302 a307 (ubz q pos) a331 a337 a346 a348 a354 a597 a694
  ·exact uBtt (z:=q) a345 (uCK9 q (by simpa only [q,wcc] using duo)) a8 a19 a127 a130 a131 a132 a134 a139 a140 (ujK q gFee neg) (ugB q bad) a294 a300 a302 a307 a327 a333 a337 a346 a348 a354 a597 a694
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7Q (z:=q) ⟨⟨⟨⟨⟨(wei q gate.crossFour68),⟨a19,a20⟩⟩,⟨⟨a8,(uCK9 q (by simpa only [q,wcc] using duo))⟩,⟨a597,(g3variation q bad).2.2⟩⟩⟩,⟨⟨a331,⟨a348,a127⟩⟩,⟨⟨a130,a115⟩,⟨a118,a350⟩⟩⟩⟩,⟨⟨⟨a337,⟨a320,a294⟩⟩,⟨⟨a302,(by change q.dt<=0;norm_num[q])⟩,⟨a349,a298⟩⟩⟩,⟨⟨a293,⟨a131,a345⟩⟩,⟨⟨a132,(ujJ q gFee pos)⟩,⟨a354,a363⟩⟩⟩⟩⟩,(g5bandg5D113 q band)⟩
  ·exact uB7R (z:=q) ⟨⟨⟨⟨⟨(wei q gate.crossFour68),⟨a19,a20⟩⟩,⟨⟨a8,(uCK9 q (by simpa only [q,wcc] using duo))⟩,⟨a597,(g3variation q bad).2.2⟩⟩⟩,⟨⟨⟨a327,a331⟩,⟨a348,a127⟩⟩,⟨⟨a130,a115⟩,⟨a118,a350⟩⟩⟩⟩,⟨⟨⟨a337,⟨a320,a294⟩⟩,⟨⟨a302,(by change q.dt<=0;norm_num[q])⟩,⟨a349,a298⟩⟩⟩,⟨⟨⟨a293,a134⟩,⟨a131,a345⟩⟩,⟨⟨a132,(ujK q gFee neg)⟩,⟨a354,a363⟩⟩⟩⟩⟩,(g5bandg5D113 q band)⟩
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7S (z:=q) (wei q gate.crossFour68) a115 a118 a134 a327 a350 (by change q.dt<=0;norm_num[q]) (qPY q (by simpa only [q,wcc] using duo)) a349 a13 a1005 a12 a127 a130 a131 a132 (ujJ q gFee pos) (umf q badR) (ugj q badL) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a345 a348 a354 a363 a698
  ·exact uB7T (z:=q) (wei q gate.crossFour68) a115 a118 a350 (by change q.dt<=0;norm_num[q]) (qPY q (by simpa only [q,wcc] using duo)) a293 a349 a13 a890 a1005 a12 a127 a130 a131 a132 a134 a140 (ujK q gFee neg) (umf q badR) (ugj q badL) a294 a298 a302 a307 a320 a327 a333 a337 a345 a348 a354 a363 a698
theorem uCYS {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 16 d C S74->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 16 d C->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=wii q gate.cross15
 have a11:=wcX q gate.crossFour73
 have a19:=wdN q gate.short41b
 have a43:=wkr q fit.area
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a132:=uuD q mn
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a354:=xF5 q duo
 have a363:=qDi q duo
 have a596:=qPY q duo
 have a630:=uAw7 q duo
 have a695:=uCK9 q duo
 have a890:=uAga q duo
 have a991:=uyj q geo.tr.1
 have a1047:=uCE9 q geo.tr.2
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBv2 (z:=q) (wcX q gate.crossFour73) a125 a126 a130 a131 a132 a133 (ujJ q gFee pos) (ugD q bad) a294 a301 a302 a307 a320 a327 a331 a337 a348 a349 a350 a354 a363
  ·exact uBv3 (z:=q) (wcX q gate.crossFour73) a125 a126 a130 a131 a133 (ujK q gFee neg) (ugD q bad) a293 a294 a301 a302 a305 a307 a313 a320 a327 a337 a348 a349 a350 a354 a363
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBv4 (z:=q) a8 a19 a115 a118 a130 a131 a132 (ujJ q gFee pos) (ugb q bad) a294 a298 a302 a307 a320 (ubz q pos) a337 a349 a350 a354 a363
  ·exact uBv5 (z:=q) a8 a19 a115 a118 a127 a130 a131 a133 (ujK q gFee neg) (ugb q bad) a293 a294 a297 a302 a304 a307 a320 a327 a337 a346 a349 a350 a354 a363
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBv6 (z:=q) a43 a115 a118 a127 a130 a131 a132 (ujJ q gFee pos) a294 a297 a298 a307 a320 a331 a337 a346 a348 a350 a596 a630 a695 a890 (u18 q ⟨ht,bad⟩)
  ·exact uBv7 (z:=q) a43 a115 a118 a122 a127 a130 a131 a132 a133 a138 (ujK q gFee neg) a294 a298 a302 a304 a307 a320 a327 a337 a348 a350 a596 a630 a695 a890 a991 a1047 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a8:=wii q gate.cross15
   have a10:=wei q gate.crossFour68
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a131:=up9 q cut
   have a132:=uuD q mn
   have a133:=ueE q r.r6
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a304:=ujs q r.ixn
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a354:=xF5 q duo
   have a363:=qDi q duo
   have a366:=xNG q duo
   have a630:=uAw7 q duo
   have a643:=uAxE q duo
   have a1005:=uyi q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBv8 (z:=q) ⟨⟨⟨⟨⟨⟨(wnp q bad5),a17⟩,⟨(zdH q bad0),a8⟩⟩,⟨⟨a366,(g5ofggate_nqFour76 q gate.nqFour76)⟩,⟨(qAI q prices),⟨a327,a307⟩⟩⟩⟩,⟨⟨⟨a331,a348⟩,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a337,⟨a320,a294⟩⟩⟩⟩⟩,⟨⟨⟨⟨a302,a133⟩,⟨a126,a125⟩⟩,⟨⟨a285,a312⟩,⟨a306,⟨a131,(by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range])⟩⟩⟩⟩,⟨⟨⟨(by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]),(g5ofgmove_ht q r.ht)⟩,⟨a296,⟨a132,(wix q failB)⟩⟩⟩,⟨⟨a284,(ujJ q gFee pos)⟩,⟨(xQq q prices),⟨a354,a363⟩⟩⟩⟩⟩⟩,⟨(g5gG2rankpair76 q (band.g2Rank16 rfl).1),(g5gG2rankuA2fStrict q (band.g2Rank16 rfl).2.2)⟩⟩
   ·exact uBv9 (z:=q) ⟨⟨⟨⟨⟨⟨(wnp q bad5),a17⟩,⟨(zdH q bad0),a8⟩⟩,⟨⟨a366,(g5ofggate_nqFour76 q gate.nqFour76)⟩,⟨(qAI q prices),⟨a327,a307⟩⟩⟩⟩,⟨⟨⟨a331,a348⟩,⟨a130,⟨a115,a118⟩⟩⟩,⟨⟨a350,a337⟩,⟨a320,⟨a294,a302⟩⟩⟩⟩⟩,⟨⟨⟨⟨(uiy q b.r0),a133⟩,⟨a126,a125⟩⟩,⟨⟨a285,a312⟩,⟨a306,⟨a131,(by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range])⟩⟩⟩⟩,⟨⟨⟨a303,(g5ofgmove_ht q r.ht)⟩,⟨a296,⟨a132,(wix q failB)⟩⟩⟩,⟨⟨a284,(ujK q gFee neg)⟩,⟨(xQq q prices),⟨a354,a363⟩⟩⟩⟩⟩⟩,⟨(g5gG2rankpair76 q (band.g2Rank16 rfl).1),(g5gG2rankuA2fStrict q (band.g2Rank16 rfl).2.2)⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a8:=wii q gate.cross15
   have a10:=wei q gate.crossFour68
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a43:=wkr q fit.area
   have a115:=udf q b.p15
   have a116:=Fsq q r.hb
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a131:=up9 q cut
   have a132:=uuD q mn
   have a133:=ueE q r.r6
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a304:=ujs q r.ixn
   have a305:=ufd q r.ha
   have a311:=umJ q ln
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a354:=xF5 q duo
   have a363:=qDi q duo
   have a366:=xNG q duo
   have a643:=uAxE q duo
   have a890:=uAga q duo
   have a1005:=uyi q band
   have a1048:=uAvX q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwA (z:=q) (ue8 q r.r3) (qAI q prices) (ueb q band.cap) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a10 a17 a19 a43 a115 a118 a125 a126 a127 a130 a131 a132 a133 (ujJ q gFee pos) (ugM q bad) a284 a285 a294 a299 a302 a303 a305 a311 a312 a313 a320 (ubz q pos) a327 a331 a337 a348 a350 a354 a363 a366 a643 a890 a1005
   ·exact uBwB (z:=q) (uej q band.cc) (xc8 q prices) (ue8 q r.r3) (qAI q prices) a1005 (ueb q band.cap) a331 (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 a10 a17 a19 a115 a116 a118 a125 a126 a127 a130 a131 a132 a133 (ujK q gFee neg) (ugM q bad) a284 a285 a294 a299 a301 a302 a303 a304 a305 a311 a312 a313 a320 a327 a337 a348 a350 a354 a363 a366 a643 a890 a1048
theorem uDfg {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 2048 d C S74->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=wii q gate.cross15
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a31:=woO q fine2048
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a245:=VU4 q mFee
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a400:=zUf q (by simpa only [q,wcc] using prices)
 have a490:=uCI4 q (by simpa only [q,wcc] using duo) rfl
 have a741:=uAf7 q (by simpa only [q,wcc] using prices)
 have a833:=jR8 q (by simpa only [q,wcc] using prices)
 have a889:=uwy q (by simpa only [q,wcc] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7U (z:=q) a348 (qgl q (by simpa only [q,wcc] using duo)) a8 a19 a31 a115 a118 a127 a204 a205 (ugS q bad) a245 (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a337 a341 a346 a350 a490 a889
  ·exact uB7V (z:=q) a331 a348 (qgl q (by simpa only [q,wcc] using duo)) a8 a19 a31 a115 a118 a127 a130 a134 a204 a205 (ugS q bad) a245 (ujS q gFee neg) a294 a298 a302 a320 a327 a337 a341 a346 a350 a490 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdf (z:=q) a20 a31 a115 a118 a127 a204 a205 (uf9 q bad) (ujR q gFee pos) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdg (z:=q) a20 a31 a115 a118 a127 a130 a134 a204 a205 (uf9 q bad) (ujS q gFee neg) a294 a302 a320 a327 a341 a348 a349 a400 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdh (z:=q) a13 a31 (weX q bad) a115 a118 a127 a204 a205 (ujR q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdi (z:=q) a13 a31 (weX q bad) a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdj (z:=q) a20 a31 a115 a118 a127 a204 a205 (ugA q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a348 a400 a889
  ·exact uAdk (z:=q) a18 a20 a31 a115 a118 a127 a130 a134 a204 a205 (ugA q bad) (ujS q gFee neg) a294 a298 a302 a320 a327 a341 a348 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdl (z:=q) (wcX q gate.crossFour73) a13 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugL q bad) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdm (z:=q) (wcX q gate.crossFour73) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugL q bad) a294 a302 a320 a327 a341 a348 a349 a400 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdn (z:=q) a13 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugK77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdo (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugK77_weak q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdp (z:=q) a13 a31 a115 a118 a127 a204 a205 (ugJ77_weak q bad) (ujR q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdq (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ugJ77_weak q bad) (ujS q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7W (z:=q) a19 a20 a298 (qgl q (by simpa only [q,wcc] using duo)) a9 a10 a31 a115 a118 a127 a204 a205 a245 (ujR q gFee pos) (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a346 a348 a490 a889
  ·exact uB7X (z:=q) a19 a20 a298 (qgl q (by simpa only [q,wcc] using duo)) a9 a10 a31 a115 a118 a127 a130 a204 a205 a245 (ujS q gFee neg) (ugC q bad) a294 a300 a302 a320 a331 a337 a341 a346 a348 a490 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtc (z:=q) a13 a31 a127 a130 a134 a204 a205 (ujR q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a341 a348 a349 a741 a833 a889
  ·exact uAtd (z:=q) a13 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a341 a348 a349 a741 a833 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdQ (z:=q) a19 a31 a115 a118 a127 a130 a134 a204 a205 (ujR q gFee pos) (ugB q bad) a294 a302 a320 a327 a348 a350 a400 a833 a889
  ·exact uAdR (z:=q) a19 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a348 a350 a400 a833 a889
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdC (z:=q) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a18 (zTZ q (by simpa only [q,wcc] using spduo)) a20 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (wet q b.n3 badx6) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdD (z:=q) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a18 (zTZ q (by simpa only [q,wcc] using spduo)) a20 a31 a115 a118 a127 a130 a204 a205 (ujS q gFee neg) (wet q b.n3 badx6) a294 a302 a320 a331 a341 a348 a349 a400 a889
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdE (z:=q) a13 a31 a127 a130 a204 a205 (ujR q gFee pos) (ugj q badL) a294 a302 a320 (ubz q pos) a331 a337 a341 a348 a349 a741 a833 a889
  ·exact uAdF (z:=q) a13 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugj q badL) a294 a302 a320 a327 a333 a337 a341 a348 a349 a741 a833 a889
theorem uCYT {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 2048 d C S74->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a31:=woO q fine2048
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a204:=um5 q cut
 have a205:=unN q mn
 have a245:=VU4 q mFee
 have a294:=udW q r.dn
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a400:=zUf q prices
 have a822:=uAyQ q duo
 have a833:=jR8 q prices
 have a889:=uwy q prices
 have a908:=jOB q prices
 have a934:=uAzB q prices
 have a966:=uml q geo.tr.1
 have a1011:=usA q geo.tr.2
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdS (z:=q) a10 a19 a31 a115 a117 a126 a204 a205 (ujR q gFee pos) (ugD q bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a349 a350 a833
  ·exact uAdT (z:=q) a10 a19 a31 a115 a117 a125 a126 a133 a204 a205 (ujS q gFee neg) (ugD q bad) a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a833
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdU (z:=q) a19 a31 a115 a118 a127 a204 a205 (ugb q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a349 a350 a833
  ·exact uAtm (z:=q) a19 a31 a115 a118 a127 a130 a133 a204 a205 (ugb q bad) (ujS q gFee neg) a294 a298 a302 a304 a320 a327 a341 a349 a350 a833
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwC (z:=q) a31 a118 a127 a130 a204 a205 a245 (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a330 a331 a337 a341 a348 a349 a400 a822 a889 a908 a934 a966 a1011 (uhm q ⟨ht,bad⟩)
  ·exact uBwD (z:=q) a31 a115 a118 a127 a130 a204 a205 a245 (ujS q gFee neg) a294 a298 a302 a320 a331 a337 a341 a348 a349 a400 a822 a889 a908 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=wef q failB
   have a31:=woO q fine2048
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a245:=VU4 q mFee
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a822:=uAyQ q duo
   have a889:=uwy q prices
   have a908:=jOB q prices
   have a934:=uAzB q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwE (z:=q) (wix q failB) (wjt q bad4) (XkT q prices) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (uf5 q r.tn) (zoc q band) a118 (ug9 q b.p12) (uiN q b.p16) a348 a349 (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (wg9 q bad6) (ueR q b.p17) a133 (ufd q r.ha) (ufe q r.sn) a327 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (uml q geo.tr.1) (wiC q bad3) (whI q bad7) a17 a31 a115 a117 a125 a126 a204 a205 a245 (ujR q gFee pos) a285 a294 a295 a303 a306 a312 a320 a331 a337 a341 a350 a822 a889 a908 a934
   ·exact uBwF (z:=q) ⟨(uf5 q r.tn),(wix q failB)⟩ (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (ufd q r.ha) (ufe q r.sn) a350 (wjt q bad4) (XkT q prices) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (zoc q band) (wg9 q bad6) (whI q bad7) a17 a31 a115 a117 a118 a125 a126 a133 a204 a205 a245 (ujS q gFee neg) a285 a294 a295 a306 a312 a320 a327 a337 a341 a348 a349 a822 a889 a908
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a10:=wei q gate.crossFour68
   have a17:=wef q failB
   have a31:=woO q fine2048
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a245:=VU4 q mFee
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a491:=uCI5 q duo
   have a889:=uwy q prices
   have a908:=jOB q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwG (z:=q) (uf5 q r.tn) (qgl q duo) (ue8 q r.r3) (uen q r.r4) (ufd q r.ha) (ufe q r.sn) (uAzB q prices) (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (q.x20+(q.x27+(-1)*q.x8))<=0;dsimp only [q];ring_nf<;>norm_num) (uCI4 q duo rfl) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) a10 a17 a31 a115 a118 a125 a127 a204 a205 a245 (ujR q gFee pos) (ugM q bad) a285 a294 a301 a302 a303 a312 a320 (ubz q pos) a331 a337 a341 a348 a350 a491 a889 a908
   ·exact uBwH (z:=q) (ue8 q r.r3) (uen q r.r4) (uf5 q r.tn) (ufd q r.ha) (ufe q r.sn) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) a10 a17 a31 a115 a118 a125 a130 a133 a204 a205 a245 (ujS q gFee neg) (ugM q bad) a285 a294 a301 a302 a303 a312 a320 a327 a331 a337 a341 a348 a350 a491 a889 a908
theorem uDfh {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 2048 d C S74->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a8:=wii q gate.cross15
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a31:=woO q fine2048
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a400:=zUf q (by simpa only [q,wcc] using prices)
 have a487:=uCI1 q (by simpa only [q,wcc] using duo) rfl
 have a741:=uAf7 q (by simpa only [q,wcc] using prices)
 have a833:=jR8 q (by simpa only [q,wcc] using prices)
 have a889:=uwy q (by simpa only [q,wcc] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBl5 (z:=q) (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (20480+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (20480+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>exact (Or.inl ⟨(qiZ q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,wcc] using jp75)),⟨(qic q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,wcc] using jp75)),(qi5 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,wcc] using jp75))⟩⟩) | d =>exact (Or.inr (Or.inl ⟨(qiY q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,wcc] using jp75)),⟨(qm6 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,wcc] using jp75)),(qmO q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,wcc] using jp75))⟩⟩)) | z =>exact (Or.inr (Or.inr ⟨(qmb q J75 jf75 (by simpa only [q,wcc] using jp75)),⟨(qiG q J75 jf75 (by simpa only [q,wcc] using jp75)),(qof q J75 jf75 (by simpa only [q,wcc] using jp75))⟩⟩))) a8 a19 a31 a115 a118 a127 a204 a205 (ugS q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a346 a350 a487 a889
  ·exact uBl6 (z:=q) ⟨⟨⟨⟨⟨a19,a31⟩,⟨a8,⟨a487,a327⟩⟩⟩,⟨⟨a331,⟨a348,a127⟩⟩,⟨a130,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨a350,⟨a320,a294⟩⟩,⟨a341,⟨a302,a346⟩⟩⟩,⟨⟨a298,⟨a134,a205⟩⟩,⟨a204,⟨(ugS q bad),(ujS q gFee neg)⟩⟩⟩⟩⟩,⟨(g5psiSide q rebate.1.2),(packedMode2048 q rfl (by have eq:2*(0:ℚ)+0=0:=(by norm_num);simpa only [q,eq] using jw))⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdf (z:=q) a20 a31 a115 a118 a127 a204 a205 (uf9 q bad) (ujR q gFee pos) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdg (z:=q) a20 a31 a115 a118 a127 a130 a134 a204 a205 (uf9 q bad) (ujS q gFee neg) a294 a302 a320 a327 a341 a348 a349 a400 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdh (z:=q) a13 a31 (weX q bad) a115 a118 a127 a204 a205 (ujR q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdi (z:=q) a13 a31 (weX q bad) a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdj (z:=q) a20 a31 a115 a118 a127 a204 a205 (ugA q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a348 a400 a889
  ·exact uAdk (z:=q) a18 a20 a31 a115 a118 a127 a130 a134 a204 a205 (ugA q bad) (ujS q gFee neg) a294 a298 a302 a320 a327 a341 a348 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdl (z:=q) (wcX q gate.crossFour73) a13 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugL q bad) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdm (z:=q) (wcX q gate.crossFour73) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugL q bad) a294 a302 a320 a327 a341 a348 a349 a400 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdn (z:=q) a13 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugK77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdo (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugK77_weak q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdp (z:=q) a13 a31 a115 a118 a127 a204 a205 (ugJ77_weak q bad) (ujR q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdq (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ugJ77_weak q bad) (ujS q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBl7 (z:=q) (ug9 q b.p12) a130 a31 a8 (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (wiv q geo.tr.1) a9 a10 a19 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a346 a348 a487 a889
  ·exact uBl8 (z:=q) a20 a298 a31 a331 a8 a350 (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (20480+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (20480+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>exact (Or.inl ⟨(qiZ q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,wcc] using jp75)),⟨(qic q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,wcc] using jp75)),(qi5 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,wcc] using jp75))⟩⟩) | d =>exact (Or.inr (Or.inl ⟨(qiY q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,wcc] using jp75)),⟨(qm6 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,wcc] using jp75)),(qmO q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,wcc] using jp75))⟩⟩)) | z =>exact (Or.inr (Or.inr ⟨(qmb q J75 jf75 (by simpa only [q,wcc] using jp75)),⟨(qiG q J75 jf75 (by simpa only [q,wcc] using jp75)),(qof q J75 jf75 (by simpa only [q,wcc] using jp75))⟩⟩))) a9 a10 a19 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugC q bad) a294 a300 a302 a320 a327 a341 a346 a348 a487 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtc (z:=q) a13 a31 a127 a130 a134 a204 a205 (ujR q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a341 a348 a349 a741 a833 a889
  ·exact uAtd (z:=q) a13 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a341 a348 a349 a741 a833 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdQ (z:=q) a19 a31 a115 a118 a127 a130 a134 a204 a205 (ujR q gFee pos) (ugB q bad) a294 a302 a320 a327 a348 a350 a400 a833 a889
  ·exact uAdR (z:=q) a19 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a348 a350 a400 a833 a889
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdC (z:=q) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a18 (zTZ q (by simpa only [q,wcc] using spduo)) a20 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (wet q b.n3 badx6) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdD (z:=q) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a18 (zTZ q (by simpa only [q,wcc] using spduo)) a20 a31 a115 a118 a127 a130 a204 a205 (ujS q gFee neg) (wet q b.n3 badx6) a294 a302 a320 a331 a341 a348 a349 a400 a889
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdE (z:=q) a13 a31 a127 a130 a204 a205 (ujR q gFee pos) (ugj q badL) a294 a302 a320 (ubz q pos) a331 a337 a341 a348 a349 a741 a833 a889
  ·exact uAdF (z:=q) a13 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugj q badL) a294 a302 a320 a327 a333 a337 a341 a348 a349 a741 a833 a889
theorem uCYU {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 2048 d C S74->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a31:=woO q fine2048
 have a114:=urv q r.r2
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a204:=um5 q cut
 have a205:=unN q mn
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a655:=uAxH q duo
 have a708:=uAxd q duo
 have a833:=jR8 q prices
 have a889:=uwy q prices
 have a966:=uml q geo.tr.1
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdS (z:=q) a10 a19 a31 a115 a117 a126 a204 a205 (ujR q gFee pos) (ugD q bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a349 a350 a833
  ·exact uAdT (z:=q) a10 a19 a31 a115 a117 a125 a126 a133 a204 a205 (ujS q gFee neg) (ugD q bad) a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a833
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdU (z:=q) a19 a31 a115 a118 a127 a204 a205 (ugb q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a349 a350 a833
  ·exact uAtm (z:=q) a19 a31 a115 a118 a127 a130 a133 a204 a205 (ugb q bad) (ujS q gFee neg) a294 a298 a302 a304 a320 a327 a341 a349 a350 a833
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwI (z:=q) (qBi q duo) a348 a350 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (zUf q prices) a31 a114 a118 a122 a130 a204 a205 (uAZl q mFee pos) (ujR q gFee pos) a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a349 a655 a708 a833 a889 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBwJ (z:=q) ⟨⟨⟨⟨⟨a708,⟨a31,(uAZm q mFee neg)⟩⟩,⟨(qBi q duo),⟨a327,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a341,a302⟩⟩,⟨a346,⟨a349,a298⟩⟩⟩,⟨⟨(uiy q b.r0),⟨a205,a204⟩⟩,⟨⟨a297,(by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h])⟩,⟨a889,(ujS q gFee neg)⟩⟩⟩⟩⟩,(uhm q ⟨ht,bad⟩)⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=wef q failB
   have a31:=woO q fine2048
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a275:=ury q ri
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a655:=uAxH q duo
   have a706:=uAxb q duo
   have a708:=uAxd q duo
   have a780:=XkT q prices
   have a889:=uwy q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwK (z:=q) ⟨(wix q failB),(jOB q prices)⟩ a780 (zoc q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>exact (Or.inl ⟨(qiZ q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(qic q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(qi5 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d =>exact (Or.inr (Or.inl ⟨(qiY q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(qm6 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(qmO q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z =>exact (Or.inr (Or.inr ⟨(qmb q J75 jf75 jp75),⟨(qiG q J75 jf75 jp75),(qof q J75 jf75 jp75)⟩⟩))) a118 (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) a708 (qBi q duo) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (wjt q bad4) (ueR q b.p17) a133 (uiy q b.r0) a327 (uml q geo.tr.1) (wg9 q bad6) (whI q bad7) a17 a31 a115 a117 a125 a126 a204 a205 (uAZl q mFee pos) (ujR q gFee pos) a275 a285 a294 a295 a296 a306 a312 a320 a331 a337 a341 a348 a350 a655 a889
   ·exact uBwL (z:=q) (wix q failB) a331 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>exact (Or.inl ⟨(qiZ q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(qic q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(qi5 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d =>exact (Or.inr (Or.inl ⟨(qiY q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(qm6 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(qmO q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z =>exact (Or.inr (Or.inr ⟨(qmb q J75 jf75 jp75),⟨(qiG q J75 jf75 jp75),(qof q J75 jf75 jp75)⟩⟩))) (qBi q duo) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (wg9 q bad6) a31 (uf5 q r.tn) a350 (jOB q prices) (zKg q band) (wjt q bad4) a17 a115 a117 a118 a125 a126 a133 a204 a205 (uAZm q mFee neg) (ujS q gFee neg) a285 a294 a295 a296 a306 a312 a320 a327 a337 a341 a348 a349 a706 a708 a780 a889
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a10:=wei q gate.crossFour68
   have a17:=wef q failB
   have a31:=woO q fine2048
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a488:=uCI2 q duo
   have a706:=uAxb q duo
   have a889:=uwy q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwM (z:=q) (ue8 q r.r3) (uen q r.r4) (ueI q band.xx) (ug5 q rfl) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (jOB q prices) (uCI1 q duo rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a10 a17 a31 a115 a118 a125 a127 a204 a205 (uAZl q mFee pos) (ujR q gFee pos) (ugM q bad) a285 a294 a301 a302 a303 a312 a320 (ubz q pos) a331 a341 a348 a350 a488 a706 a889
   ·exact uBwN (z:=q) (ue8 q r.r3) (uen q r.r4) (ufd q r.ha) (ufe q r.sn) (ueI q band.xx) (ug5 q rfl) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (jOB q prices) (uCI1 q duo rfl) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a10 a17 a31 a115 a118 a125 a130 a133 a204 a205 (uAZm q mFee neg) (ujS q gFee neg) (ugM q bad) a285 a294 a301 a302 a303 a312 a320 a327 a331 a341 a348 a350 a488 a706 a889
theorem uDfi {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 2048 d C S74->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a31:=woO q fine2048
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a400:=zUf q (by simpa only [q,wcc] using prices)
 have a444:=xPX q (by simpa only [q,wcc] using duo)
 have a741:=uAf7 q (by simpa only [q,wcc] using prices)
 have a833:=jR8 q (by simpa only [q,wcc] using prices)
 have a889:=uwy q (by simpa only [q,wcc] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmA (z:=q) a337 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zEa q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zEa q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr (qCR q J75 jf75 (by simpa only [q,wcc] using jp75)))) a19 a31 a115 a118 a127 a204 a205 (ugS q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a350 a444 a889
  ·exact uBmB (z:=q) ⟨⟨a348,a300⟩,(zoc q band)⟩ a337 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zEa q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zEa q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr (qCR q J75 jf75 (by simpa only [q,wcc] using jp75)))) a19 a31 a115 a118 a127 a130 a134 a204 a205 (ugS q bad) (ujS q gFee neg) a294 a298 a302 a320 a327 a341 a350 a444 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdf (z:=q) a20 a31 a115 a118 a127 a204 a205 (uf9 q bad) (ujR q gFee pos) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdg (z:=q) a20 a31 a115 a118 a127 a130 a134 a204 a205 (uf9 q bad) (ujS q gFee neg) a294 a302 a320 a327 a341 a348 a349 a400 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdh (z:=q) a13 a31 (weX q bad) a115 a118 a127 a204 a205 (ujR q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdi (z:=q) a13 a31 (weX q bad) a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdj (z:=q) a20 a31 a115 a118 a127 a204 a205 (ugA q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a348 a400 a889
  ·exact uAdk (z:=q) a18 a20 a31 a115 a118 a127 a130 a134 a204 a205 (ugA q bad) (ujS q gFee neg) a294 a298 a302 a320 a327 a341 a348 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdl (z:=q) (wcX q gate.crossFour73) a13 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugL q bad) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdm (z:=q) (wcX q gate.crossFour73) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugL q bad) a294 a302 a320 a327 a341 a348 a349 a400 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdn (z:=q) a13 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugK77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdo (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugK77_weak q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdp (z:=q) a13 a31 a115 a118 a127 a204 a205 (ugJ77_weak q bad) (ujR q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdq (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ugJ77_weak q bad) (ujS q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmC (z:=q) a337 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zEa q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zEa q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr (qCR q J75 jf75 (by simpa only [q,wcc] using jp75)))) a19 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugC q bad) a294 a298 a302 a320 (ubz q pos) a331 a341 a348 a444 a889
  ·exact uBmD (z:=q) a130 a140 a333 a337 a350 a349 (zrP q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (wl1 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (wiv q geo.tr.1) (wio q geo.tr.2) (Ve6 q band) (zoc q band) (by have h76:=rebate.1.1;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (86016+(4*q.sr+((-21)*q.x15+((-42)*q.x18+84*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (86016+(4*q.sr+((-24)*q.x10+(48*q.x14+(27*q.x15+(48*q.x17+((-90)*q.x18+84*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zEa q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zEa q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr (qCR q J75 jf75 (by simpa only [q,wcc] using jp75)))) a19 a31 a115 a118 a127 a134 a204 a205 (ujS q gFee neg) (ugC q bad) a294 a298 a302 a320 a327 a331 a341 a348 a444 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmE (z:=q) a13 a127 a130 a134 a204 a205 (ujR q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a341 a348 a349 a444 a741 a833 a889
  ·exact uBmF (z:=q) a13 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a341 a348 a349 a444 a741 a833 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdQ (z:=q) a19 a31 a115 a118 a127 a130 a134 a204 a205 (ujR q gFee pos) (ugB q bad) a294 a302 a320 a327 a348 a350 a400 a833 a889
  ·exact uAdR (z:=q) a19 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a348 a350 a400 a833 a889
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdC (z:=q) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a18 (zTZ q (by simpa only [q,wcc] using spduo)) a20 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (wet q b.n3 badx6) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdD (z:=q) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a18 (zTZ q (by simpa only [q,wcc] using spduo)) a20 a31 a115 a118 a127 a130 a204 a205 (ujS q gFee neg) (wet q b.n3 badx6) a294 a302 a320 a331 a341 a348 a349 a400 a889
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdE (z:=q) a13 a31 a127 a130 a204 a205 (ujR q gFee pos) (ugj q badL) a294 a302 a320 (ubz q pos) a331 a337 a341 a348 a349 a741 a833 a889
  ·exact uAdF (z:=q) a13 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugj q badL) a294 a302 a320 a327 a333 a337 a341 a348 a349 a741 a833 a889
theorem uCYV {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 2048 d C S74->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a31:=woO q fine2048
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a204:=um5 q cut
 have a205:=unN q mn
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a776:=uAx4 q duo
 have a833:=jR8 q prices
 have a889:=uwy q prices
 have a891:=uAgb q duo
 have a966:=uml q geo.tr.1
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdS (z:=q) a10 a19 a31 a115 a117 a126 a204 a205 (ujR q gFee pos) (ugD q bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a349 a350 a833
  ·exact uAdT (z:=q) a10 a19 a31 a115 a117 a125 a126 a133 a204 a205 (ujS q gFee neg) (ugD q bad) a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a833
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdU (z:=q) a19 a31 a115 a118 a127 a204 a205 (ugb q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a349 a350 a833
  ·exact uBwO (z:=q) a19 a31 a115 a118 a127 a130 a133 a204 a205 (ugb q bad) (ujS q gFee neg) a294 a297 a298 a304 a320 a327 a341 a346 a349 a350 a833
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwP (z:=q) a19 a31 a122 a127 a130 a204 a205 (ujR q gFee pos) a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a349 a776 a889 a891 a966 (u18 q ⟨ht,bad⟩)
  ·exact uBwQ (z:=q) a19 a31 a115 a118 a127 a130 a133 a204 a205 (ujS q gFee neg) a294 a298 a302 a304 a320 a327 a337 a341 a349 a776 a889 a891 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=wef q failB
   have a31:=woO q fine2048
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a349:=ueh q b.n1
   have a776:=uAx4 q duo
   have a889:=uwy q prices
   have a891:=uAgb q duo
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwR (z:=q) (wiC q bad3) (wg9 q bad6) (whI q bad7) a17 a31 a115 a117 a118 a126 a204 a205 (ujR q gFee pos) a285 a294 a295 a296 a306 a312 a320 a337 a341 a349 a776 a889 a891
   ·exact uBwS (z:=q) (wjt q bad4) (whI q bad7) a17 a31 a115 a117 a125 a126 a133 a204 a205 (ujS q gFee neg) a285 a294 a295 a296 a305 a306 a312 a313 a320 a327 a337 a341 a349 a776 a889 a891
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a43:=wkr q fit.area
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a444:=xPX q duo
   have a889:=uwy q prices
   have a891:=uAgb q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwT (z:=q) a17 a19 a43 a115 a118 a125 a126 a204 a205 (ujR q gFee pos) (ugM q bad) a285 a294 a299 a302 a303 a312 a320 (ubz q pos) a331 a337 a341 a348 a444 a889 a891
   ·exact uBwU (z:=q) a17 a19 a43 a115 a118 a125 a130 a133 a204 a205 (ujS q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a312 a320 a327 a331 a337 a341 a348 a444 a889 a891
theorem uDfj {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 256 d C S74->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 256 d C->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a29:=wm1 q fine256
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a160:=um2 q cut
 have a161:=upi q mn
 have a195:=VOS q mFee
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a387:=xWo q (by simpa only [q,wcc] using prices)
 have a549:=uAwn q (by simpa only [q,wcc] using duo)
 have a553:=uAfn q (by simpa only [q,wcc] using duo)
 have a556:=uAwp q (by simpa only [q,wcc] using duo)
 have a704:=uAxZ q (by simpa only [q,wcc] using duo)
 have a738:=VHU q (by simpa only [q,wcc] using prices)
 have a798:=zo3 q (by simpa only [q,wcc] using prices)
 have a831:=qRY q (by simpa only [q,wcc] using prices)
 have a886:=XlU q (by simpa only [q,wcc] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmG (z:=q) a348 (by change (-1)*q.dt<=0;norm_num[q]) a19 a29 a115 a118 a127 a130 a160 a161 a195 (ujL q gFee pos) (ugS q bad) a294 a302 a307 a320 a331 a337 a350 a387 a553 a798
  ·exact uBmH (z:=q) a134 a327 a348 (by change (-1)*q.dt<=0;norm_num[q]) a19 a29 a115 a118 a127 a130 a160 a161 a195 (ujM q gFee neg) (ugS q bad) a294 a302 a307 a320 a331 a337 a350 a387 a553 a798
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmI (z:=q) a130 (zeQ q (by simpa only [q,wcc] using prices)) (by change (-1)*q.dt<=0;norm_num[q]) (zj0 q (by simpa only [q,wcc] using duo)) a337 (zjM q (by simpa only [q,wcc] using prices)) a798 (wfk q gate.short63) a29 (xza q (by simpa only [q,wcc] using prices)) (zIs q band) a20 a115 a118 a127 a160 a161 a195 (ujL q gFee pos) (uf9 q bad) a294 a300 a302 a320 (ubz q pos) a331 a348 a349 a549 a556
  ·exact uBmJ (z:=q) (zeQ q (by simpa only [q,wcc] using prices)) (by change (-1)*q.dt<=0;norm_num[q]) (zj0 q (by simpa only [q,wcc] using duo)) a337 (zjM q (by simpa only [q,wcc] using prices)) a798 a29 (xza q (by simpa only [q,wcc] using prices)) (zIs q band) a20 a115 a118 a127 a130 a160 a195 (ujM q gFee neg) (uf9 q bad) a293 a294 a300 a302 a320 a331 a348 a349 a549 a556
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmL (z:=q) a349 (zDV q (by simpa only [q,wcc] using duo)) a307 a798 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 (weX q bad) a115 a118 a127 a160 a161 a195 (ujL q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a553 a738
  ·exact uBmM (z:=q) a349 (xfo q (by simpa only [q,wcc] using duo)) (zDV q (by simpa only [q,wcc] using duo)) a307 a798 a13 (weX q bad) a115 a118 a127 a130 a134 a160 a161 a195 (ujM q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a553 a738
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmN (z:=q) ⟨⟨⟨a29,⟨(zJM q (by simpa only [q,wcc] using prices)),(zVi q (by simpa only [q,wcc] using duo))⟩⟩,⟨a130,⟨(zeQ q (by simpa only [q,wcc] using prices)),(zjM q (by simpa only [q,wcc] using prices))⟩⟩⟩,(zIs q band)⟩ (zj0 q (by simpa only [q,wcc] using duo)) a348 (by change (-1)*q.dt<=0;norm_num[q]) a20 a115 a118 a127 a160 a161 a195 (ujL q gFee pos) (ugA q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a549 a553 a556 a798
  ·exact uBmO (z:=q) ⟨⟨⟨a29,⟨(zJM q (by simpa only [q,wcc] using prices)),(zVi q (by simpa only [q,wcc] using duo))⟩⟩,⟨⟨a327,a134⟩,⟨(zeQ q (by simpa only [q,wcc] using prices)),(zjM q (by simpa only [q,wcc] using prices))⟩⟩⟩,(zIs q band)⟩ (zj0 q (by simpa only [q,wcc] using duo)) a161 (by change (-1)*q.dt<=0;norm_num[q]) a20 a115 a118 a127 a130 a160 a195 (ujM q gFee neg) (ugA q bad) a294 a300 a302 a307 a320 a331 a337 a348 a549 a553 a556 a798
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmP (z:=q) ⟨⟨⟨a29,(zVi q (by simpa only [q,wcc] using duo))⟩,⟨(g5ofgzerodtrev q rfl),⟨(zeQ q (by simpa only [q,wcc] using prices)),(zjM q (by simpa only [q,wcc] using prices))⟩⟩⟩,(zIs q band)⟩ (qCa q (by simpa only [q,wcc] using duo)) (zj0 q (by simpa only [q,wcc] using duo)) (wdJ q gate.cross3) (uoP q b.r1) a307 a327 a333 a798 (wcX q gate.crossFour73) a13 a115 a118 a127 a130 a160 a161 a195 (ujL q gFee pos) (ugL q bad) a294 a300 a302 a320 a331 a337 a348 a549 a553 a556
  ·exact uBmQ (z:=q) ⟨⟨⟨a29,⟨(zVi q (by simpa only [q,wcc] using duo)),(g5ofgzerodtrev q rfl)⟩⟩,⟨a161,⟨(zeQ q (by simpa only [q,wcc] using prices)),(zjM q (by simpa only [q,wcc] using prices))⟩⟩⟩,(zIs q band)⟩ (qCa q (by simpa only [q,wcc] using duo)) (zj0 q (by simpa only [q,wcc] using duo)) (wdJ q gate.cross3) (uoP q b.r1) a307 a327 a333 a798 (wcX q gate.crossFour73) a13 a115 a118 a127 a130 a160 a195 (ujM q gFee neg) (ugL q bad) a293 a294 a300 a302 a320 a331 a337 a348 a549 a553 a556
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmR (z:=q) ⟨⟨⟨⟨⟨a13,⟨a29,a331⟩⟩,⟨a348,⟨a127,a115⟩⟩⟩,⟨⟨a118,⟨a350,a337⟩⟩,⟨⟨a320,a294⟩,⟨a302,(ubz q pos)⟩⟩⟩⟩,⟨⟨⟨a300,⟨a349,(g5ofgzerodtrev q rfl)⟩⟩,⟨a160,⟨a161,(ugK77_weak q bad)⟩⟩⟩,⟨⟨a798,⟨(ujL q gFee pos),(xfo q (by simpa only [q,wcc] using duo))⟩⟩,⟨⟨(qCa q (by simpa only [q,wcc] using duo)),(zDV q (by simpa only [q,wcc] using duo))⟩,⟨a195,a738⟩⟩⟩⟩⟩,(zIs q band)⟩
  ·let wG1027:=(g5NeedG1027_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77)
   exact uBmS (z:=q) ⟨⟨⟨⟨⟨a29,⟨wG1027.1.1,wG1027.1.2⟩⟩,⟨⟨wG1027.2.1,wG1027.2.2⟩,⟨a327,a348⟩⟩⟩,⟨⟨⟨a127,a130⟩,⟨a115,a118⟩⟩,⟨⟨a350,a337⟩,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨a302,⟨a300,a349⟩⟩,⟨⟨(g5ofgzerodtrev q rfl),a134⟩,⟨a160,a161⟩⟩⟩,⟨⟨⟨(ugK77_weak q bad),a798⟩,⟨(ujM q gFee neg),(xfo q (by simpa only [q,wcc] using duo))⟩⟩,⟨⟨(qCa q (by simpa only [q,wcc] using duo)),(zDV q (by simpa only [q,wcc] using duo))⟩,⟨a195,a738⟩⟩⟩⟩⟩,(g5bandg5D199 q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmT (z:=q) a29 (zDV q (by simpa only [q,wcc] using duo)) (wdJ q gate.cross3) a307 a798 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 a115 a118 a127 a160 a161 a195 (ujL q gFee pos) (ugJ77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a553 a738
  ·exact uBmU (z:=q) a29 a293 (zDV q (by simpa only [q,wcc] using duo)) (wdJ q gate.cross3) a307 a798 a13 a115 a118 a127 a130 a134 a160 a161 a195 (ujM q gFee neg) (ugJ77_weak q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a553 a738
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmW (z:=q) a130 a29 (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (zj0 q (by simpa only [q,wcc] using duo)) (zJM q (by simpa only [q,wcc] using prices)) (zeQ q (by simpa only [q,wcc] using prices)) a293 (zjM q (by simpa only [q,wcc] using prices)) (ug9 q b.p12) (uoP q b.r1) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (wl1 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (wiv q geo.tr.1) (wio q geo.tr.2) (zIs q band) (zTy q band) a307 a798 (by change (-1)*q.dt<=0;norm_num[q]) a20 a115 a118 a127 a160 a161 a195 (ujL q gFee pos) (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a348 a549 a553 a556
  ·exact uBmX (z:=q) (zeQ q (by simpa only [q,wcc] using prices)) (VtB q (by simpa only [q,wcc] using duo)) a29 (zIs q band) a134 a161 a307 a327 a798 (by change (-1)*q.dt<=0;norm_num[q]) a20 a115 a118 a127 a130 a160 a195 (ujM q gFee neg) (ugC q bad) a293 a294 a300 a302 a320 a331 a337 a348 a549 a553 a556
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmY (z:=q) a738 (zDV q (by simpa only [q,wcc] using duo)) a556 (zVi q (by simpa only [q,wcc] using duo)) a13 a29 a127 a130 a134 a160 a161 a195 (ujL q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a348 a350 a549 a553 a798 a831
  ·exact uBmZ (z:=q) a738 (zDV q (by simpa only [q,wcc] using duo)) a556 (zVi q (by simpa only [q,wcc] using duo)) a13 a29 a127 a130 a134 a140 a160 a161 a195 (ujM q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a348 a350 a549 a553 a798 a831
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtv (z:=q) a115 a118 a350 a19 a29 a127 a130 a134 a160 a161 a195 (ujL q gFee pos) (ugB q bad) a294 a302 a320 (ubz q pos) a327 a337 a348 a704 a798 a831 a886
  ·exact uBtw (z:=q) a350 a19 a29 a127 a130 a134 a140 a160 a161 a195 (ujM q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a337 a348 a704 a798 a831 a886
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBma (z:=q) a130 (wfk q gate.short63) a29 a337 (wg1 q gate.crossPlus73) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (by change (-1)*q.dt<=0;norm_num[q]) (zVi q (by simpa only [q,wcc] using duo)) (zST q (by simpa only [q,wcc] using spduo)) a20 a115 a118 a127 a160 a161 a195 (ujL q gFee pos) (wet q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a348 a349 a549 a556
  ·exact uBmb (z:=q) (wfk q gate.short63) a29 a337 (wg1 q gate.crossPlus73) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (by change (-1)*q.dt<=0;norm_num[q]) (zVi q (by simpa only [q,wcc] using duo)) (zST q (by simpa only [q,wcc] using spduo)) a20 a115 a118 a127 a130 a160 a195 (ujM q gFee neg) (wet q b.n3 badx6) a293 a294 a300 a302 a320 a331 a348 a349 a549 a556
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmc (z:=q) a307 a331 a13 a29 a127 a130 a134 a160 a161 a195 (ujL q gFee pos) (ugj q badL) a294 a300 a302 a320 (ubz q pos) a327 a337 a348 a350 a549 a553 a798
  ·exact uBmd (z:=q) a307 a13 a29 a127 a130 a134 a140 a160 a161 a195 (ujM q gFee neg) (ugj q badL) a294 a300 a302 a320 a327 a333 a337 a348 a350 a549 a553 a798
theorem uCYW {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 256 d C S74->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 256 d C->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a29:=wm1 q fine256
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a160:=um2 q cut
 have a161:=upi q mn
 have a195:=VOS q mFee
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a549:=uAwn q duo
 have a553:=uAfn q duo
 have a556:=uAwp q duo
 have a634:=uAw9 q duo
 have a664:=uAxL q duo
 have a666:=uAxM q duo
 have a734:=uAxj q duo
 have a798:=zo3 q prices
 have a813:=uAyL q duo
 have a831:=qRY q prices
 have a963:=uAzM q duo
 have a973:=jwR q band
 have a997:=jXG q geo.tr.2
 have a1049:=uCFA q geo.tr.1
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwV (z:=q) (wcX q gate.crossFour73) a337 (zjM q prices) (zeQ q prices) a195 (zj0 q duo) a973 a10 a19 a29 a115 a117 a126 a160 a161 (ujL q gFee pos) (ugD q bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a348 a349 a350 a831
  ·exact uBwW (z:=q) (wcX q gate.crossFour73) a337 (zjM q prices) (zeQ q prices) a195 (zj0 q duo) a973 a10 a19 a29 a115 a117 a125 a126 a133 a160 a161 (ujM q gFee neg) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a831
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwX (z:=q) a19 a115 a118 a127 a130 a160 a161 (ujL q gFee pos) (ugb q bad) a294 a297 a298 a307 a320 a331 a337 a346 a349 a350 a798
  ·exact uBwY (z:=q) a19 a115 a118 a127 a130 a133 a160 a161 (ujM q gFee neg) (ugb q bad) a294 a298 a302 a304 a307 a320 a327 a337 a349 a350 a798
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwZ (z:=q) ⟨⟨⟨⟨⟨a19,⟨a29,a963⟩⟩,⟨⟨(qAh q duo),a307⟩,⟨a331,a127⟩⟩⟩,⟨⟨a130,⟨a115,a118⟩⟩,⟨⟨a350,a337⟩,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨(ubz q pos),⟨a346,a349⟩⟩,⟨⟨a298,a160⟩,⟨a122,a161⟩⟩⟩,⟨⟨a330,⟨a332,a297⟩⟩,⟨⟨a798,(ujL q gFee pos)⟩,⟨(xza q prices),a195⟩⟩⟩⟩⟩,⟨(uhm q ⟨ht,bad⟩),a1049⟩⟩
  ·exact uBwa (z:=q) ⟨⟨⟨⟨⟨a19,⟨a29,a963⟩⟩,⟨(qAh q duo),⟨a307,a331⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨a346,⟨a349,a298⟩⟩⟩,⟨⟨a293,⟨a160,a297⟩⟩,⟨⟨a798,(ujM q gFee neg)⟩,⟨(xza q prices),a195⟩⟩⟩⟩⟩,(uhm q ⟨ht,bad⟩)⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=wef q failB
   have a29:=wm1 q fine256
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a160:=um2 q cut
   have a195:=VOS q mFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a634:=uAw9 q duo
   have a664:=uAxL q duo
   have a666:=uAxM q duo
   have a704:=uAxZ q duo
   have a734:=uAxj q duo
   have a813:=uAyL q duo
   have a903:=uAyv q duo
   have a963:=uAzM q duo
   have a973:=jwR q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwb (z:=q) (zj0 q duo) (uCFA q geo.tr.1) (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) (zjM q prices) (qAh q duo) (ueE q r.r6) (upi q (by have v75:=band.mn;norm_num at v75;exact v75)) (udY q b.p16) (by change (232783872+((-208)*q.x10+((-228)*q.x14+((-253)*q.x15+((-380)*q.x17+(132*q.x18+((-6)*q.x19+((-1040)*q.x4+((-1040)*q.x5+1040*q.x6)))))))))<=0;dsimp only [q];have r75:=ri;unfold ufj qDegree uDegree yDegree at r75;linarith only [r75]) (zVi q duo) (zo3 q prices) (ufd q r.ha) (ufe q r.sn) (uCFA q geo.tr.1) (wiC q bad3) (wjt q bad4) (wg9 q bad6) (whI q bad7) a17 a29 a115 a117 a118 a125 a126 a160 a195 (ujL q gFee pos) a285 a293 a294 a295 a296 a303 a306 a312 a320 a331 a337 a341 a348 a349 a350 a634 a666 a704 a734 a813 a903 a963 a973
   ·exact uBwc (z:=q) ⟨⟨(wiC q bad3),a963⟩,⟨a312,⟨(wix q failB),(wth q bad8)⟩⟩⟩ a126 a29 (uf5 q r.tn) (ueb q band.cap) (wg9 q bad6) (whI q bad7) (qAh q duo) (wjt q bad4) a17 a115 a117 a118 a125 a160 a195 (ujM q gFee neg) a285 a293 a294 a295 a296 a306 a311 a320 (u6I q neg) a331 a337 a341 a348 a349 a350 a664 a666
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a19:=wdN q gate.short41b
   have a29:=wm1 q fine256
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a161:=upi q mn
   have a195:=VOS q mFee
   have a294:=udW q r.dn
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a553:=uAfn q duo
   have a798:=zo3 q prices
   have a903:=uAyv q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwd (z:=q) (ue8 q r.r3) (uen q r.r4) a133 (uft q boost0) (ujr q hoff) (ufd q r.ha) (ufe q r.sn) a327 (ug5 q rfl) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (wef q failB) a19 a29 a115 a118 a125 a127 a130 a160 a161 a195 (ujL q gFee pos) (ugM q bad) a294 a302 a306 a307 a320 a331 a337 a348 a350 a553 a798 a903
   ·exact uBwe (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (uf5 q r.tn) (ufd q r.ha) (ufe q r.sn) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (wef q failB) a19 a29 a115 a118 a125 a130 a133 a160 a161 a195 (ujM q gFee neg) (ugM q bad) a294 a302 a306 a307 a320 a327 a331 a337 a348 a350 a553 a798 a903
end ProximityPrize.SubmissionBinaryLower.ucl
