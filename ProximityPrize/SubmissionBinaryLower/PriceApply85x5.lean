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
private theorem packed128E (z:wb9) (J:ℚ) (b:J+512<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19)))
 (pay : ∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E->0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J) :
 (holds (coords z) gratequBQ128/\(holds (coords z) grateuDEHQ128/\holds (coords z) grateuDEGQ128)):=by
 have quBRow:holds (coords z) gratequBQ128:=by
  have h:=xlR {z with JB:=J} pay
  dsimp only [xFp,xHk,gratequBQ128,holds,coords,qval,coord] at h ⊢
  linear_combination h+844448*b
 have uDEHRow:holds (coords z) grateuDEHQ128:=by
  have h:=uCKp {z with JB:=J} pay
  dsimp only [F665,R665,grateuDEHQ128,holds,coords,qval,coord] at h ⊢
  linear_combination h+2291464*b
 have uDEGRow:holds (coords z) grateuDEGQ128:=by
  have h:=uCKx {z with JB:=J} pay
  dsimp only [F677,R677,grateuDEGQ128,holds,coords,qval,coord] at h ⊢
  linear_combination h+2592022*b
 exact ⟨quBRow,⟨uDEHRow,uDEGRow⟩⟩
private theorem packed128D (z:wb9) (J:ℚ) (b:J+256<=(2*(z.x18-z.x19)+(z.x15-2*z.x19)))
 (pay : ∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E->0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J) :
 (holds (coords z) grateuDD6Q128/\(holds (coords z) grateuDD4Q128/\holds (coords z) grateuDD5Q128)):=by
 have uDD6Row:holds (coords z) grateuDD6Q128:=by
  have h:=uCKo {z with JB:=J} pay
  dsimp only [F663,R663,grateuDD6Q128,holds,coords,qval,coord] at h ⊢
  linear_combination h+24128*b
 have uDD4Row:holds (coords z) grateuDD4Q128:=by
  have h:=uCK4 {z with JB:=J} pay
  dsimp only [F687,R687,grateuDD4Q128,holds,coords,qval,coord] at h ⊢
  linear_combination h+7266*b
 have uDD5Row:holds (coords z) grateuDD5Q128:=by
  have h:=uCKm {z with JB:=J} pay
  dsimp only [F654,R654,grateuDD5Q128,holds,coords,qval,coord] at h ⊢
  linear_combination h+1452*b
 exact ⟨uDD6Row,⟨uDD4Row,uDD5Row⟩⟩
private theorem packedMode128 (z:wb9)
 (jet:u1Y 128 .psi z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14
  ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
  (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr z.mix z.back) :
 seen (coords z) g5D127:=by
 obtain ⟨mode,J,⟨jf,⟨d,minD,_,_,je,jd,_⟩,_⟩,pay⟩:=jet
 norm_num at minD
 cases mode with
 | e =>
  have b:J+512<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19)):=by linear_combination je rfl+2*minD
  have rowsE:=packed128E z J b pay
  exact Or.inl ⟨⟨⟨xgL z J b pay,xd4 z J b pay⟩,⟨xOc z J b pay,rowsE.1⟩⟩,⟨⟨xa9 z J b pay,qYv z J b pay⟩,⟨rowsE.2.1,rowsE.2.2⟩⟩⟩
 | d =>
  have b:J+256<=(2*(z.x18-z.x19)+(z.x15-2*z.x19)):=by linear_combination jd rfl+minD
  have rowsD:=packed128D z J b pay
  exact Or.inr (Or.inl ⟨⟨⟨xog z J b pay,xjG z J b pay⟩,⟨xh0 z J b pay,qX7 {z with JB:=J} pay⟩⟩,⟨⟨qYP {z with JB:=J} pay,rowsD.1⟩,⟨rowsD.2.1,rowsD.2.2⟩⟩⟩)
 | z =>
  have b:J<=0:=jf
  exact Or.inr (Or.inr ⟨xdX z J b pay,xVK z J b pay⟩)
end
theorem uDfa {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 128 d C S74->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 128 d C->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a28:=wmW q fine128
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a178:=VME q mFee
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a371:=xe3 q (by simpa only [q,wcc] using duo)
 have a372:=xof q (by simpa only [q,wcc] using duo)
 have a386:=xm2 q (by simpa only [q,wcc] using prices)
 have a584:=uCKB q (by simpa only [q,wcc] using spduo)
 have a737:=uAf5 q (by simpa only [q,wcc] using prices)
 have a868:=FcO q (by simpa only [q,wcc] using prices)
 have a897:=uAge q (by simpa only [q,wcc] using duo)
 have a997:=jXG q geo.tr.2
 have a1001:=uqG q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1116:=uAvg q band
 have a1117:=uCFu q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5M (z:=q) a19 a28 a115 a118 a127 a130 a151 a152 a178 (ui4 q gFee pos) (ugS q bad) a294 a302 a307 a320 a331 a337 a348 a350 a386 a897
  ·exact uB5N (z:=q) a19 a28 a115 a118 a127 a130 a151 a178 (ui5 q gFee neg) (ugS q bad) a293 a294 a302 a307 a320 a331 a337 a348 a350 a386 a897
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5O (z:=q) a20 a115 a118 a122 a127 a129 a130 a134 a139 a151 a152 a178 (ui4 q gFee pos) (uf9 q bad) a294 a298 a302 a320 (ubz q pos) a327 a330 a337 a348 a349 a371 a372 a1116 a1001 a1011
  ·exact uB5P (z:=q) a18 a331 (zJU q band) a20 a115 a118 a122 a127 a129 a130 a134 a139 a151 a152 a178 (ui5 q gFee neg) (uf9 q bad) a293 a294 a298 a302 a320 a327 a332 a337 a341 a348 a349 a371 a372 a1116 a1117 a997
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5Q (z:=q) ⟨⟨⟨⟨⟨a13,⟨a28,(weX q bad)⟩⟩,⟨(xRL q (by simpa only [q,wcc] using duo)),⟨a327,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨⟨(ubz q pos),a300⟩,⟨a298,a134⟩⟩⟩,⟨⟨a151,⟨a152,(ui4 q gFee pos)⟩⟩,⟨⟨a897,a178⟩,⟨a737,a371⟩⟩⟩⟩⟩,(zeF q band)⟩
  ·exact uB5R (z:=q) ⟨⟨⟨⟨⟨a13,⟨a28,(weX q bad)⟩⟩,⟨(xRL q (by simpa only [q,wcc] using duo)),⟨a327,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a341,a302⟩⟩,⟨⟨a300,a349⟩,⟨a293,a134⟩⟩⟩,⟨⟨a151,⟨a152,(ui5 q gFee neg)⟩⟩,⟨⟨a897,a178⟩,⟨a737,a371⟩⟩⟩⟩⟩,(zeF q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5S (z:=q) ⟨⟨⟨(wg1 q gate.crossPlus73),a122⟩,⟨a330,⟨a332,(g5ofgplain_hz q b.hz)⟩⟩⟩,(wiv q geo.tr.1)⟩ a293 a130 a20 a28 (wqu q band) a18 a115 a118 a127 a151 a152 a178 (ui4 q gFee pos) (ugA q bad) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a348 a371 a372 a897
  ·exact uB5T (z:=q) ⟨⟨⟨⟨⟨a18,⟨a20,a28⟩⟩,⟨(wg1 q gate.crossPlus73),⟨a331,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a341,a302⟩⟩,⟨a298,⟨a293,a151⟩⟩⟩,⟨⟨(ugA q bad),⟨(ui5 q gFee neg),(xWA q (by simpa only [q,wcc] using duo))⟩⟩,⟨⟨a372,a897⟩,⟨a178,a371⟩⟩⟩⟩⟩,(zeF q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5U (z:=q) (wdJ q gate.cross3) a293 a341 a1116 (wcX q gate.crossFour73) a13 a115 a118 a127 a130 a151 a152 a178 (ui4 q gFee pos) (ugL q bad) a294 a298 a302 a307 a320 a331 a337 a348 a349 a371 a372
  ·exact uB5V (z:=q) (wdJ q gate.cross3) a341 a1116 (wcX q gate.crossFour73) a13 a115 a118 a127 a130 a151 a178 (ui5 q gFee neg) (ugL q bad) a293 a294 a298 a302 a307 a320 a331 a337 a348 a349 a371 a372
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5W (z:=q) ⟨⟨⟨⟨⟨⟨a13,⟨a28,(xRL q (by simpa only [q,wcc] using duo))⟩⟩,⟨a331,⟨a348,a127⟩⟩⟩,⟨⟨a130,⟨a118,a350⟩⟩,⟨a337,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨a302,⟨(ubz q pos),a300⟩⟩,⟨a298,⟨a151,a152⟩⟩⟩,⟨⟨a330,⟨(ugK77_weak q bad),(ui4 q gFee pos)⟩⟩,⟨⟨a897,a178⟩,⟨a737,a371⟩⟩⟩⟩⟩,(zeF q band)⟩,⟨(wiv q geo.tr.1),⟨(g5geog5D128 q geo.tr.2),(g5bandg5D205 q band)⟩⟩⟩
  ·exact uB5X (z:=q) ⟨⟨⟨⟨⟨⟨⟨a13,a28⟩,⟨(xRL q (by simpa only [q,wcc] using duo)),a327⟩⟩,⟨⟨a348,a127⟩,⟨a130,a115⟩⟩⟩,⟨⟨⟨a118,a350⟩,⟨a337,a320⟩⟩,⟨⟨a294,a341⟩,⟨a302,a300⟩⟩⟩⟩,⟨⟨⟨⟨a349,a298⟩,⟨a293,a134⟩⟩,⟨⟨a151,a140⟩,⟨a333,a122⟩⟩⟩,⟨⟨⟨a152,a332⟩,⟨(ugK77_weak q bad),(ui5 q gFee neg)⟩⟩,⟨⟨a129,a897⟩,⟨a178,⟨a737,a371⟩⟩⟩⟩⟩⟩,(zeF q band)⟩,⟨(wiv q geo.tr.1),⟨(g5geog5D128 q geo.tr.2),(g5bandg5D205 q band)⟩⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5Y (z:=q) ⟨⟨(xRL q (by simpa only [q,wcc] using duo)),a327⟩,⟨a293,a134⟩⟩ (wdJ q gate.cross3) a130 a298 a28 a341 a1116 (g5EvenOk q gate.crossEven75) a13 a115 a118 a127 a151 a152 a178 (ui4 q gFee pos) (ugJ77_weak q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a348 a350 a371 a737 a897
  ·exact uB5Z (z:=q) ⟨⟨⟨⟨⟨a13,⟨a28,(xRL q (by simpa only [q,wcc] using duo))⟩⟩,⟨a327,⟨a348,a127⟩⟩⟩,⟨⟨a130,⟨a115,a118⟩⟩,⟨⟨a350,a337⟩,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨a341,⟨a302,a300⟩⟩,⟨⟨a298,a293⟩,⟨a134,a151⟩⟩⟩,⟨⟨a152,⟨(ugJ77_weak q bad),(ui5 q gFee neg)⟩⟩,⟨⟨a897,a178⟩,⟨a737,a371⟩⟩⟩⟩⟩,(zeF q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5a (z:=q) a130 (wg1 q gate.crossPlus73) a371 (xWA q (by simpa only [q,wcc] using duo)) a293 a28 (zeF q band) a20 a115 a118 a127 a151 a152 a178 (ui4 q gFee pos) (ugC q bad) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a348 a897
  ·exact uB5b (z:=q) (wg1 q gate.crossPlus73) a371 (xWA q (by simpa only [q,wcc] using duo)) a341 a28 (zeF q band) a20 a115 a118 a127 a130 a151 a178 (ui5 q gFee neg) (ugC q bad) a293 a294 a298 a302 a307 a320 a331 a337 a348 a897
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5c (z:=q) a13 a127 a130 a134 a151 a152 a178 (ui4 q gFee pos) (ugE q bad) a294 a302 a307 a320 (ubz q pos) a327 a337 a348 a350 a372 a737 a868 a897
  ·exact uB5d (z:=q) a13 a127 a130 a134 a140 a151 a152 a178 (ui5 q gFee neg) (ugE q bad) a294 a302 a307 a320 a327 a333 a337 a348 a350 a372 a737 a868 a897
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBth (z:=q) a19 a115 a118 a127 a130 a134 a151 a152 a178 (ui4 q gFee pos) (ugB q bad) a294 a298 a302 a320 a327 a337 a348 a349 a350 a372
  ·exact uBti (z:=q) a19 a127 a130 a134 a140 a151 a152 a178 (ui5 q gFee neg) (ugB q bad) a294 a298 a302 a320 a327 a333 a337 a348 a349 a350 a372
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5e (z:=q) ⟨⟨(g3variation q bad).2.2,⟨a327,a134⟩⟩,⟨⟨a139,a129⟩,⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩⟩ a122 a330 a332 a1001 a130 a28 a298 a372 (zSZ q (by simpa only [q,wcc] using spduo)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a18 a20 a115 a118 a127 a151 a152 a178 (ui4 q gFee pos) (wfc q b.n3 badx23) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a348 a349 a371 a584
  ·exact uB5f (z:=q) ⟨(g3variation q bad).2.2,⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩ a293 (wqu q band) a28 a298 a372 (zSZ q (by simpa only [q,wcc] using spduo)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a18 a20 a115 a118 a127 a130 a151 a152 a178 (ui5 q gFee neg) (wfc q b.n3 badx23) a294 a300 a302 a307 a320 a331 a337 a348 a349 a371 a584
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5g (z:=q) a349 (by change q.dt<=0;norm_num[q]) a13 a127 a130 a134 a151 a152 a178 (ui4 q gFee pos) (ugj q badL) a294 a302 a307 a320 (ubz q pos) a327 a337 a348 a350 a371 a372 a737 a868
  ·exact uB5h (z:=q) a349 (by change q.dt<=0;norm_num[q]) a13 a127 a130 a134 a140 a151 a152 a178 (ui5 q gFee neg) (ugj q badL) a294 a302 a307 a320 a327 a333 a337 a348 a350 a371 a372 a737 a868
theorem uCYN {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 128 d C S74->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 128 d C->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a28:=wmW q fine128
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a178:=VME q mFee
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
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
 have a371:=xe3 q duo
 have a372:=xof q duo
 have a449:=uAfd q duo
 have a604:=uAwx q duo
 have a609:=uAwz q duo
 have a711:=uAf2 q duo
 have a761:=uAxu q duo
 have a769:=uAxy q duo
 have a868:=FcO q prices
 have a892:=uAyr q duo
 have a897:=uAge q duo
 have a912:=uAgl q duo
 have a969:=jvi q band
 have a970:=u0O q band
 have a988:=uAvk q band
 have a989:=uAvl q band
 have a1001:=uqG q geo.tr.1
 have a1015:=uCEl q band
 have a1016:=uCEm q band
 have a1017:=uCEn q band
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvA (z:=q) (wcX q gate.crossFour73) a349 a350 (zgN q prices) a28 a293 a341 (qDP q prices) a1015 a10 a19 a115 a117 a126 a151 a152 a178 (ui4 q gFee pos) (ugD q bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a337 a348 a371 a372 a868 a897
  ·exact uBvB (z:=q) (wcX q gate.crossFour73) a349 a350 (zgN q prices) a28 a293 a341 a1015 a10 a19 a115 a117 a125 a126 a133 a151 a152 a178 (ui5 q gFee neg) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a337 a348 a371 a372 a868 a897
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvC (z:=q) a19 a115 a118 a127 a130 a151 a152 a178 (ui4 q gFee pos) (ugb q bad) a294 a297 a307 a320 a331 a337 a346 a349 a350 a371 a372
  ·exact uBvD (z:=q) a19 a115 a118 a127 a130 a151 a178 (ui5 q gFee neg) (ugb q bad) a293 a294 a298 a302 a307 a320 a331 a337 a349 a350 a371 a372
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvE (z:=q) ⟨⟨⟨⟨⟨⟨⟨a609,a19⟩,⟨a28,a892⟩⟩,⟨⟨(qEJ q duo),(qAD q duo)⟩,⟨a327,⟨a307,a331⟩⟩⟩⟩,⟨⟨⟨a348,a127⟩,⟨a130,⟨a115,a118⟩⟩⟩,⟨⟨a350,a337⟩,⟨a320,⟨a294,a302⟩⟩⟩⟩⟩,⟨⟨⟨⟨(ubz q pos),a346⟩,⟨a349,⟨a298,a293⟩⟩⟩,⟨⟨(uiy q b.r0),a151⟩,⟨a122,⟨a152,a330⟩⟩⟩⟩,⟨⟨⟨a332,a297⟩,⟨(uoP q b.r1),⟨(ui4 q gFee pos),(xRV q duo)⟩⟩⟩,⟨⟨a912,a372⟩,⟨a897,⟨a178,a371⟩⟩⟩⟩⟩⟩,a1015⟩,⟨a1001,(uhm q ⟨ht,bad⟩)⟩⟩
  ·exact uBvF (z:=q) ⟨⟨⟨⟨⟨a609,⟨a28,(qEJ q duo)⟩⟩,⟨⟨(qAD q duo),a307⟩,⟨a331,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,a346⟩⟩,⟨⟨a349,a298⟩,⟨a293,a151⟩⟩⟩,⟨⟨⟨a297,(ui5 q gFee neg)⟩,⟨(xRV q duo),a912⟩⟩,⟨⟨a372,a897⟩,⟨a178,a371⟩⟩⟩⟩⟩,⟨(uhm q ⟨ht,bad⟩),a1015⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=wef q failB
   have a28:=wmW q fine128
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a178:=VME q mFee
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
   have a327:=udY q b.p16
   have a330:=uiN q b.p16
   have a331:=ud3 q b.p8
   have a332:=ujf q b.p13
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a371:=xe3 q duo
   have a372:=xof q duo
   have a449:=uAfd q duo
   have a604:=uAwx q duo
   have a609:=uAwz q duo
   have a691:=uCK6 q duo
   have a711:=uAf2 q duo
   have a761:=uAxu q duo
   have a769:=uAxy q duo
   have a892:=uAyr q duo
   have a912:=uAgl q duo
   have a1001:=uqG q geo.tr.1
   have a1018:=uCEo q band
   have a1019:=uCEp q band
   have a1020:=uCEq q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvG (z:=q) ⟨⟨⟨⟨⟨⟨⟨a609,a17⟩,⟨a28,⟨(wjt q bad4),(wg9 q bad6)⟩⟩⟩,⟨⟨(whI q bad7),⟨a761,a711⟩⟩,⟨a769,⟨(qEJ q duo),(qAD q duo)⟩⟩⟩⟩,⟨⟨⟨a331,a348⟩,⟨a130,⟨a115,a118⟩⟩⟩,⟨⟨a337,⟨a320,a294⟩⟩,⟨(ubz q pos),⟨a349,a151⟩⟩⟩⟩⟩,⟨⟨⟨⟨(ufd q r.ha),(ufe q r.sn)⟩,⟨a126,⟨a117,a285⟩⟩⟩,⟨⟨a122,⟨a312,a306⟩⟩,⟨a152,⟨a330,a332⟩⟩⟩⟩,⟨⟨⟨a295,⟨a296,(by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h])⟩⟩,⟨a138,⟨(wix q failB),(ui4 q gFee pos)⟩⟩⟩,⟨⟨a912,⟨a372,(by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))<=0;dsimp only [q];linarith only [mv.roof.lq])⟩⟩,⟨(by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]),⟨a178,a371⟩⟩⟩⟩⟩⟩,a1018⟩,⟨a1001,a1019⟩⟩
   ·exact uBvH (z:=q) ⟨⟨⟨⟨⟨⟨⟨⟨a609,a17⟩,⟨a28,⟨(wjt q bad4),(wg9 q bad6)⟩⟩⟩,⟨⟨(whI q bad7),a761⟩,⟨a711,⟨a769,(qEJ q duo)⟩⟩⟩⟩,⟨⟨⟨(qAD q duo),a327⟩,⟨a331,⟨a348,a115⟩⟩⟩,⟨⟨a118,⟨a337,a320⟩⟩,⟨a294,⟨a341,a349⟩⟩⟩⟩⟩,⟨⟨⟨⟨(uf5 q r.tn),a293⟩,⟨a133,⟨a151,a126⟩⟩⟩,⟨⟨a117,a125⟩,⟨a285,⟨a312,a306⟩⟩⟩⟩,⟨⟨⟨(by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]),a295⟩,⟨a296,⟨(wix q failB),(ui5 q gFee neg)⟩⟩⟩,⟨⟨(xRV q duo),⟨(u6I q neg),a912⟩⟩,⟨a372,⟨a178,a371⟩⟩⟩⟩⟩⟩,(qCM q band)⟩,⟨(qCr q band),a1020⟩⟩,⟨⟨(uCEm q band),(wqu q band)⟩,⟨(zrB q band),a1019⟩⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a178:=VME q mFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a449:=uAfd q duo
   have a711:=uAf2 q duo
   have a897:=uAge q duo
   have a912:=uAgl q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvI (z:=q) (wmW q fine128) a293 (ujr q hoff) (ug5 q rfl) (udt q b.n3) (uAxy q duo) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) a17 a19 a115 a117 a125 a126 a133 a151 a178 (ui4 q gFee pos) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 (ubz q pos) a327 a337 a348 a449 a711 a897 a912
   ·exact uBvJ (z:=q) (wmW q fine128) (uf5 q r.tn) (udt q b.n3) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) a17 a19 a115 a117 a125 a126 a133 a151 a178 (ui5 q gFee neg) (ugM q bad) a285 a293 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a348 a449 a711 a897 a912
theorem uDfb {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 128 d C S74->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 128 d C->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a28:=wmW q fine128
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a361:=zIk q (by simpa only [q,wcc] using duo)
 have a362:=zgN q (by simpa only [q,wcc] using prices)
 have a386:=xm2 q (by simpa only [q,wcc] using prices)
 have a393:=qAQ q (by simpa only [q,wcc] using prices)
 have a427:=Fpu q (by simpa only [q,wcc] using duo) rfl (by norm_num [q])
 have a562:=uCJr q (by simpa only [q,wcc] using spduo)
 have a737:=uAf5 q (by simpa only [q,wcc] using prices)
 have a767:=qDP q (by simpa only [q,wcc] using prices)
 have a852:=xCk q (by simpa only [q,wcc] using prices)
 have a853:=uCLx q (by simpa only [q,wcc] using prices)
 have a887:=VhE q (by simpa only [q,wcc] using prices)
 have a888:=Ffj q (by simpa only [q,wcc] using prices)
 have a966:=uml q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1030:=uAer q band
 have a1080:=jOU q band
 have a1081:=uAet q band
 have a1082:=uAvc q band
 have a1099:=uvs q geo.tr.1
 have a1105:=uAve q band
 have a1118:=uCFv q band
 have a1119:=uCFw q band
 have a1120:=uCFx q band
 have a1121:=uCFy q band
 have a1122:=uCFz q band
 have a1123:=uCF0 q band
 have a1124:=uCF1 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5i (z:=q) a19 a28 a115 a118 a127 a130 a151 a152 (ui4 q gFee pos) (ugS q bad) a294 a302 a307 a320 a331 a348 a350 a361 a386
  ·exact uB5j (z:=q) a19 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugS q bad) a294 a302 a307 a320 a327 a348 a350 a361 a386
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5k (z:=q) a18 a1120 a1122 (wqu q band) a20 a28 a118 a130 a151 a152 (ui4 q gFee pos) (uf9 q bad) a293 a294 a298 a300 a302 a320 (ubz q pos) a330 a337 a348 a349 a361 a362 a393 a852 a853 a887 a888 a1118 a1119 a1080 a1081 a1120 a1099 a1011
  ·exact uB5l (z:=q) a18 a393 (zK9 q band) (qCr q band) (zJU q band) (wqu q band) a20 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (uf9 q bad) a293 a294 a298 a300 a302 a320 a327 a337 a341 a348 a349 a362 a852 a853 a887 a888 a1121 a1122 a1105 a1081 a1030
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5m (z:=q) (xTn q (by simpa only [q,wcc] using duo)) (wdJ q gate.cross3) a130 a28 a298 (g5EvenOk q gate.crossEven75) a13 (weX q bad) a115 a118 a127 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a345 a348 a350 a361 a427 a737
  ·exact uB5n (z:=q) ⟨(xTn q (by simpa only [q,wcc] using duo)),a293⟩ (wdJ q gate.cross3) a28 a298 (g5EvenOk q gate.crossEven75) a13 (weX q bad) a115 a118 a127 a130 a134 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) a294 a300 a302 a320 a327 a337 a341 a345 a348 a350 a361 a427 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5o (z:=q) ⟨⟨⟨⟨⟨a18,⟨a28,(wg1 q gate.crossPlus73)⟩⟩,⟨⟨a887,a393⟩,⟨a307,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,(ubz q pos)⟩⟩,⟨⟨a298,a293⟩,⟨a151,a152⟩⟩⟩,⟨⟨⟨(ugA q bad),(g5ofgplain_hz q b.hz)⟩,⟨(ui4 q gFee pos),a853⟩⟩,⟨⟨a852,a888⟩,⟨a362,a361⟩⟩⟩⟩⟩,⟨(qBy q band),(g5bandg5D197 q band)⟩⟩
  ·exact uB5p (z:=q) ⟨⟨⟨⟨⟨a18,⟨a28,(wg1 q gate.crossPlus73)⟩⟩,⟨⟨a887,a393⟩,⟨a327,a307⟩⟩⟩,⟨⟨⟨a348,a127⟩,⟨a130,a115⟩⟩,⟨⟨a118,a337⟩,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨a341,⟨a302,a298⟩⟩,⟨⟨a293,a134⟩,⟨a151,a152⟩⟩⟩,⟨⟨⟨(ugA q bad),(g5ofgplain_hz q b.hz)⟩,⟨(ui5 q gFee neg),a853⟩⟩,⟨⟨a852,a888⟩,⟨a362,a361⟩⟩⟩⟩⟩,⟨(qBy q band),(g5bandg5D197 q band)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5q (z:=q) ⟨⟨⟨⟨⟨⟨⟨(wcX q gate.crossFour73),a13⟩,⟨a28,a887⟩⟩,⟨⟨a307,a331⟩,⟨a348,a127⟩⟩⟩,⟨⟨⟨a130,a115⟩,⟨a118,a337⟩⟩,⟨⟨a320,a294⟩,⟨a341,a302⟩⟩⟩⟩,⟨⟨⟨⟨(ubz q pos),a300⟩,⟨a349,a298⟩⟩,⟨⟨a293,a151⟩,⟨a122,a152⟩⟩⟩,⟨⟨⟨a330,(g5ofgplain_p13rev q b.p13)⟩,⟨(ugL q bad),(ui4 q gFee pos)⟩⟩,⟨⟨a853,a852⟩,⟨a888,a362⟩⟩⟩⟩⟩,(qBy q band)⟩,⟨(wqu q band),⟨(g5geog5D123 q geo.tr.1),(g5bandg5D197 q band)⟩⟩⟩
  ·exact uB5r (z:=q) ⟨⟨⟨⟨⟨⟨(wcX q gate.crossFour73),⟨a13,a28⟩⟩,⟨⟨a887,a327⟩,⟨a307,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨⟨a118,a337⟩,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨a341,⟨a302,a300⟩⟩,⟨⟨a349,a298⟩,⟨a293,a134⟩⟩⟩,⟨⟨⟨a151,a152⟩,⟨(ugL q bad),(ui5 q gFee neg)⟩⟩,⟨⟨a853,a852⟩,⟨a888,a362⟩⟩⟩⟩⟩,(qBy q band)⟩,⟨(wqu q band),(g5bandg5D197 q band)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5s (z:=q) a307 (xTn q (by simpa only [q,wcc] using duo)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a13 a115 a118 a127 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) (ugK77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a345 a348 a350 a361 a427 a737
  ·exact uB5t (z:=q) a293 a307 (xTn q (by simpa only [q,wcc] using duo)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a13 a115 a118 a127 a130 a134 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) (ugK77_weak q bad) a294 a300 a302 a320 a327 a337 a341 a345 a348 a350 a361 a427 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5u (z:=q) a13 a115 a118 a127 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) (ugJ77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a345 a348 a350 a361 a427 a737
  ·exact uB5v (z:=q) a13 a115 a118 a127 a130 a134 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) (ugJ77_weak q bad) a294 a300 a302 a320 a327 a337 a341 a345 a348 a350 a361 a427 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5w (z:=q) a293 a341 a1120 a18 a20 a28 a115 a118 a122 a127 a129 a130 a134 a139 a151 a152 (ui4 q gFee pos) (ugC q bad) a294 a298 a302 a320 (ubz q pos) a327 a330 a331 a337 a348 a361 a362 a852 a887 a888 a1123 a1080 a966 a1011
  ·exact uB5x (z:=q) a293 a341 a1030 a18 a20 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugC q bad) a294 a298 a302 a320 a327 a337 a348 a361 a362 a852 a887 a888 a1124 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5y (z:=q) a13 a28 a127 a130 a134 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a345 a348 a349 a427 a767 a852 a888
  ·exact uB5z (z:=q) a13 a28 a127 a130 a134 a140 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a345 a348 a349 a427 a767 a852 a888
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtj (z:=q) a19 a28 a115 a118 a127 a130 a134 a151 a152 (ui4 q gFee pos) (ugB q bad) a294 a298 a302 a320 a327 a337 a350 a361 a362 a767
  ·exact uBtk (z:=q) a19 a28 a127 a130 a134 a140 a151 a152 (ui5 q gFee neg) (ugB q bad) a294 a298 a302 a320 a327 a333 a337 a350 a361 a362 a767
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB50 (z:=q) ⟨⟨⟨⟨a20,a28⟩,⟨(g3variation q bad).2.2,⟨(zSZ q (by simpa only [q,wcc] using spduo)),a331⟩⟩⟩,⟨⟨a348,a127⟩,⟨a130,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨a337,a320⟩,⟨a294,⟨a302,a349⟩⟩⟩,⟨⟨a298,⟨a151,a152⟩⟩,⟨(ui4 q gFee pos),⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩⟩⟩⟩
  ·exact uB51 (z:=q) ⟨⟨⟨⟨a20,a28⟩,⟨(g3variation q bad).2.2,⟨(zSZ q (by simpa only [q,wcc] using spduo)),a331⟩⟩⟩,⟨⟨a348,a127⟩,⟨a130,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨a337,a320⟩,⟨a294,⟨a302,a349⟩⟩⟩,⟨⟨a298,⟨a151,a152⟩⟩,⟨(ui5 q gFee neg),⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩⟩⟩⟩
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB52 (z:=q) a115 a118 a852 (by change q.dt<=0;norm_num[q]) a13 a28 a127 a130 a134 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) (ugj q badL) a294 a302 a320 (ubz q pos) a327 a337 a345 a348 a349 a427 a737 a767 a888
  ·exact uB53 (z:=q) (wdJ q gate.cross3) a852 (by change q.dt<=0;norm_num[q]) a13 a28 a127 a130 a134 a140 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) (ugj q badL) a294 a302 a320 a327 a333 a337 a345 a348 a349 a427 a737 a767 a888
theorem uCYO {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 128 d C S74->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 128 d C->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have env:(x 15-2*x 19)<512\/512<(x 15-2*x 19)\/joint<=64:=by
  rcases lt_trichotomy (x 15-2*x 19) 512 with h|h|h
  ·exact .inl h
  ·exact .inr (.inr ((band.envelope128 rfl).1 h))
  ·exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a28:=wmW q fine128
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
 have a138:=uk5 q r.r7
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a275:=ury q ri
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
 have a361:=zIk q duo
 have a362:=zgN q prices
 have a393:=qAQ q prices
 have a652:=uCKl q duo
 have a767:=qDP q prices
 have a772:=uAx1 q duo
 have a815:=uAgF q duo
 have a852:=xCk q prices
 have a868:=FcO q prices
 have a962:=jPX q prices
 have a966:=uml q geo.tr.1
 have a969:=jvi q band
 have a970:=u0O q band
 have a994:=uww q geo.tr.2
 have a1000:=uAep q band
 have a1014:=xY2 q geo.tr.1
 have a1021:=VGI q band
 have a1022:=uCEr q band
 have a1023:=uCEs q band
 have a1024:=uCEt q band
 have a1025:=FLr q env
 have a1026:=uAeq q band
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvK (z:=q) (wcX q gate.crossFour73) a349 a350 a362 a28 (Ffj q prices) a293 a341 a1022 a9 a10 a19 a115 a117 a126 a151 a152 (ui4 q gFee pos) (ugD q bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a337 a348 a361 a767 a868
  ·exact uBvL (z:=q) (wcX q gate.crossFour73) a349 a350 a362 a28 (Ffj q prices) a293 a341 a1022 a9 a10 a19 a115 a117 a125 a126 a133 a151 a152 (ui5 q gFee neg) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a337 a348 a361 a767 a868
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvM (z:=q) a19 a28 a115 a118 a127 a130 a151 a152 (ui4 q gFee pos) (ugb q bad) a294 a297 a298 a307 a320 a331 a346 a349 a350 a362
  ·exact uBvN (z:=q) a19 a28 a115 a118 a127 a130 a133 a151 a152 (ui5 q gFee neg) (ugb q bad) a294 a297 a298 a304 a307 a320 a327 a346 a349 a350 a362
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvO (z:=q) ⟨⟨⟨⟨⟨⟨⟨a815,a19⟩,⟨a28,⟨a652,a772⟩⟩⟩,⟨⟨(VhE q prices),a962⟩,⟨(zTJ q duo),⟨a868,a327⟩⟩⟩⟩,⟨⟨⟨a307,a331⟩,⟨a127,⟨a130,a115⟩⟩⟩,⟨⟨a118,⟨a350,a337⟩⟩,⟨a320,⟨a294,a341⟩⟩⟩⟩⟩,⟨⟨⟨⟨a302,(ubz q pos)⟩,⟨a346,⟨a349,a298⟩⟩⟩,⟨⟨a293,(uiy q b.r0)⟩,⟨a151,⟨a122,a152⟩⟩⟩⟩,⟨⟨⟨a330,a332⟩,⟨a297,⟨(uoP q b.r1),(ui4 q gFee pos)⟩⟩⟩,⟨⟨(g5ofgplain_r2 q b.r2),⟨(u1g q mFee pos),a767⟩⟩,⟨(u3s q boostT),⟨a114,a362⟩⟩⟩⟩⟩⟩,⟨a1022,a970⟩⟩,⟨a966,⟨(uhm q ⟨ht,bad⟩),(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>exact (Or.inl ⟨⟨(xa9 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(qYv q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(xd4 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(xgL q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d =>exact (Or.inr (Or.inl ⟨(xjG q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(xog q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(xh0 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z =>exact (Or.inr (Or.inr ⟨(xaI q J75 jf75 jp75),(xdX q J75 jf75 jp75)⟩)))⟩⟩⟩
  ·exact uBvP (z:=q) ⟨⟨⟨⟨⟨⟨⟨a815,a19⟩,⟨a28,a652⟩⟩,⟨⟨a772,(VhE q prices)⟩,⟨a962,(uz5 q mFee neg)⟩⟩⟩,⟨⟨⟨(zTJ q duo),a327⟩,⟨a307,a331⟩⟩,⟨⟨a127,a130⟩,⟨a115,⟨a118,a350⟩⟩⟩⟩⟩,⟨⟨⟨⟨a337,a320⟩,⟨a294,a341⟩⟩,⟨⟨a302,a346⟩,⟨a349,⟨a298,a293⟩⟩⟩⟩,⟨⟨⟨(uiy q b.r0),a151⟩,⟨a152,a297⟩⟩,⟨⟨(ui5 q gFee neg),(uCLx q prices)⟩,⟨a767,⟨(u3s q boostT),a362⟩⟩⟩⟩⟩⟩,⟨a1024,(uhm q ⟨ht,bad⟩)⟩⟩,⟨a970,⟨(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>exact (Or.inl ⟨⟨(xa9 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(qYv q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(xd4 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(xgL q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d =>exact (Or.inr (Or.inl ⟨(xjG q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(xog q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(xh0 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z =>exact (Or.inr (Or.inr ⟨(xaI q J75 jf75 jp75),(xdX q J75 jf75 jp75)⟩))),(packedMode128 q jw)⟩⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·obtain ⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    have jetData75:=js
    obtain ⟨cash,cashmin,cashlo,jetE,gCash,mCash,shape,reserve215⟩:=ex.G215 joint cr xr sr mix band j l g jn jt jo ln lm gn gm w77 JB jf75 jetData75 jetPay
    let q:wb9:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine128:=band.fine (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a17:=wef q failB
    have a28:=wmW q fine128
    have a114:=urv q r.r2
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a121:=uz4 q r.r5
    have a122:=ug9 q b.p12
    have a125:=ud8 q r.r0
    have a126:=uen q r.r4
    have a130:=ueR q b.p17
    have a133:=ueE q r.r6
    have a150:=uApQ q cashmin
    have a151:=umS q cut
    have a152:=uoQ q mn
    have a275:=ury q ri
    have a282:=uApT q jetE
    have a285:=uft q boost0
    have a286:=u3s q boostT
    have a287:=uBUC q cashlo
    have a293:=uej q band.cc
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a303:=uiE q gn
    have a305:=ufd q r.ha
    have a306:=ug3 q jn
    have a311:=umJ q ln
    have a312:=uge q lm
    have a313:=ufe q r.sn
    have a320:=udX q b.p9
    have a327:=udY q b.p16
    have a330:=uiN q b.p16
    have a331:=ud3 q b.p8
    have a332:=ujf q b.p13
    have a337:=ueI q band.xx
    have a341:=ueC q b.p14
    have a348:=udh q b.n0
    have a349:=ueh q b.n1
    have a350:=udt q b.n3
    have a361:=zIk q duo
    have a362:=zgN q prices
    have a665:=uCKp q jetPay
    have a673:=uCKw q jetPay
    have a677:=uCKx q jetPay
    have a683:=uCK0 q jetPay
    have a772:=uAx1 q duo
    have a815:=uAgF q duo
    have a888:=Ffj q prices
    have a962:=jPX q prices
    have a1001:=uqG q geo.tr.1
    have a1029:=uAvS q band
    have a1030:=uAer q band
    have a1031:=uAvT q shape
    have a1034:=uCEz q band
    have a1035:=uCE0 q band
    have a1036:=uCE1 q
    have a1037:=uCE2 q shape
    have a1038:=uCE3 q band
    have a1039:=uCE4 q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    have feeE:JB+512<=2*(2*(q.x18-q.x19)+(q.x15-2*q.x19)):=by
     dsimp only [q]
     linear_combination jetE+2*cashmin
    have rowsE:=packed128E q JB feeE jetPay
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·let wG214:=(ex.G214 joint cr xr sr mix band j l g jn jt jo ln lm gn gm w77 JB jf75 jetData75 jetPay pos)
     exact uBvU (z:=q) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(wnp q bad5),a17⟩,⟨(wiC q bad3),(wg9 q bad6)⟩⟩,⟨⟨a665,a677⟩,⟨(whI q bad7),(uAZq q gCash pos)⟩⟩⟩,⟨⟨⟨(xHS q bad11),a282⟩,⟨a150,(uAZp q mCash pos)⟩⟩,⟨⟨wG214.1.2.2.1,wG214.1.2.2.2.1⟩,⟨wG214.1.2.2.2.2,wG214.2.1.1.1⟩⟩⟩⟩,⟨⟨⟨⟨wG214.2.1.1.2,wG214.2.1.2.1⟩,⟨wG214.2.1.2.2.1,wG214.2.1.2.2.2⟩⟩,⟨⟨wG214.2.2.1.1,wG214.2.2.1.2.1⟩,⟨wG214.2.2.1.2.2,wG214.2.2.2.1⟩⟩⟩,⟨⟨⟨wG214.2.2.2.2.1,(g5bandgb128capa1 q band)⟩,⟨rowsE.1,(xgL q JB feeE jetPay)⟩⟩,⟨⟨wG214.2.2.2.2.2,a772⟩,⟨(xUf q jetPay),a962⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(zeg q bad9),(zTJ q duo)⟩,⟨a331,a348⟩⟩,⟨⟨a130,a115⟩,⟨(udr q b.p10),a350⟩⟩⟩,⟨⟨⟨a337,a320⟩,⟨a294,a341⟩⟩,⟨⟨(g5ofgmove_un q r.un),(ubz q pos)⟩,⟨a349,(uf5 q r.tn)⟩⟩⟩⟩,⟨⟨⟨⟨a293,a151⟩,⟨a305,a313⟩⟩,⟨⟨a126,a117⟩,⟨a125,a285⟩⟩⟩,⟨⟨⟨a122,a312⟩,⟨a306,a152⟩⟩,⟨⟨a330,a303⟩,⟨a332,a295⟩⟩⟩⟩⟩⟩,⟨⟨⟨a296,⟨a311,(wix q failB)⟩⟩,⟨⟨(ui4 q gFee pos),(u1g q mFee pos)⟩,⟨(xOz q jetPay),(wth q bad8)⟩⟩⟩,⟨⟨a275,⟨a888,a121⟩⟩,⟨⟨a286,a114⟩,⟨a362,a361⟩⟩⟩⟩⟩,⟨a1030,⟨a1037,a1035⟩⟩⟩,⟨⟨wG214.1.1.1.1,⟨wG214.1.1.1.2,(coreBeta128 q band)⟩⟩,⟨wG214.1.1.2.1,⟨wG214.1.1.2.2.1,wG214.1.1.2.2.2⟩⟩⟩⟩,⟨⟨⟨wG214.1.2.1.1,wG214.1.2.1.2.1⟩,⟨wG214.1.2.1.2.2,⟨(g5bandg5D109 q band),(xQV q band)⟩⟩⟩,⟨⟨(zrB q band),⟨a1001,a1029⟩⟩,⟨a1034,⟨(xY2 q geo.tr.1),(wio q geo.tr.2)⟩⟩⟩⟩⟩
    ·let wG215:=reserve215 neg
     exact uBvV (z:=q) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(xCM q bad10),(wnp q bad5)⟩,⟨(wiC q bad3),a28⟩⟩,⟨⟨a287,(uBUD q mCash neg)⟩,⟨(uApU q gCash neg),(wjt q bad4)⟩⟩⟩,⟨⟨⟨(zfL q bad2),(wg9 q bad6)⟩,⟨a677,(whI q bad7)⟩⟩,⟨⟨(xHS q bad11),a282⟩,⟨a150,wG215.2.1.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨wG215.2.1.1.2.2.1,wG215.2.1.1.2.2.2⟩,⟨wG215.2.1.2.1.1,wG215.2.1.2.1.2⟩⟩,⟨⟨wG215.2.1.2.2.1,wG215.2.1.2.2.2.1⟩,⟨wG215.2.1.2.2.2.2,wG215.2.2.1.1.1⟩⟩⟩,⟨⟨⟨wG215.2.2.1.1.2,wG215.2.2.1.2.1⟩,⟨wG215.2.2.1.2.2.1,wG215.2.2.1.2.2.2⟩⟩,⟨⟨wG215.2.2.2.1.1,wG215.2.2.2.1.2.1⟩,⟨wG215.2.2.2.1.2.2,wG215.2.2.2.2.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨wG215.2.2.2.2.2.1,rowsE.1⟩,⟨rowsE.2.2,(xgL q JB feeE jetPay)⟩⟩,⟨⟨wG215.2.2.2.2.2.2,a772⟩,⟨(xUf q jetPay),a962⟩⟩⟩,⟨⟨⟨(uz5 q mFee neg),(zTJ q duo)⟩,⟨a327,a331⟩⟩,⟨⟨a348,a130⟩,⟨a115,(udr q b.p10)⟩⟩⟩⟩,⟨⟨⟨⟨a337,a320⟩,⟨a294,(g5ofgmove_un q r.un)⟩⟩,⟨⟨(uf5 q r.tn),a293⟩,⟨a133,a151⟩⟩⟩,⟨⟨⟨a305,a313⟩,⟨a126,a117⟩⟩,⟨⟨a125,a285⟩,⟨a312,a306⟩⟩⟩⟩⟩⟩,⟨⟨⟨a152,⟨a303,a295⟩⟩,⟨a296,⟨(by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]),(g5ofgwork1 q jt)⟩⟩⟩,⟨⟨(wix q failB),⟨(ui5 q gFee neg),(wth q bad8)⟩⟩,⟨a286,⟨(by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]),a361⟩⟩⟩⟩⟩,⟨a1031,a1039⟩⟩,⟨⟨wG215.1.1.1.1.1,wG215.1.1.1.1.2⟩,⟨wG215.1.1.1.2.1,wG215.1.1.1.2.2.1⟩⟩⟩,⟨⟨⟨wG215.1.1.1.2.2.2,wG215.1.1.2.1.1⟩,⟨wG215.1.1.2.1.2,wG215.1.1.2.2.1⟩⟩,⟨⟨wG215.1.1.2.2.2.1,wG215.1.1.2.2.2.2⟩,⟨wG215.1.2.1.1.1,wG215.1.2.1.1.2⟩⟩⟩⟩,⟨⟨⟨⟨wG215.1.2.1.2.1,wG215.1.2.1.2.2.1⟩,⟨wG215.1.2.1.2.2.2,wG215.1.2.2.1.1⟩⟩,⟨⟨wG215.1.2.2.1.2,wG215.1.2.2.2.1⟩,⟨wG215.1.2.2.2.2.1,wG215.1.2.2.2.2.2⟩⟩⟩,⟨⟨⟨wG215.2.1.1.1.1,wG215.2.1.1.1.2⟩,⟨(g5bandg5D108 q band),(g5bandg5D109 q band)⟩⟩,⟨⟨(g5bandg5D110 q band),(xQV q band)⟩,⟨a1029,a1038⟩⟩⟩⟩⟩
   | d =>
    have jetData75:=js
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,cash128⟩:=js
    norm_num at cashmin
    have shape:=c128 rfl
    have jetD:JB+cash<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    have gCash:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have mCash:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:wb9:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine128:=band.fine (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a17:=wef q failB
    have a28:=wmW q fine128
    have a114:=urv q r.r2
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a118:=udr q b.p10
    have a121:=uz4 q r.r5
    have a122:=ug9 q b.p12
    have a125:=ud8 q r.r0
    have a126:=uen q r.r4
    have a130:=ueR q b.p17
    have a133:=ueE q r.r6
    have a138:=uk5 q r.r7
    have a150:=uApQ q cashmin
    have a151:=umS q cut
    have a152:=uoQ q mn
    have a281:=uApS q jetD
    have a286:=u3s q boostT
    have a293:=uej q band.cc
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a303:=uiE q gn
    have a305:=ufd q r.ha
    have a306:=ug3 q jn
    have a311:=umJ q ln
    have a312:=uge q lm
    have a313:=ufe q r.sn
    have a320:=udX q b.p9
    have a327:=udY q b.p16
    have a330:=uiN q b.p16
    have a331:=ud3 q b.p8
    have a332:=ujf q b.p13
    have a337:=ueI q band.xx
    have a341:=ueC q b.p14
    have a350:=udt q b.n3
    have a361:=zIk q duo
    have a654:=uCKm q jetPay
    have a663:=uCKo q jetPay
    have a687:=uCK4 q jetPay
    have a767:=qDP q prices
    have a962:=jPX q prices
    have a1001:=uqG q geo.tr.1
    have a1027:=uCEv q band
    have a1028:=uCEw q band
    have a1029:=uAvS q band
    have a1030:=uAer q band
    have a1031:=uAvT q shape
    have a1032:=uCEx q band
    have a1033:=uCEy q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    have feeD:JB+256<=(2*(q.x18-q.x19)+(q.x15-2*q.x19)):=by
     dsimp only [q]
     linear_combination jetD+cashmin
    have rowsD:=packed128D q JB feeD jetPay
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·let wG212:=(ex.G212 joint cr xr sr mix band j l g jn jt jo ln lm gn gm w77 JB jf75 jetData75 jetPay pos)
     exact uBvS (z:=q) ⟨⟨⟨⟨⟨⟨⟨⟨⟨a281,(wnp q bad5)⟩,⟨(zin q bad1),a17⟩⟩,⟨⟨(wiC q bad3),a28⟩,⟨(wjt q bad4),(wg9 q bad6)⟩⟩⟩,⟨⟨⟨a654,a663⟩,⟨a687,(whI q bad7)⟩⟩,⟨⟨(uAZq q gCash pos),a150⟩,⟨(uAZp q mCash pos),wG212.1⟩⟩⟩⟩,⟨⟨⟨⟨wG212.2.1,wG212.2.2⟩,⟨rowsD.2.1,a962⟩⟩,⟨⟨(zTJ q duo),(xPr q jetPay)⟩,⟨(qX7 q jetPay),a327⟩⟩⟩,⟨⟨⟨a331,(udh q b.n0)⟩,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a337,a320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a294,(ubz q pos)⟩,⟨(ueh q b.n1),(uf5 q r.tn)⟩⟩,⟨⟨a293,a133⟩,⟨a151,a305⟩⟩⟩,⟨⟨⟨a313,a126⟩,⟨a117,a125⟩⟩,⟨⟨a122,a312⟩,⟨a306,a152⟩⟩⟩⟩,⟨⟨⟨⟨a330,a303⟩,⟨a332,a295⟩⟩,⟨⟨a296,a311⟩,⟨(wix q failB),(ui4 q gFee pos)⟩⟩⟩,⟨⟨⟨(qYP q jetPay),(u1g q mFee pos)⟩,⟨(wth q bad8),a767⟩⟩,⟨⟨a121,a286⟩,⟨a114,a361⟩⟩⟩⟩⟩⟩,a1030⟩,⟨a1031,⟨a1028,(uml q geo.tr.1)⟩⟩⟩,⟨⟨a1001,a1029⟩,⟨a1027,⟨(FLr q env),(wio q geo.tr.2)⟩⟩⟩⟩
    ·let wG213:=(ex.G213 joint cr xr sr mix band j l g jn jt jo ln lm gn gm w77 JB jf75 jetData75 jetPay neg)
     exact uBvT (z:=q) ⟨⟨⟨⟨⟨⟨⟨⟨(xCM q bad10),⟨a281,(wnp q bad5)⟩⟩,⟨⟨(wiC q bad3),a28⟩,⟨(wg9 q bad6),a654⟩⟩⟩,⟨⟨a687,⟨(whI q bad7),(xHS q bad11)⟩⟩,⟨⟨a150,wG213.1.2.1⟩,⟨wG213.1.2.2.1,wG213.1.2.2.2⟩⟩⟩⟩,⟨⟨⟨wG213.2.1.1,⟨wG213.2.1.2.1,wG213.2.1.2.2⟩⟩,⟨⟨wG213.2.2.1,wG213.2.2.2.1⟩,⟨wG213.2.2.2.2,rowsD.2.1⟩⟩⟩,⟨⟨a962,⟨(uz5 q mFee neg),(zeg q bad9)⟩⟩,⟨⟨(zTJ q duo),(xPr q jetPay)⟩,⟨(qX7 q jetPay),a327⟩⟩⟩⟩⟩,⟨⟨⟨⟨a331,⟨(udh q b.n0),a115⟩⟩,⟨⟨a118,a350⟩,⟨a337,a320⟩⟩⟩,⟨⟨a294,⟨a341,(uf5 q r.tn)⟩⟩,⟨⟨a293,a133⟩,⟨a151,a305⟩⟩⟩⟩,⟨⟨⟨a313,⟨a126,a117⟩⟩,⟨⟨a125,(uft q boost0)⟩,⟨a312,a306⟩⟩⟩,⟨⟨⟨a152,a295⟩,⟨a296,(wix q failB)⟩⟩,⟨⟨(ui5 q gFee neg),(qYP q jetPay)⟩,⟨(wth q bad8),a286⟩⟩⟩⟩⟩⟩,(qCM q band)⟩,⟨a1033,wG213.1.1.1⟩⟩,⟨⟨wG213.1.1.2,(g5bandg5D110 q band)⟩,⟨(g5bandg5D111 q band),⟨a1032,(FLr q env)⟩⟩⟩⟩
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,cash128⟩:=js
    norm_num at cashmin
    let q:wb9:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a17:=wef q failB
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a118:=udr q b.p10
    have a125:=ud8 q r.r0
    have a133:=ueE q r.r6
    have a151:=umS q cut
    have a293:=uej q band.cc
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a306:=ug3 q jn
    have a307:=ueb q band.cap
    have a311:=umJ q ln
    have a320:=udX q b.p9
    have a327:=udY q b.p16
    have a331:=ud3 q b.p8
    have a337:=ueI q band.xx
    have a348:=udh q b.n0
    have a349:=ueh q b.n1
    have a362:=zgN q prices
    have a668:=uCKr q jetPay
    have a722:=uCLL q jetPay
    have a729:=uCLP q jetPay
    have a767:=qDP q prices
    have a815:=uAgF q duo
    have a868:=FcO q prices
    have a888:=Ffj q prices
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBvW (z:=q) (uz4 q r.r5) (ug9 q b.p12) (uen q r.r4) (wmW q fine128) a294 (uiN q b.p16) (ujf q b.p13) (zIk q duo) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (whI q bad7) jf75 (xVS q jetPay) a133 (ufd q r.ha) (ufe q r.sn) a327 (uqG q geo.tr.1) (wg9 q bad6) a17 a115 a117 a118 a125 a151 (ui4 q gFee pos) a293 a295 a296 a306 a307 a311 a320 a331 a337 a348 a349 a362 a668 a729 a767 a868 a888
    ·exact uBvX (z:=q) (uz4 q r.r5) (ug9 q b.p12) a151 (uiN q b.p16) (ujf q b.p13) (zIk q duo) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (uml q geo.tr.1) (uen q r.r4) (wmW q fine128) a307 (ueC q b.p14) (udt q b.n3) (uAx1 q duo) (jPX q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (wiC q bad3) (whI q bad7) jf75 (xVS q jetPay) (wjt q bad4) (wg9 q bad6) a17 a115 a117 a118 a125 a133 (uz5 q mFee neg) (ui5 q gFee neg) a293 a294 a295 a296 a306 a311 a320 a327 a331 a337 a348 a349 a362 a668 a722 a767 a815 a888
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a28:=wmW q fine128
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a361:=zIk q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvQ (z:=q) a17 a19 a28 a115 a117 a118 a125 a126 a133 a151 a152 (ui4 q gFee pos) (ugM q bad) a284 a285 a294 a299 a302 a303 a307 a312 a320 a327 a348 a350 a361
   ·exact uBvR (z:=q) a17 a19 a28 a115 a117 a125 a126 a133 a151 a152 (ui5 q gFee neg) (ugM q bad) a284 a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a348 a350 a361
theorem uDfc {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 128 d C S74->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 128 d C->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a28:=wmW q fine128
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a367:=qAG q (by simpa only [q,wcc] using duo)
 have a386:=xm2 q (by simpa only [q,wcc] using prices)
 have a393:=qAQ q (by simpa only [q,wcc] using prices)
 have a486:=uCI0 q (by simpa only [q,wcc] using duo) rfl (by norm_num [q])
 have a535:=uCJZ q (by simpa only [q,wcc] using duo) rfl
 have a557:=XjC q (by simpa only [q,wcc] using duo) rfl
 have a564:=uCJt q (by simpa only [q,wcc] using spduo) rfl
 have a730:=VX7 q (by simpa only [q,wcc] using duo)
 have a737:=uAf5 q (by simpa only [q,wcc] using prices)
 have a868:=FcO q (by simpa only [q,wcc] using prices)
 have a1001:=uqG q geo.tr.1
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1080:=jOU q band
 have a1116:=uAvg q band
 have a1125:=uCF2 q band
 have a1126:=uCF3 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB54 (z:=q) a19 a28 a115 a118 a127 a130 a151 a152 (ui4 q gFee pos) (ugS q bad) a294 a302 a307 a320 a331 a348 a350 a367 a386
  ·exact uB55 (z:=q) a19 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugS q bad) a294 a302 a307 a320 a327 a348 a350 a367 a386
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB56 (z:=q) a18 a298 a331 (zDe q band) (wqu q band) a9 a20 a28 a118 a122 a127 a130 a134 a139 a151 a152 (ui4 q gFee pos) (uf9 q bad) a293 a294 a300 a302 a320 (ubz q pos) a327 a330 a337 a346 a348 a349 a367 a393 a535 a557 a730 a1116 a1080 a1010 a1011
  ·exact uB57 (z:=q) a18 a298 a341 (xCk q (by simpa only [q,wcc] using prices)) a330 a122 a139 a333 a140 a1001 a1010 (zrP q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (wl1 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (wiv q geo.tr.1) (wio q geo.tr.2) (zK9 q band) (zTq q band) (qmX q band) (zDe q band) (wqu q band) a9 a20 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (uf9 q bad) a293 a294 a300 a302 a320 a327 a337 a346 a348 a349 a367 a393 a535 a557 a730 a1125 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB58 (z:=q) (wdJ q gate.cross3) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩⟩) | z =>exact (Or.inr ⟨(zDs q J75 jf75 (by simpa only [q,wcc] using jp75)),(zDx q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) a13 (weX q bad) a115 a118 a127 a151 a152 (ui4 q gFee pos) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a367 a737
  ·exact uB59 (z:=q) (wdJ q gate.cross3) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩⟩) | z =>exact (Or.inr ⟨(zDs q J75 jf75 (by simpa only [q,wcc] using jp75)),(zDx q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) a13 (weX q bad) a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a367 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6A (z:=q) a9 a18 a28 a115 a118 a122 a127 a129 a130 a134 a139 a151 a152 (ui4 q gFee pos) (ugA q bad) a294 a298 a302 a320 (ubz q pos) a327 a330 a331 a337 a346 a348 a367 a393 a535 a557 a730 a1126 a1080 a1001 a1011
  ·exact uB6B (z:=q) a9 a18 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugA q bad) a293 a294 a298 a302 a320 a327 a337 a341 a346 a348 a367 a393 a535 a557 a730 a1126 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6C (z:=q) a1080 (wdJ q gate.cross3) a28 a349 (xCk q (by simpa only [q,wcc] using prices)) a293 a341 a346 a557 a130 a1126 (wcX q gate.crossFour73) a13 a115 a118 a127 a151 a152 (ui4 q gFee pos) (ugL q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a345 a348 a367 a486 a535 a730
  ·exact uB6D (z:=q) a1080 (wdJ q gate.cross3) a28 a349 (xCk q (by simpa only [q,wcc] using prices)) a293 a341 a346 a557 a1126 (wcX q gate.crossFour73) a13 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugL q bad) a294 a300 a302 a320 a327 a337 a345 a348 a367 a486 a535 a730
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6E (z:=q) ⟨⟨⟨⟨⟨a13,⟨a28,a327⟩⟩,⟨a307,⟨a331,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,(ubz q pos)⟩⟩,⟨⟨a300,a349⟩,⟨a293,a134⟩⟩⟩,⟨⟨a151,⟨a152,(ugK77_weak q bad)⟩⟩,⟨⟨(ui4 q gFee pos),(xCk q (by simpa only [q,wcc] using prices))⟩,⟨a367,a737⟩⟩⟩⟩⟩,(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩⟩) | z =>exact (Or.inr ⟨(zDs q J75 jf75 (by simpa only [q,wcc] using jp75)),(zDx q J75 jf75 (by simpa only [q,wcc] using jp75))⟩))⟩
  ·exact uB6F (z:=q) (wdJ q gate.cross3) a298 a331 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩⟩) | z =>exact (Or.inr ⟨(zDs q J75 jf75 (by simpa only [q,wcc] using jp75)),(zDx q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) (xNj q (by simpa only [q,wcc] using prices)) a28 a730 (qES q band) a13 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugK77_weak q bad) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a367 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6G (z:=q) ⟨a28,(qES q band)⟩ (wdJ q gate.cross3) a298 a730 (g5EvenOk q gate.crossEven75) a13 a115 a118 a127 a151 a152 (ui4 q gFee pos) (ugJ77_weak q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a367 a737
  ·exact uB6H (z:=q) ⟨⟨a28,a293⟩,(qES q band)⟩ (wdJ q gate.cross3) a298 a730 (g5EvenOk q gate.crossEven75) a13 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugJ77_weak q bad) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a367 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6I (z:=q) a9 a18 a20 a28 a115 a118 a122 a127 a129 a130 a134 a139 a151 a152 (ui4 q gFee pos) (ugC q bad) a294 a298 a302 a320 (ubz q pos) a327 a330 a331 a337 a346 a348 a367 a535 a557 a730 a1126 a1080 a1001 a1011
  ·exact uB6J (z:=q) a9 a18 a20 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugC q bad) a293 a294 a298 a302 a320 a327 a337 a341 a346 a348 a367 a535 a557 a730 a1126 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6K (z:=q) a307 a346 a557 a737 (qDP q (by simpa only [q,wcc] using prices)) a13 a28 a127 a130 a134 a151 a152 (ui4 q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a345 a348 a350 a486 a535 a730 a868
  ·exact uB6L (z:=q) a127 a134 a307 a346 a557 (qDP q (by simpa only [q,wcc] using prices)) a13 a28 a130 a140 a151 a152 (ui5 q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a345 a348 a350 a486 a535 a730 a737 a868
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtm (z:=q) a115 a118 a298 a320 (qDP q (by simpa only [q,wcc] using prices)) a10 a19 a28 a127 a130 a134 a151 a152 (ui4 q gFee pos) (ugB q bad) a294 a302 (ubz q pos) a327 a337 a346 a347 a348 a349 a350 a535 a730
  ·exact uBtn (z:=q) a298 a320 (qDP q (by simpa only [q,wcc] using prices)) a10 a19 a28 a127 a130 a134 a140 a151 a152 (ui5 q gFee neg) (ugB q bad) a294 a302 a327 a333 a337 a346 a347 a348 a349 a350 a535 a730
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6M (z:=q) ⟨⟨⟨(g3variation q bad).2.2,a327⟩,⟨a298,a134⟩⟩,⟨⟨a139,a129⟩,⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩⟩ a122 a330 (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) a130 a1001 a1080 a18 a28 a730 (xCk q (by simpa only [q,wcc] using prices)) (zSZ q (by simpa only [q,wcc] using spduo)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 a20 a115 a118 a127 a151 a152 (ui4 q gFee pos) (wfc q b.n3 badx23) (wet q b.n3 badx6) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a346 a348 a349 a557 a564
  ·exact uB6N (z:=q) ⟨⟨⟨⟨a20,a28⟩,⟨(g3variation q bad).2.2,⟨(zSZ q (by simpa only [q,wcc] using spduo)),a331⟩⟩⟩,⟨⟨a348,a127⟩,⟨a130,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨a337,a320⟩,⟨a294,⟨a302,a349⟩⟩⟩,⟨⟨a298,⟨a151,a152⟩⟩,⟨(ui5 q gFee neg),⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩⟩⟩⟩
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6O (z:=q) a307 a13 a28 a127 a130 a134 a151 a152 (ui4 q gFee pos) (ugj q badL) a294 a300 a302 a320 (ubz q pos) a327 a337 a345 a348 a349 a486 a730 a737
  ·exact uB6P (z:=q) (wdJ q gate.cross3) a307 (qDP q (by simpa only [q,wcc] using prices)) (xCk q (by simpa only [q,wcc] using prices)) (Ffj q (by simpa only [q,wcc] using prices)) a13 a28 a130 a140 a151 a152 (ui5 q gFee neg) (ugj q badL) a294 a300 a302 a320 a327 a333 a337 a345 a348 a349 a486 a730 a737 a868
theorem uCYP {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 128 d C S74->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 128 d C->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a28:=wmW q fine128
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a151:=umS q cut
 have a152:=uoQ q mn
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
 have a367:=qAG q duo
 have a379:=xOV q duo
 have a674:=uAxN q duo
 have a689:=uAxU q duo
 have a730:=VX7 q duo
 have a812:=uAyK q duo
 have a868:=FcO q prices
 have a962:=jPX q prices
 have a966:=uml q geo.tr.1
 have a969:=jvi q band
 have a970:=u0O q band
 have a986:=u4T q geo.tr.1
 have a994:=uww q geo.tr.2
 have a1000:=uAep q band
 have a1021:=VGI q band
 have a1026:=uAeq q band
 have a1040:=uAvU q band
 have a1041:=uCE5 q band
 have a1042:=uCE6 q band
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvY (z:=q) (wcX q gate.crossFour73) a349 a350 (zgN q prices) (qDP q prices) a293 a341 a1041 a9 a10 a19 a28 a115 a117 a126 a151 a152 (ui4 q gFee pos) (ugD q bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a337 a348 a730 a868
  ·exact uBvZ (z:=q) (wcX q gate.crossFour73) a349 a350 (zgN q prices) (qDP q prices) a293 a341 a1041 a9 a10 a19 a28 a115 a117 a125 a126 a133 a151 a152 (ui5 q gFee neg) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a337 a348 a730 a868
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBva (z:=q) a19 a115 a118 a127 a130 a151 a152 (ui4 q gFee pos) (ugb q bad) a294 a298 a302 a307 a320 a331 a337 a349 a350 a730
  ·exact uBvb (z:=q) a19 a115 a118 a127 a130 a133 a151 a152 (ui5 q gFee neg) (ugb q bad) a294 a298 a302 a304 a307 a320 a327 a337 a349 a350 a730
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvc (z:=q) a348 (uqA q b.hz) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (XjC q duo rfl) (uiy q b.r0) a327 (VhE q prices) (zgN q prices) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) a966 (wio q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) tp75),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) tp75),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z =>exact (Or.inr ⟨(zDs q J75 jf75 jp75),(zDx q J75 jf75 jp75)⟩)) a19 a28 a115 a118 a122 a127 a130 a151 a152 (ui4 q gFee pos) a293 a294 a297 a298 a302 a307 a320 (ubz q pos) a330 a331 a332 a337 a346 a349 a350 a367 a379 a674 a689 a730 a812 a962 a1040 a1041 a1000 a970 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBvd (z:=q) ⟨⟨⟨⟨⟨⟨⟨a689,a674⟩,⟨a19,a28⟩⟩,⟨⟨a379,a962⟩,⟨a868,a327⟩⟩⟩,⟨⟨⟨a307,a331⟩,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨⟨a320,a294⟩,⟨a302,a349⟩⟩,⟨⟨a298,a293⟩,⟨(uiy q b.r0),a151⟩⟩⟩,⟨⟨⟨a152,(uqA q b.hz)⟩,⟨(ui5 q gFee neg),(qDP q prices)⟩⟩,⟨⟨a367,(by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT])⟩,⟨(zgN q prices),a730⟩⟩⟩⟩⟩,a1042⟩,⟨(uhm q ⟨ht,bad⟩),⟨(wqu q band),(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) tp75),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) tp75),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z =>exact (Or.inr ⟨(zDs q J75 jf75 jp75),(zDx q J75 jf75 jp75)⟩))⟩⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=wef q failB
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a367:=qAG q duo
   have a379:=xOV q duo
   have a674:=uAxN q duo
   have a689:=uAxU q duo
   have a730:=VX7 q duo
   have a812:=uAyK q duo
   have a879:=uAyp q duo
   have a962:=jPX q prices
   have a1043:=uCE7 q band
   have a1044:=uCE8 q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBve (z:=q) ⟨⟨⟨⟨⟨⟨⟨a689,⟨a674,(wiC q bad3)⟩⟩,⟨(wjt q bad4),⟨(wg9 q bad6),(whI q bad7)⟩⟩⟩,⟨⟨a812,⟨a379,(xHS q bad11)⟩⟩,⟨a879,⟨a962,a327⟩⟩⟩⟩,⟨⟨⟨a307,⟨a331,a348⟩⟩,⟨(ueR q b.p17),⟨a115,a118⟩⟩⟩,⟨⟨a337,⟨a320,a294⟩⟩,⟨⟨(ueC q b.p14),(ubz q pos)⟩,⟨(g5ofgmove_tn q r.tn),a293⟩⟩⟩⟩⟩,⟨⟨⟨⟨(g5ofgplain_r0 q b.r0),⟨a133,a151⟩⟩,⟨(ufd q r.ha),⟨(ufe q r.sn),a126⟩⟩⟩,⟨⟨a117,⟨a125,a285⟩⟩,⟨⟨(ug9 q b.p12),a312⟩,⟨a306,a152⟩⟩⟩⟩,⟨⟨⟨(uiN q b.p16),⟨(ujf q b.p13),a295⟩⟩,⟨a296,⟨(g5ofgmove_r7 q r.r7),(wix q failB)⟩⟩⟩,⟨⟨(ui4 q gFee pos),⟨(by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]),(g5ofgmove_r5 q r.r5)⟩⟩,⟨⟨(g5ofgboostT q boostT),(by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg])⟩,⟨(zgN q prices),a730⟩⟩⟩⟩⟩⟩,(u0O q band)⟩,⟨(uCE6 q band),⟨(uml q geo.tr.1),(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) tp75),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) tp75),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z =>exact (Or.inr ⟨(zDs q J75 jf75 jp75),(zDx q J75 jf75 jp75)⟩))⟩⟩⟩
   ·exact uBvf (z:=q) (wix q failB) (udt q b.n3) (wiC q bad3) (ugu q r.ht) (ufd q r.ha) (ufe q r.sn) a349 (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (whI q bad7) (uqA q b.hz) (ug5 q rfl) (XjC q duo rfl) (ueC q b.p14) (u0O q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) tp75),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(wzR q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(wzI q T75 (by dsimp only [q];linarith only[tc75]) tp75),(wzJ q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z =>exact (Or.inr ⟨(zDs q J75 jf75 jp75),(zDx q J75 jf75 jp75)⟩)) (zgN q prices) (u0O q band) (VGI q band) (xg1 q band) (wjt q bad4) (wg9 q bad6) a17 a115 a117 a118 a125 a126 a133 a151 a152 (ui5 q gFee neg) a285 a293 a294 a295 a296 a306 a307 a312 a320 a327 a331 a337 a348 a367 a379 a674 a689 a730 a812 a879 a962 a1044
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
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a367:=qAG q duo
   have a730:=VX7 q duo
   have a879:=uAyp q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvg (z:=q) a17 a19 a43 a115 a117 a125 a126 a133 a151 a152 (ui4 q gFee pos) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a348 a367 a730 a879
   ·exact uBvh (z:=q) a17 a19 a43 a115 a117 a125 a126 a133 a151 a152 (ui5 q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a348 a367 a730 a879
theorem uDfd {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 16 d C S74->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 16 d C->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a132:=uuD q mn
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a147:=VJ0 q mFee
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
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a456:=uCIk q (by simpa only [q,wcc] using duo)
 have a623:=FHn q (by simpa only [q,wcc] using duo) rfl
 have a834:=XkI q (by simpa only [q,wcc] using duo)
 have a848:=VTf q (by simpa only [q,wcc] using duo)
 have a932:=FZY q (by simpa only [q,wcc] using duo)
 have a1045:=uAvV q band
 have a1127:=uCF4 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6Q (z:=q) a19 a115 a118 a127 a130 a131 a132 a147 (ujJ q gFee pos) (ugS q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a348 a350 a456 a834 a848 a932 a1045
  ·exact uB6R (z:=q) a19 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugS q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a341 a348 a350 a456 a834 a848 a932 a1045
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6S (z:=q) a9 a20 a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) (uf9 q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a348 a349 a623 a848
  ·exact uB6T (z:=q) a9 a20 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (uf9 q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a348 a349 a623 a848
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6U (z:=q) a12 (weX q bad) a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) a293 a294 a298 a302 a307 a320 a331 a337 a346 a348 a350 a623 a848 a932
  ·exact uB6V (z:=q) a12 (weX q bad) a115 a118 a127 a130 a131 a147 (ujK q gFee neg) a293 a294 a302 a307 a320 a331 a337 a346 a348 a350 a456 a623 a848 a932
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6W (z:=q) a19 a20 a115 a118 a127 a130 a131 a132 a147 (ujJ q gFee pos) (ugA q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a348 a350 a456 a834 a848 a932 a1127
  ·exact uB6X (z:=q) a19 a20 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugA q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a341 a348 a350 a456 a834 a848 a932 a1045
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6Y (z:=q) a9 a20 a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) (ugL q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a348 a623 a848 a932
  ·exact uB6Z (z:=q) a9 a20 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugL q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a348 a623 a848 a932
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6a (z:=q) a12 a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) (ugK77_weak q bad) a293 a294 a302 a307 a320 a331 a337 a346 a348 a350 a456 a623 a848 a932
  ·exact uB6b (z:=q) a12 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugK77_weak q bad) a293 a294 a302 a307 a320 a331 a337 a346 a348 a350 a456 a623 a848 a932
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6c (z:=q) a10 a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) (ugJ77_weak q bad) a293 a294 a298 a302 a307 a320 a331 a337 a346 a348 a350 a623 a848 a932
  ·exact uB6d (z:=q) a10 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugJ77_weak q bad) a293 a294 a298 a302 a307 a320 a331 a337 a346 a348 a350 a623 a848 a932
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6e (z:=q) a19 a115 a118 a127 a130 a131 a132 a147 (ujJ q gFee pos) (ugC q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a348 a350 a456 a834 a848 a932 a1045
  ·exact uB6f (z:=q) a19 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugC q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a341 a348 a350 a456 a834 a848 a932 a1045
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6g (z:=q) a9 (wcX q gate.crossFour73) a115 a118 a127 a130 a131 a132 a134 a147 (ujJ q gFee pos) (ugE q bad) a294 a298 a302 a307 a320 a327 a337 a346 a348 a623 a848 a932
  ·exact uB6h (z:=q) a9 (wcX q gate.crossFour73) a115 a118 a127 a130 a131 a132 a134 a147 (ujK q gFee neg) (ugE q bad) a294 a298 a302 a307 a320 a327 a337 a346 a348 a623 a848 a932
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBto (z:=q) a19 a115 a118 a127 a130 a131 a132 a147 (ujJ q gFee pos) (ugB q bad) a294 a300 a302 a307 (ubz q pos) a331 a337 a348 a456 a848 a932
  ·exact uBtp (z:=q) a19 a127 a130 a131 a132 a134 a140 a147 (ujK q gFee neg) (ugB q bad) a294 a300 a302 a307 a320 a327 a333 a337 a348 a456 a848 a932
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6i (z:=q) (g3variation q bad).2.2 (xOJ q (by simpa only [q,wcc] using duo)) a130 a19 a293 a456 a932 a298 a834 a1045 a9 a20 a115 a118 a127 a131 a132 a147 (ujJ q gFee pos) (wet q b.n3 badx6) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a346 a348 a349 a623 a848
  ·exact uB6j (z:=q) (g3variation q bad).2.2 (xOJ q (by simpa only [q,wcc] using duo)) a19 a456 a932 a131 a298 a834 a1045 a9 a20 a115 a118 a127 a130 a147 (ujK q gFee neg) (wet q b.n3 badx6) a293 a294 a300 a302 a307 a320 a331 a337 a341 a346 a348 a349 a623 a848
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6k (z:=q) a10 a115 a118 a127 a130 a131 a132 a147 (ujJ q gFee pos) (umf q badR) a294 a302 a307 a320 a331 a337 a346 a348 a350 a623 a834 a848 a932
  ·exact uB6l (z:=q) a10 a115 a118 a127 a130 a131 a132 a134 a147 (ujK q gFee neg) (umf q badR) a294 a302 a307 a320 a327 a337 a346 a348 a350 a623 a834 a848 a932
theorem uCYQ {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 16 d C S74->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 16 d C->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=wii q gate.cross15
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a19:=wdN q gate.short41b
 have a35:=wr6 q fit.volume
 have a43:=wkr q fit.area
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a133:=ueE q r.r6
 have a147:=VJ0 q mFee
 have a284:=unh q r.bn
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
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
 have a624:=uAw4 q duo
 have a626:=uAw6 q duo
 have a834:=XkI q duo
 have a848:=VTf q duo
 have a932:=FZY q duo
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvi (z:=q) a9 a10 (wcX q gate.crossFour73) a35 a115 a117 a125 a126 a131 a133 a147 (ujJ q gFee pos) (ugD q bad) a293 a294 a301 a302 a307 a320 a327 a337 a348 a834 a932
  ·exact uBvj (z:=q) a9 a10 a35 a115 a117 a125 a126 a131 a133 a147 (ujK q gFee neg) (ugD q bad) a293 a294 a301 a302 a305 a307 a313 a320 a327 a337 a348 a834 a932
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvk (z:=q) a346 (FHn q duo rfl) a8 a19 a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) (ugb q bad) a293 a294 a302 a307 a320 a331 a337 a349 a350 a624 a834 a848
  ·exact uBvl (z:=q) a346 (FHn q duo rfl) a8 a19 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugb q bad) a293 a294 a302 a307 a320 a331 a337 a349 a350 a624 a834 a848
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvm (z:=q) (wdJ q gate.cross3) (qzG q duo) a19 a302 a307 a8 (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (FHn q duo rfl) (qAo q duo) a10 a43 a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) a284 a293 a294 a297 a298 a320 a331 a337 a346 a348 a624 a626 a834 a848 (u18 q ⟨ht,bad⟩)
  ·exact uBvn (z:=q) (wdJ q gate.cross3) (qzG q duo) a19 a302 a307 a8 (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (FHn q duo rfl) (qAo q duo) a10 a43 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) a284 a293 a294 a297 a298 a320 a331 a337 a346 a348 a624 a626 a834 a848 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a9:=wg1 q gate.crossPlus73
   have a10:=wei q gate.crossFour68
   have a17:=wef q failB
   have a115:=udf q b.p15
   have a116:=Fsq q r.hb
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a131:=up9 q cut
   have a132:=uuD q mn
   have a133:=ueE q r.r6
   have a147:=VJ0 q mFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a302:=udy q r.un
   have a304:=ujs q r.ixn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a624:=uAw4 q duo
   have a626:=uAw6 q duo
   have a834:=XkI q duo
   have a848:=VTf q duo
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvo (z:=q) ⟨⟨⟨⟨⟨⟨(wnp q bad5),a10⟩,⟨(wcX q gate.crossFour73),⟨a17,(wdN q gate.short41b)⟩⟩⟩,⟨⟨(zdH q bad0),(wii q gate.cross15)⟩,⟨a9,⟨(qzG q duo),(zeg q bad9)⟩⟩⟩⟩,⟨⟨⟨a327,a307⟩,⟨(ud3 q b.p8),⟨a348,(ueo q b.p11)⟩⟩⟩,⟨⟨(ueR q b.p17),⟨a115,(udr q b.p10)⟩⟩,⟨(udt q b.n3),⟨a337,(udX q b.p9)⟩⟩⟩⟩⟩,⟨⟨⟨⟨a294,a302⟩,⟨(ubz q pos),⟨a293,a133⟩⟩⟩,⟨⟨a126,⟨a125,a285⟩⟩,⟨a312,⟨a306,a131⟩⟩⟩⟩,⟨⟨⟨(by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]),(ugu q r.ht)⟩,⟨a296,⟨a132,(wix q failB)⟩⟩⟩,⟨⟨(ujJ q gFee pos),⟨(xc8 q prices),(xQq q prices)⟩⟩,⟨a147,⟨a848,(FZY q duo)⟩⟩⟩⟩⟩⟩,⟨(zKT q band),(g5bandg5D198 q band)⟩⟩
   ·exact uBvp (z:=q) ⟨⟨⟨⟨⟨⟨(wnp q bad5),a10⟩,⟨(wcX q gate.crossFour73),⟨a17,(wdN q gate.short41b)⟩⟩⟩,⟨⟨(zdH q bad0),(wii q gate.cross15)⟩,⟨a9,⟨(qzG q duo),(zeg q bad9)⟩⟩⟩⟩,⟨⟨⟨a327,a307⟩,⟨(ud3 q b.p8),⟨a348,(ueo q b.p11)⟩⟩⟩,⟨⟨(ueR q b.p17),⟨a115,(udr q b.p10)⟩⟩,⟨a337,⟨(udX q b.p9),a294⟩⟩⟩⟩⟩,⟨⟨⟨⟨(ueC q b.p14),a302⟩,⟨a293,⟨a133,a126⟩⟩⟩,⟨⟨a125,⟨a285,a312⟩⟩,⟨a306,⟨a131,(g5ofgfits_range q fit.range)⟩⟩⟩⟩,⟨⟨⟨(by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]),(ugu q r.ht)⟩,⟨a296,⟨a132,(wix q failB)⟩⟩⟩,⟨⟨(ujK q gFee neg),⟨(xc8 q prices),(xQq q prices)⟩⟩,⟨a147,⟨a848,(FZY q duo)⟩⟩⟩⟩⟩⟩,⟨(zKT q band),(g5bandg5D198 q band)⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:=wii q gate.cross15
   have a10:=wei q gate.crossFour68
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a120:=xBX q r.r1
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a131:=up9 q cut
   have a132:=uuD q mn
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a147:=VJ0 q mFee
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a834:=XkI q duo
   have a848:=VTf q duo
   have a932:=FZY q duo
   have a1045:=uAvV q band
   have a1046:=uAvW q
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvq (z:=q) a8 a10 a17 a19 a115 a117 a118 a120 a125 a126 a127 a130 a131 a132 a133 a138 a147 (ujJ q gFee pos) (ugM q bad) a284 a285 a293 a294 a299 a301 a302 a303 a307 a312 a320 a327 a331 a337 a348 a350 a834 a848 a932 a1045 a1046
   ·exact uBvr (z:=q) a8 a10 a17 a19 a115 a117 a118 a125 a126 a127 a130 a131 a133 a147 (ujK q gFee neg) (ugM q bad) a284 a285 a293 a294 a299 a301 a302 a303 a307 a312 a320 a327 a331 a337 a341 a348 a350 a834 a848 a932 a1045
theorem uDfe {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 16 d C S74->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 16 d C->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=wii q gate.cross15
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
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
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a364:=xcX q (by simpa only [q,wcc] using duo)
 have a368:=xiz q (by simpa only [q,wcc] using duo)
 have a369:=qEM q (by simpa only [q,wcc] using duo)
 have a465:=VTZ q (by simpa only [q,wcc] using duo)
 have a502:=uCJC q (by simpa only [q,wcc] using duo) rfl (by norm_num [q])
 have a585:=uCKC q (by simpa only [q,wcc] using duo)
 have a605:=uCKP q (by simpa only [q,wcc] using duo) rfl (by norm_num [q])
 have a610:=uCKS q (by simpa only [q,wcc] using duo) rfl
 have a635:=uCKd q (by simpa only [q,wcc] using spduo) rfl (by norm_num [q])
 have a938:=XnD q (by simpa only [q,wcc] using duo)
 have a981:=uwv q shift
 have a1001:=uqG q geo.tr.1
 have a1005:=uyi q band
 have a1013:=u2A q geo.tr.1
 have a1088:=uAev q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6m (z:=q) ⟨⟨⟨⟨⟨⟨a19,⟨a8,(urw q mFee pos)⟩⟩,⟨⟨a938,a327⟩,⟨a307,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,(ubz q pos)⟩⟩,⟨⟨a298,a293⟩,⟨a134,a122⟩⟩⟩,⟨⟨a131,⟨a332,a139⟩⟩,⟨⟨(ugS q bad),a132⟩,⟨(ujJ q gFee pos),a369⟩⟩⟩⟩⟩,a1001⟩,⟨(qj9 q band),(zUm q band)⟩⟩
  ·let wG941:=(g5NeedG941_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77)
   exact uB6n (z:=q) ⟨⟨⟨⟨⟨(FDv q (by simpa only [q,wcc] using duo)),⟨a8,wG941⟩⟩,⟨(urx q mFee neg),⟨a938,a327⟩⟩⟩,⟨⟨a307,⟨a331,a348⟩⟩,⟨⟨a127,a130⟩,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨a350,⟨a337,a320⟩⟩,⟨a294,⟨a302,a298⟩⟩⟩,⟨⟨a293,⟨a134,a131⟩⟩,⟨⟨(ugS q bad),(ujK q gFee neg)⟩,⟨a465,a369⟩⟩⟩⟩⟩,⟨(g5gG2rankpair76 q (band.g2Rank16 rfl).1),(g5gG2rankuA2fStrict q (band.g2Rank16 rfl).2.2)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6o (z:=q) a293 a298 a938 (ze2 q (by simpa only [q,wcc] using duo)) a369 a1005 a9 a20 a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (uf9 q bad) a294 a300 a302 a307 a320 a331 a337 a345 a348 a368 a502 a585
  ·exact uB6p (z:=q) (uqA q b.hz) a585 (ze2 q (by simpa only [q,wcc] using duo)) a131 a298 a369 a1005 a9 a20 a115 a118 a127 a130 a134 (urx q mFee neg) (ujK q gFee neg) (uf9 q bad) a293 a294 a300 a302 a307 a320 a327 a337 a341 a345 a348 a349 a368 a502
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6q (z:=q) a298 a307 a368 (ze2 q (by simpa only [q,wcc] using duo)) a12 a13 (weX q bad) a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) a294 a302 a320 a331 a337 a345 a348 a350 a364 a369 a465 a605
  ·exact uB6r (z:=q) a298 a307 a368 (ze2 q (by simpa only [q,wcc] using duo)) a12 a13 (weX q bad) a115 a118 a127 a130 a131 a134 (urx q mFee neg) (ujK q gFee neg) a293 a294 a302 a320 a327 a337 a345 a348 a350 a364 a369 a465 a605
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6s (z:=q) a8 a9 a19 a20 a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ugA q bad) a293 a294 a298 a300 a302 a307 a320 (ubz q pos) a331 a337 a346 a348 a368 a369 a610 a938 a1005
  ·exact uB6t (z:=q) ⟨a298,(qj9 q band)⟩ a8 a9 a19 a20 a115 a118 a127 a130 a131 a132 a134 (urx q mFee neg) (ujK q gFee neg) (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a337 a346 a348 a368 a369 a585 a610 a938 a1005
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6u (z:=q) a345 a9 a502 a12 a298 a1005 (ze2 q (by simpa only [q,wcc] using duo)) (wcX q gate.crossFour73) a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ugL q bad) a294 a300 a302 a307 a320 a331 a337 a348 a368 a369 a465 a585
  ·exact uB6v (z:=q) a341 a345 a9 a502 a12 a298 a1005 (ze2 q (by simpa only [q,wcc] using duo)) (wcX q gate.crossFour73) a115 a118 a127 a130 a131 a134 (urx q mFee neg) (ujK q gFee neg) (ugL q bad) a293 a294 a300 a302 a307 a320 a327 a337 a348 a368 a369 a465 a585
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6w (z:=q) a298 a307 a368 (ze2 q (by simpa only [q,wcc] using duo)) a12 a13 a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ugK77_weak q bad) a294 a302 a320 a331 a337 a345 a348 a350 a364 a369 a465 a605
  ·exact uB6x (z:=q) a298 a307 a368 (ze2 q (by simpa only [q,wcc] using duo)) a12 a13 a115 a118 a127 a130 a131 a134 (urx q mFee neg) (ujK q gFee neg) (ugK77_weak q bad) a293 a294 a302 a320 a327 a337 a345 a348 a350 a364 a369 a465 a605
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6y (z:=q) a13 a298 a12 a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ugJ77_weak q bad) a294 a302 a307 a320 a331 a337 a345 a348 a350 a364 a369 a465 a605
  ·exact uB6z (z:=q) a13 a298 a341 a12 a115 a118 a127 a130 a131 a134 (urx q mFee neg) (ujK q gFee neg) (ugJ77_weak q bad) a293 a294 a302 a307 a320 a327 a337 a345 a348 a350 a364 a369 a465 a605
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB60 (z:=q) ⟨⟨⟨⟨⟨a19,a8⟩,⟨(urw q mFee pos),⟨a938,a307⟩⟩⟩,⟨⟨a331,⟨a348,a127⟩⟩,⟨a130,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨a350,⟨a320,a294⟩⟩,⟨a302,⟨(ubz q pos),a298⟩⟩⟩,⟨⟨a293,⟨a131,(ugC q bad)⟩⟩,⟨a132,⟨(ujJ q gFee pos),a369⟩⟩⟩⟩⟩,⟨(g5gG2rankpair76 q (band.g2Rank16 rfl).1),(g5gG2rankuA2fStrict q (band.g2Rank16 rfl).2.2)⟩⟩
  ·let wG955:=(g5NeedG955_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77)
   exact uB61 (z:=q) ⟨⟨⟨⟨⟨a8,⟨wG955.1,wG955.2.1⟩⟩,⟨wG955.2.2,⟨a585,(urx q mFee neg)⟩⟩⟩,⟨⟨a938,⟨a327,a307⟩⟩,⟨a348,⟨a127,a130⟩⟩⟩⟩,⟨⟨⟨a115,⟨a118,a320⟩⟩,⟨a294,⟨a302,a298⟩⟩⟩,⟨⟨a293,⟨a134,a131⟩⟩,⟨⟨(ugC q bad),(ujK q gFee neg)⟩,⟨a465,a369⟩⟩⟩⟩⟩,⟨(qj9 q band),(g5gG2rankpair76 q (band.g2Rank16 rfl).1)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB62 (z:=q) a12 a307 a369 (ze2 q (by simpa only [q,wcc] using duo)) a13 a127 a130 a131 a132 a134 (urw q mFee pos) (ujJ q gFee pos) (ugE q bad) a294 a300 a302 a320 (ubz q pos) a327 a337 a345 a348 a368 a465 a502 a585 a605
  ·exact uB63 (z:=q) a12 a127 a134 a298 a307 a369 (ze2 q (by simpa only [q,wcc] using duo)) (wcX q gate.crossFour73) a13 a130 a131 a132 a140 (urx q mFee neg) (ujK q gFee neg) (ugE q bad) a294 a300 a302 a320 a327 a333 a337 a345 a348 a368 a465 a502 a585 a605
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtq (z:=q) a8 a19 a127 a130 a131 a132 a134 (urw q mFee pos) (ujJ q gFee pos) (ugB q bad) a294 a300 a302 a320 (ubz q pos) a327 a348 a350 a585 a938
  ·exact uBtr (z:=q) a8 a19 a127 a130 a131 a132 a134 a140 (urx q mFee neg) (ujK q gFee neg) (ugB q bad) a294 a300 a302 a320 a327 a333 a348 a350 a585 a938
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB64 (z:=q) (g3variation q bad).2.2 a130 a19 a293 a298 a8 a938 (ze2 q (by simpa only [q,wcc] using duo)) (zKT q band) a9 a20 a115 a118 a127 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (wfc q b.n3 badx23) (wet q b.n3 badx6) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a345 a348 a349 a368 a635
  ·exact uB65 (z:=q) (g3variation q bad).2.2 a307 a585 a8 a938 (FDv q (by simpa only [q,wcc] using duo)) a130 a298 a465 (wet q b.n3 badx6) a131 (ze2 q (by simpa only [q,wcc] using duo)) (zKT q band) a9 a19 a20 a115 a118 a127 a134 (urx q mFee neg) (ujK q gFee neg) a263 (wfc q b.n3 badx23) a293 a294 a300 a302 a320 a327 a331 a337 a341 a345 a348 a349 a368 a635
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB66 (z:=q) a10 a130 a307 a350 a465 a585 a13 a134 a298 a327 (xRc q band) (wcX q gate.crossFour73) a12 a115 a118 a127 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (umf q badR) a294 a300 a302 a320 (ubz q pos) a331 a337 a345 a348 a364 a368 a369 a605
  ·exact uB67 (z:=q) a10 a307 a350 a465 a585 a13 a298 (xRc q band) (wcX q gate.crossFour73) a12 a115 a118 a127 a130 a131 a132 a134 (urx q mFee neg) (ujK q gFee neg) (umf q badR) a294 a300 a302 a320 a327 a337 a345 a348 a364 a368 a369 a605
theorem uCYR {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 16 d C S74->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 16 d C->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=wii q gate.cross15
 have a11:=wcX q gate.crossFour73
 have a19:=wdN q gate.short41b
 have a43:=wkr q fit.area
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
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a364:=xcX q duo
 have a368:=xiz q duo
 have a369:=qEM q duo
 have a465:=VTZ q duo
 have a639:=uAxD q duo
 have a717:=uCLH q duo
 have a823:=uAgI q duo
 have a938:=XnD q duo
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvs (z:=q) a117 a293 (uiY q bound) a304 a305 a313 (ze2 q duo) (wcX q gate.crossFour73) a115 a118 a125 a126 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ugD q bad) a294 a302 a307 a320 (ubz q pos) a331 a337 a348 a349 a368 a369 a465 a717
  ·exact uBvt (z:=q) (ze2 q duo) (wcX q gate.crossFour73) a115 a117 a125 a126 a131 a132 a133 (urx q mFee neg) (ujK q gFee neg) (ugD q bad) a294 a302 a305 a307 a313 a320 a327 a337 a348 a349 a368 a369 a465 a717
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvu (z:=q) a8 a19 a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ugb q bad) a294 a297 a302 a307 a320 a331 a337 a346 a349 a350 a364 a369
  ·exact uBvv (z:=q) a8 a19 a115 a118 a127 a130 a133 (urx q mFee neg) (ujK q gFee neg) (ugb q bad) a293 a294 a297 a302 a304 a307 a320 a327 a337 a341 a346 a349 a350 a364 a369
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvw (z:=q) ⟨⟨⟨⟨⟨(wei q gate.crossFour68),⟨a19,(g5ofgfits_size q fit.size)⟩⟩,⟨⟨a8,a823⟩,⟨(uCKC q duo),(urw q mFee pos)⟩⟩⟩,⟨⟨⟨a938,a364⟩,⟨a307,a331⟩⟩,⟨⟨a127,a130⟩,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨⟨a350,a337⟩,⟨a320,a294⟩⟩,⟨⟨a302,a346⟩,⟨a349,a298⟩⟩⟩,⟨⟨⟨a131,a297⟩,⟨a132,(unh q r.bn)⟩⟩,⟨⟨(ujJ q gFee pos),a368⟩,⟨a465,a369⟩⟩⟩⟩⟩,⟨(uhm q ⟨ht,bad⟩),(g5bandg5D113 q band)⟩⟩
  ·exact uBvx (z:=q) ⟨⟨⟨⟨⟨(wei q gate.crossFour68),⟨a19,(g5ofgfits_size q fit.size)⟩⟩,⟨⟨(g5ofgfits_high q fit.high),a823⟩,⟨(uCKC q duo),(urx q mFee neg)⟩⟩⟩,⟨⟨⟨a364,a327⟩,⟨a307,a127⟩⟩,⟨⟨a130,a115⟩,⟨a118,a350⟩⟩⟩⟩,⟨⟨⟨a337,⟨a320,a294⟩⟩,⟨⟨a341,a302⟩,⟨a349,a298⟩⟩⟩,⟨⟨⟨a293,(uiy q b.r0)⟩,⟨a131,a132⟩⟩,⟨⟨(unh q r.bn),(ujK q gFee neg)⟩,⟨a465,a369⟩⟩⟩⟩⟩,⟨(u18 q ⟨ht,bad⟩),(g5bandg5D113 q band)⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:=wii q gate.cross15
   have a9:=wg1 q gate.crossPlus73
   have a10:=wei q gate.crossFour68
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a20:=wge q gate.wr72
   have a46:=zDC q fit.high
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a131:=up9 q cut
   have a132:=uuD q mn
   have a133:=ueE q r.r6
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a311:=umJ q ln
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a368:=xiz q duo
   have a369:=qEM q duo
   have a465:=VTZ q duo
   have a639:=uAxD q duo
   have a823:=uAgI q duo
   have a938:=XnD q duo
   have a1005:=uyi q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvy (z:=q) a10 a125 a126 a284 a293 a302 a307 a9 (xcX q duo) a465 (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) a19 a369 (zfL q bad2) a117 a20 a368 (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) a1005 (zdH q bad0) a8 a17 a46 a115 a118 a127 a131 a132 a133 (urw q mFee pos) (ujJ q gFee pos) a285 a294 a295 a296 a305 a306 a311 a313 a320 a327 a331 a337 a341 a348 a349 a639 a823 a938
   ·exact uBvz (z:=q) ⟨⟨⟨⟨⟨⟨a10,a17⟩,⟨(zfL q bad2),(zdH q bad0)⟩⟩,⟨⟨a9,a823⟩,⟨(zeg q bad9),⟨(urx q mFee neg),a938⟩⟩⟩⟩,⟨⟨⟨a327,a307⟩,⟨a331,⟨a348,a115⟩⟩⟩,⟨⟨a118,a337⟩,⟨a320,⟨a294,a341⟩⟩⟩⟩⟩,⟨⟨⟨⟨a302,a293⟩,⟨a133,a126⟩⟩,⟨⟨a125,a285⟩,⟨a312,⟨a306,a131⟩⟩⟩⟩,⟨⟨⟨(g5ofgfits_range q fit.range),a303⟩,⟨a301,⟨a295,a296⟩⟩⟩,⟨⟨a132,a284⟩,⟨(ujK q gFee neg),⟨a368,a465⟩⟩⟩⟩⟩⟩,(g5bandg5D113 q band)⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:=wii q gate.cross15
   have a9:=wg1 q gate.crossPlus73
   have a10:=wei q gate.crossFour68
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a43:=wkr q fit.area
   have a115:=udf q b.p15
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
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a369:=qEM q duo
   have a465:=VTZ q duo
   have a823:=uAgI q duo
   have a938:=XnD q duo
   have a1005:=uyi q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBv0 (z:=q) ⟨⟨(qAI q prices),(g5ofgmove_r3 q r.r3)⟩,⟨(g5ofgfits_range q fit.range),(xc8 q prices)⟩⟩ a8 a9 a10 a17 a19 a43 a115 a118 a125 a126 a127 a130 a131 a132 a133 (urw q mFee pos) (ujJ q gFee pos) (ugM q bad) a284 a285 a293 a294 a299 a302 a303 a306 a307 a312 a320 (ubz q pos) a327 a331 a348 a350 a369 a823 a938 a1005
   ·exact uBv1 (z:=q) ⟨⟨(qAI q prices),⟨(g5ofgmove_ha q r.ha),(g5ofgmove_sn q r.sn)⟩⟩,⟨(g5ofgmove_r3 q r.r3),⟨(g5ofgfits_range q fit.range),(xc8 q prices)⟩⟩⟩ a10 a17 a19 a43 a115 a118 a125 a126 a127 a130 a131 a133 (urx q mFee neg) (ujK q gFee neg) (ugM q bad) a284 a285 a293 a294 a299 a302 a303 a306 a307 a312 a320 a327 a331 a348 a350 a369 a465 a823 a1005
end ProximityPrize.SubmissionBinaryLower.ucl
