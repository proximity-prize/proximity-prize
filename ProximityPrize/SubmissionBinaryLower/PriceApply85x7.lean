import ProximityPrize.SubmissionBinaryLower.G5Work77Bridge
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
theorem uDfk {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 256 d C S74->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 256 d C->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a29:=wm1 q fine256
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a160:=um2 q cut
 have a161:=upi q mn
 have a275:=ury q ri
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
 have a374:=zeQ q (by simpa only [q,wcc] using prices)
 have a376:=zjM q (by simpa only [q,wcc] using prices)
 have a387:=xWo q (by simpa only [q,wcc] using prices)
 have a442:=FBk q (by simpa only [q,wcc] using spduo)
 have a738:=VHU q (by simpa only [q,wcc] using prices)
 have a798:=zo3 q (by simpa only [q,wcc] using prices)
 have a886:=XlU q (by simpa only [q,wcc] using prices)
 have a935:=xza q (by simpa only [q,wcc] using prices)
 have a1001:=uqG q geo.tr.1
 have a1087:=VBz q band
 have a1099:=uvs q geo.tr.1
 have a1111:=u0M q geo.tr.2
 have a1128:=uAex q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBme (z:=q) a19 a29 a115 a118 a127 a130 a160 a161 (ujL q gFee pos) (ugS q bad) a294 a302 a307 a320 a331 a337 a348 a350 a387 a798
  ·exact uBmf (z:=q) a19 a29 a115 a118 a127 a130 a134 a160 a161 (ujM q gFee neg) (ugS q bad) a294 a302 a307 a320 a327 a337 a348 a350 a387 a798
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmh (z:=q) a18 a1111 a1128 (wio q geo.tr.2) a20 a29 a115 a118 a127 a130 a160 a161 (ujL q gFee pos) (uf9 q bad) a293 a294 a298 a302 a320 (ubz q pos) a330 a331 a337 a341 a348 a349 a374 a376 a886 a935 a1128 a1087 a1099 a1111
  ·let wG1041:=(g5NeedG1041_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77)
   exact uBmi (z:=q) ⟨⟨⟨⟨⟨a29,wG1041⟩,⟨a886,⟨a327,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,a349⟩⟩,⟨a298,⟨a134,a160⟩⟩⟩,⟨⟨a161,⟨(uf9 q bad),(ujM q gFee neg)⟩⟩,⟨a935,⟨a374,a376⟩⟩⟩⟩⟩,a1128⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmj (z:=q) ⟨(qie q (by simpa only [q,wcc] using duo)),(xU9 q (by simpa only [q,wcc] using duo))⟩ (wdJ q gate.cross3) a130 a298 a330 a1001 a1111 (g5EvenOk q gate.crossEven75) a13 (weX q bad) a115 a118 a127 a160 a161 (ujL q gFee pos) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a738 a798
  ·exact uBmk (z:=q) (wdJ q gate.cross3) (qie q (by simpa only [q,wcc] using duo)) a13 (weX q bad) a115 a118 a127 a130 a134 a160 a161 (ujM q gFee neg) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a738 a798
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBml (z:=q) ⟨⟨⟨(wg1 q gate.crossPlus73),⟨(zJM q (by simpa only [q,wcc] using prices)),a130⟩⟩,⟨(g5ofgplain_hz q b.hz),⟨a374,a376⟩⟩⟩,(zIs q band)⟩ a18 a20 a29 a115 a118 a127 a160 a161 (ujL q gFee pos) (ugA q bad) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a348 a798 a935
  ·exact uBmm (z:=q) ⟨⟨⟨⟨⟨a20,⟨a29,(wg1 q gate.crossPlus73)⟩⟩,⟨(zJM q (by simpa only [q,wcc] using prices)),⟨a327,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,a298⟩⟩,⟨a134,⟨a160,a161⟩⟩⟩,⟨⟨(ugA q bad),⟨a798,(g5ofgplain_hz q b.hz)⟩⟩,⟨⟨(ujM q gFee neg),a935⟩,⟨a374,a376⟩⟩⟩⟩⟩,(zIs q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmn (z:=q) (wdJ q gate.cross3) a298 a376 a374 a1128 (wcX q gate.crossFour73) a13 a29 a115 a118 a127 a130 a160 a161 (ujL q gFee pos) (ugL q bad) a294 a302 a307 a320 a331 a337 a348 a349 a886 a935
  ·exact uBmo (z:=q) (wdJ q gate.cross3) a298 a376 a374 a1128 (wcX q gate.crossFour73) a13 a29 a115 a118 a127 a130 a134 a160 a161 (ujM q gFee neg) (ugL q bad) a294 a302 a307 a320 a327 a337 a348 a349 a886 a935
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmp (z:=q) ⟨⟨⟨⟨⟨a13,⟨a29,(qie q (by simpa only [q,wcc] using duo))⟩⟩,⟨a331,⟨a348,a127⟩⟩⟩,⟨⟨a115,⟨a118,a350⟩⟩,⟨a337,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨a302,⟨(ubz q pos),a300⟩⟩,⟨a349,⟨a298,a160⟩⟩⟩,⟨⟨a161,⟨(ugK77_weak q bad),a798⟩⟩,⟨(ujL q gFee pos),⟨(xRO q (by simpa only [q,wcc] using duo)),a738⟩⟩⟩⟩⟩,(zIs q band)⟩
  ·exact uBmq (z:=q) ⟨⟨⟨⟨⟨⟨a13,⟨a29,(FWQ q (by simpa only [q,wcc] using duo))⟩⟩,⟨⟨(zJM q (by simpa only [q,wcc] using prices)),(qie q (by simpa only [q,wcc] using duo))⟩,⟨a327,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,a300⟩⟩,⟨⟨a349,a293⟩,⟨a134,a160⟩⟩⟩,⟨⟨⟨a161,(ugK77_weak q bad)⟩,⟨a798,(ujM q gFee neg)⟩⟩,⟨⟨(xRO q (by simpa only [q,wcc] using duo)),(xQd q (by simpa only [q,wcc] using duo))⟩,⟨a374,a738⟩⟩⟩⟩⟩,⟨a1128,(by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (2560+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (2560+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76])⟩⟩,⟨(g5EvenOk q gate.crossEven75),⟨(zIs q band),(xSh q band)⟩⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBms (z:=q) ⟨⟨⟨⟨⟨a13,⟨a29,(zJM q (by simpa only [q,wcc] using prices))⟩⟩,⟨(qie q (by simpa only [q,wcc] using duo)),⟨a331,a348⟩⟩⟩,⟨⟨a127,⟨a115,a118⟩⟩,⟨a350,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,(ubz q pos)⟩⟩,⟨a300,⟨a298,a160⟩⟩⟩,⟨⟨a161,⟨(ugJ77_weak q bad),a798⟩⟩,⟨(ujL q gFee pos),⟨(xRO q (by simpa only [q,wcc] using duo)),a738⟩⟩⟩⟩⟩,(zIs q band)⟩
  ·exact uBmt (z:=q) ⟨⟨⟨⟨⟨a13,⟨a29,(zJM q (by simpa only [q,wcc] using prices))⟩⟩,⟨(qie q (by simpa only [q,wcc] using duo)),⟨a327,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,a300⟩⟩,⟨a298,⟨a293,a134⟩⟩⟩,⟨⟨a160,⟨a161,(ugJ77_weak q bad)⟩⟩,⟨⟨a798,(ujM q gFee neg)⟩,⟨(xRO q (by simpa only [q,wcc] using duo)),a738⟩⟩⟩⟩⟩,(zIs q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmu (z:=q) a118 a29 a341 a1087 a1099 a1111 a1128 a20 a122 a127 a130 a160 a161 (ujL q gFee pos) (ugC q bad) a294 a298 a302 a307 a320 (ubz q pos) a330 a331 a332 a337 a348 a798 a1001
  ·exact uBmv (z:=q) a374 (zJM q (by simpa only [q,wcc] using prices)) (xQd q (by simpa only [q,wcc] using duo)) a331 (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (2560+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (2560+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) a20 a29 a115 a118 a127 a130 a134 a160 a161 (ujM q gFee neg) (ugC q bad) a293 a294 a298 a302 a320 a327 a337 a341 a348 a798 a1128 a1087
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmw (z:=q) a13 a29 a127 a130 a134 a160 a161 (ujL q gFee pos) (ugE q bad) a275 a294 a302 a307 a320 (ubz q pos) a327 a337 a348 a350 a738 a935
  ·exact uBmx (z:=q) a13 a29 a127 a130 a134 a140 a160 a161 (ujM q gFee neg) (ugE q bad) a275 a294 a302 a307 a320 a327 a333 a337 a348 a350 a738 a935
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtx (z:=q) a19 a29 a115 a118 a127 a130 a134 a160 a161 (ujL q gFee pos) (ugB q bad) a294 a302 a320 a327 a337 a348 a349 a350 a886 a935
  ·exact uBty (z:=q) a19 a29 a127 a130 a134 a140 a160 a161 (ujM q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a337 a348 a349 a350 a886 a935
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmy (z:=q) ⟨⟨a20,a886⟩,⟨a130,⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩⟩ a29 (wg1 q gate.crossPlus73) a935 (zST q (by simpa only [q,wcc] using spduo)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a18 a115 a118 a127 a160 a161 (VVs q mFee pos) (ujL q gFee pos) (wfc q b.n3 badx23) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a349 a376 a442
  ·exact uBmz (z:=q) ⟨⟨a20,a886⟩,⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩ a29 (wg1 q gate.crossPlus73) a935 (zST q (by simpa only [q,wcc] using spduo)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a18 a115 a118 a127 a130 a160 a161 (VGt q mFee neg) (ujM q gFee neg) (wfc q b.n3 badx23) a294 a298 a302 a307 a320 a331 a337 a341 a348 a349 a376 a442
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm0 (z:=q) a13 a29 a127 a130 a134 a160 a161 (ujL q gFee pos) (ugj q badL) a294 a302 a307 a320 (ubz q pos) a327 a337 a348 a349 a350 a738 a935
  ·exact uBm1 (z:=q) a13 a29 a127 a130 a134 a140 a160 a161 (ujM q gFee neg) (ugj q badL) a294 a302 a307 a320 a327 a333 a337 a348 a349 a350 a738 a935
theorem uCYX {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 256 d C S74->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 256 d C->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have a160:=um2 q cut
 have a161:=upi q mn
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
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a374:=zeQ q prices
 have a376:=zjM q prices
 have a466:=uAwW q duo
 have a580:=uCJ7 q duo
 have a798:=zo3 q prices
 have a871:=uCL1 q duo
 have a886:=XlU q prices
 have a899:=uAgf q duo
 have a916:=uAy2 q duo
 have a918:=uCL6 q duo
 have a935:=xza q prices
 have a955:=uAzJ q prices
 have a987:=jTT q geo.tr.2
 have a1001:=uqG q geo.tr.1
 have a1013:=u2A q geo.tr.1
 have a1050:=FQt q band
 have a1051:=uCFB q geo.tr.2
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtn (z:=q) (wcX q gate.crossFour73) a376 (qRY q prices) a374 a1050 a10 a19 a29 a115 a117 a126 a160 a161 (ujL q gFee pos) (ugD q bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a337 a348 a349 a350 a935
  ·exact uAto (z:=q) (wcX q gate.crossFour73) a376 (qRY q prices) a374 a1050 a10 a19 a29 a115 a117 a125 a126 a133 a160 a161 (ujM q gFee neg) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a337 a348 a349 a350 a935
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtp (z:=q) a19 a29 a115 a118 a127 a130 a160 a161 (ujL q gFee pos) (ugb q bad) a294 a298 a302 a307 a320 a331 a337 a349 a350 a935
  ·exact uAtq (z:=q) a19 a29 a115 a118 a127 a130 a133 a160 a161 (ujM q gFee neg) (ugb q bad) a294 a297 a298 a304 a307 a320 a327 a337 a346 a349 a350 a935
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwf (z:=q) ⟨⟨⟨⟨⟨⟨⟨a955,a916⟩,⟨a19,a29⟩⟩,⟨⟨a580,a918⟩,⟨a899,⟨(VVs q mFee pos),(qBj q duo)⟩⟩⟩⟩,⟨⟨⟨a307,a331⟩,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,⟨a337,a320⟩⟩⟩⟩⟩,⟨⟨⟨⟨a294,a302⟩,⟨(ubz q pos),a346⟩⟩,⟨⟨a349,a298⟩,⟨a160,⟨a122,a161⟩⟩⟩⟩,⟨⟨⟨a330,a332⟩,⟨a297,(uoP q b.r1)⟩⟩,⟨⟨a798,(ujL q gFee pos)⟩,⟨a935,⟨a114,a376⟩⟩⟩⟩⟩⟩,a1050⟩,⟨a1001,(utf q ⟨ht,bad⟩)⟩⟩
  ·exact uBwg (z:=q) ⟨⟨⟨⟨⟨⟨a955,a916⟩,⟨a19,a29⟩⟩,⟨⟨a580,a918⟩,⟨(VGt q mFee neg),a899⟩⟩⟩,⟨⟨⟨(qBj q duo),a327⟩,⟨a307,a127⟩⟩,⟨⟨a130,a115⟩,⟨a118,a350⟩⟩⟩⟩,⟨⟨⟨⟨a337,a320⟩,⟨a294,a302⟩⟩,⟨⟨a346,a349⟩,⟨a298,a293⟩⟩⟩,⟨⟨⟨(uiy q b.r0),a160⟩,⟨a161,a297⟩⟩,⟨⟨a798,(ujM q gFee neg)⟩,⟨(xN2 q duo),⟨a935,a376⟩⟩⟩⟩⟩⟩,⟨a1050,(utf q ⟨ht,bad⟩)⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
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
   have a17:=wef q failB
   have a29:=wm1 q fine256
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
   have a160:=um2 q cut
   have a161:=upi q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a330:=uiN q b.p16
   have a331:=ud3 q b.p8
   have a332:=ujf q b.p13
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a376:=zjM q prices
   have a466:=uAwW q duo
   have a552:=uCJl q duo
   have a899:=uAgf q duo
   have a916:=uAy2 q duo
   have a935:=xza q prices
   have a955:=uAzJ q prices
   have a1001:=uqG q geo.tr.1
   have a1050:=FQt q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwh (z:=q) ⟨⟨⟨⟨⟨⟨⟨a955,a916⟩,⟨a17,⟨a29,(wjt q bad4)⟩⟩⟩,⟨⟨(wg9 q bad6),⟨(whI q bad7),a899⟩⟩,⟨(VVs q mFee pos),⟨(qBj q duo),a331⟩⟩⟩⟩,⟨⟨⟨a348,a130⟩,⟨a115,⟨a118,a350⟩⟩⟩,⟨⟨a337,⟨a320,a294⟩⟩,⟨(ubz q pos),⟨a305,a313⟩⟩⟩⟩⟩,⟨⟨⟨⟨a126,a117⟩,⟨a160,⟨a285,a122⟩⟩⟩,⟨⟨a312,⟨a306,a161⟩⟩,⟨a330,⟨a303,a332⟩⟩⟩⟩,⟨⟨⟨a295,(by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm])⟩,⟨(zo3 q prices),⟨(wix q failB),(ujL q gFee pos)⟩⟩⟩,⟨⟨a121,⟨a935,(by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT])⟩⟩,⟨a114,⟨(zeQ q prices),a376⟩⟩⟩⟩⟩⟩,⟨a1050,(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>exact (Or.inl ⟨⟨(qa6 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(qaS q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(qcN q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(zYv q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(zWu q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d =>exact (Or.inr (Or.inl ⟨(zYt q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(qdK q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(qbd q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z =>exact (Or.inr (Or.inr (qae q J75 jf75 jp75))))⟩⟩,⟨(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>exact (Or.inl ⟨⟨(qBL q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(qDK q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(qBB q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(qy2 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(qCD q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(qBV q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d =>exact (Or.inr (Or.inl (qCd q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z =>exact (Or.inr (Or.inr ⟨⟨(qzZ q J75 jf75 jp75),(qBI q J75 jf75 jp75)⟩,⟨(qyy q J75 jf75 jp75),(qyS q J75 jf75 jp75)⟩⟩))),⟨a1001,(wio q geo.tr.2)⟩⟩⟩
   ·let wG298:=(ex.G298 j l g jn jt jo ln lm gn gm w77)
    exact uBwi (z:=q) ⟨⟨⟨⟨⟨⟨⟨a955,a916⟩,⟨(wiC q bad3),⟨a29,(wjt q bad4)⟩⟩⟩,⟨⟨(wg9 q bad6),(whI q bad7)⟩,⟨wG298.1.2,⟨wG298.2.1,wG298.2.2.1⟩⟩⟩⟩,⟨⟨⟨wG298.2.2.2,(VGt q mFee neg)⟩,⟨a899,⟨(qBj q duo),a327⟩⟩⟩,⟨⟨a331,⟨a115,a118⟩⟩,⟨a350,⟨a337,a320⟩⟩⟩⟩⟩,⟨⟨⟨⟨a294,(ueC q b.p14)⟩,⟨(uf5 q r.tn),⟨(uej q band.cc),a133⟩⟩⟩,⟨⟨a305,⟨a313,a126⟩⟩,⟨a117,⟨a125,a160⟩⟩⟩⟩,⟨⟨⟨a285,a312⟩,⟨a306,⟨a161,a295⟩⟩⟩,⟨⟨(by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]),⟨(zo3 q prices),(ujM q gFee neg)⟩⟩,⟨(wth q bad8),⟨a935,a376⟩⟩⟩⟩⟩⟩,a1050⟩,⟨wG298.1.1,(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>exact (Or.inl ⟨⟨(qBL q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(qDK q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(qBB q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(qy2 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(qCD q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(qBV q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d =>exact (Or.inr (Or.inl (qCd q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z =>exact (Or.inr (Or.inr ⟨⟨(qzZ q J75 jf75 jp75),(qBI q J75 jf75 jp75)⟩,⟨(qyy q J75 jf75 jp75),(qyS q J75 jf75 jp75)⟩⟩)))⟩⟩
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
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a29:=wm1 q fine256
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a161:=upi q mn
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
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a798:=zo3 q prices
   have a899:=uAgf q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwj (z:=q) a17 a19 a29 a115 a117 a125 a126 a160 a161 (VVs q mFee pos) (ujL q gFee pos) (ugM q bad) a284 a285 a294 a299 a302 a303 a307 a312 a320 a331 a337 a348 a350 a798 a899
   ·exact uBwk (z:=q) a17 a19 a29 a115 a117 a125 a126 a133 a160 a161 (VGt q mFee neg) (ujM q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a348 a350 a798 a899
theorem uDfl {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 256 d C S74->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 256 d C->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a29:=wm1 q fine256
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a160:=um2 q cut
 have a161:=upi q mn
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
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a374:=zeQ q (by simpa only [q,wcc] using prices)
 have a376:=zjM q (by simpa only [q,wcc] using prices)
 have a428:=Vr9 q (by simpa only [q,wcc] using duo) rfl
 have a504:=uAwd q (by simpa only [q,wcc] using duo)
 have a738:=VHU q (by simpa only [q,wcc] using prices)
 have a886:=XlU q (by simpa only [q,wcc] using prices)
 have a935:=xza q (by simpa only [q,wcc] using prices)
 have a1087:=VBz q band
 have a1099:=uvs q geo.tr.1
 have a1111:=u0M q geo.tr.2
 have a1128:=uAex q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm3 (z:=q) a298 a348 (zo3 q (by simpa only [q,wcc] using prices)) a19 a29 a115 a118 a127 a130 a160 a161 (ujL q gFee pos) (ugS q bad) a294 a300 a302 a307 a320 a331 a337 a350 a504 a935
  ·exact uBm4 (z:=q) a298 a348 (zo3 q (by simpa only [q,wcc] using prices)) a19 a29 a115 a118 a127 a130 a134 a160 a161 (ujM q gFee neg) (ugS q bad) a294 a300 a302 a307 a320 a327 a337 a350 a504 a935
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm5 (z:=q) a134 a327 (zo3 q (by simpa only [q,wcc] using prices)) a18 a307 a1111 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) a9 a20 a29 a115 a118 a127 a130 a160 a161 (ujL q gFee pos) (uf9 q bad) a293 a294 a298 a300 a302 a320 (ubz q pos) a330 a331 a337 a341 a346 a348 a349 a374 a376 a428 a886 a935 a1128 a1087 a1099 a1111
  ·exact uBm6 (z:=q) (zo3 q (by simpa only [q,wcc] using prices)) a331 a341 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) a9 a20 a29 a115 a118 a127 a130 a134 a160 a161 (ujM q gFee neg) (uf9 q bad) a293 a294 a298 a300 a302 a320 a327 a337 a346 a348 a349 a374 a376 a428 a935 a1128 a1087
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm7 (z:=q) (wdJ q gate.cross3) a330 a130 a298 a1099 a1111 a1128 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) a307 (zo3 q (by simpa only [q,wcc] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 (weX q bad) a115 a118 a127 a160 a161 (ujL q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a374 a504 a738
  ·exact uBm8 (z:=q) ⟨⟨⟨⟨⟨a13,⟨a29,(weX q bad)⟩⟩,⟨(zJM q (by simpa only [q,wcc] using prices)),⟨a327,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨a115,⟨a118,a350⟩⟩⟩⟩,⟨⟨⟨a337,⟨a320,a294⟩⟩,⟨a302,⟨a300,a298⟩⟩⟩,⟨⟨a134,⟨a160,a161⟩⟩,⟨(zo3 q (by simpa only [q,wcc] using prices)),⟨(ujM q gFee neg),a738⟩⟩⟩⟩⟩,⟨a1128,(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩))⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm9 (z:=q) ⟨⟨⟨⟨⟨a20,⟨a29,a9⟩⟩,⟨(zJM q (by simpa only [q,wcc] using prices)),⟨a331,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,(ubz q pos)⟩⟩,⟨a298,⟨a160,a161⟩⟩⟩,⟨⟨(ugA q bad),⟨(zo3 q (by simpa only [q,wcc] using prices)),(uqA q b.hz)⟩⟩,⟨⟨(ujL q gFee pos),a935⟩,⟨a374,a376⟩⟩⟩⟩⟩,(g5bandg5D199 q band)⟩
  ·exact uBnA (z:=q) a20 a293 a331 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) a29 (zo3 q (by simpa only [q,wcc] using prices)) a9 a18 a115 a118 a127 a130 a134 a160 a161 (ujM q gFee neg) (ugA q bad) a294 a298 a302 a307 a320 a327 a337 a346 a348 a428 a504 a935
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnB (z:=q) a29 (zo3 q (by simpa only [q,wcc] using prices)) a293 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) (wdJ q gate.cross3) a935 (zq1 q (by simpa only [q,wcc] using duo)) (wcX q gate.crossFour73) a13 a115 a118 a127 a130 a160 a161 (ujL q gFee pos) (ugL q bad) a294 a298 a302 a307 a320 a331 a337 a346 a348 a376 a428 a504
  ·exact uBnC (z:=q) a29 a293 (zo3 q (by simpa only [q,wcc] using prices)) a331 a341 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) (wdJ q gate.cross3) a935 (zq1 q (by simpa only [q,wcc] using duo)) (wcX q gate.crossFour73) a13 a115 a118 a127 a130 a134 a160 a161 (ujM q gFee neg) (ugL q bad) a294 a298 a302 a307 a320 a327 a337 a346 a348 a376 a428 a504
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnE (z:=q) (zJM q (by simpa only [q,wcc] using prices)) a307 (zo3 q (by simpa only [q,wcc] using prices)) a298 a130 a29 a293 a1087 a1128 (g5EvenOk q gate.crossEven75) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) (wdJ q gate.cross3) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 a115 a118 a127 a160 a161 (ujL q gFee pos) (ugK77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a374 a504 a738
  ·exact uBnF (z:=q) ⟨⟨⟨⟨⟨a13,⟨a29,(zJM q (by simpa only [q,wcc] using prices))⟩⟩,⟨a327,⟨a331,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨a300,⟨a298,a293⟩⟩⟩,⟨⟨a134,⟨a160,a161⟩⟩,⟨⟨(ugK77_weak q bad),(zo3 q (by simpa only [q,wcc] using prices))⟩,⟨(ujM q gFee neg),a738⟩⟩⟩⟩⟩,⟨a1128,(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩))⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnG (z:=q) (zJM q (by simpa only [q,wcc] using prices)) a298 a29 a1128 (g5EvenOk q gate.crossEven75) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) (wdJ q gate.cross3) a307 (zo3 q (by simpa only [q,wcc] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 a115 a118 a127 a160 a161 (ujL q gFee pos) (ugJ77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a374 a504 a738
  ·exact uBnH (z:=q) (zJM q (by simpa only [q,wcc] using prices)) a298 a331 a29 a1128 (g5EvenOk q gate.crossEven75) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) (wdJ q gate.cross3) a307 (zo3 q (by simpa only [q,wcc] using prices)) a13 a115 a118 a127 a130 a134 a160 a161 (ujM q gFee neg) (ugJ77_weak q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a374 a504 a738
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnI (z:=q) a330 a130 a29 a1099 a1111 a1128 a298 (zo3 q (by simpa only [q,wcc] using prices)) a20 a115 a118 a127 a160 a161 (ujL q gFee pos) (ugC q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a348 a376 a504 a935
  ·exact uBnJ (z:=q) a293 (zJM q (by simpa only [q,wcc] using prices)) a29 a19 a331 a350 a374 a333 a330 a122 (uoP q b.r1) a1087 a1099 a1111 a1128 (wl1 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (wiv q geo.tr.1) (wio q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) (xSh q band) a298 (zo3 q (by simpa only [q,wcc] using prices)) a20 a115 a118 a127 a130 a134 a160 a161 (ujM q gFee neg) (ugC q bad) a294 a300 a302 a307 a320 a327 a337 a348 a376 a504 a935
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnK (z:=q) a738 (qRY q (by simpa only [q,wcc] using prices)) (zo3 q (by simpa only [q,wcc] using prices)) (zq1 q (by simpa only [q,wcc] using duo)) a13 a29 a127 a130 a134 a160 a161 (ujL q gFee pos) (ugE q bad) a294 a302 a307 a320 (ubz q pos) a327 a337 a346 a348 a350 a428 a504 a935
  ·exact uBnL (z:=q) a738 (qRY q (by simpa only [q,wcc] using prices)) (zo3 q (by simpa only [q,wcc] using prices)) (zq1 q (by simpa only [q,wcc] using duo)) a13 a29 a127 a130 a134 a140 a160 a161 (ujM q gFee neg) (ugE q bad) a294 a302 a307 a320 a327 a333 a337 a346 a348 a350 a428 a504 a935
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtz (z:=q) a115 a118 a886 (zo3 q (by simpa only [q,wcc] using prices)) (qRY q (by simpa only [q,wcc] using prices)) (zq1 q (by simpa only [q,wcc] using duo)) a10 a19 a29 a127 a130 a134 a160 a161 (ujL q gFee pos) (ugB q bad) a294 a298 a302 a320 (ubz q pos) a327 a337 a346 a348 a350 a428 a935
  ·exact uBt0 (z:=q) (uqA q b.hz) (zo3 q (by simpa only [q,wcc] using prices)) (qRY q (by simpa only [q,wcc] using prices)) (zq1 q (by simpa only [q,wcc] using duo)) a10 a19 a29 a127 a130 a134 a140 a160 a161 (ujM q gFee neg) (ugB q bad) a294 a298 a302 a320 a327 a333 a337 a346 a348 a350 a428 a935
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnM (z:=q) ⟨⟨⟨⟨a20,a29⟩,⟨a9,⟨a886,(zST q (by simpa only [q,wcc] using spduo))⟩⟩⟩,⟨⟨a331,⟨a348,a127⟩⟩,⟨a130,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨a337,a320⟩,⟨a294,⟨a302,a349⟩⟩⟩,⟨⟨a160,⟨a161,(ujL q gFee pos)⟩⟩,⟨(g3variation q bad).2.1,⟨(g3variation q bad).1,a935⟩⟩⟩⟩⟩
  ·exact uBnN (z:=q) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr ⟨(zbH q J75 jf75 (by simpa only [q,wcc] using jp75)),(zci q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) (wfc q b.n3 badx23) (zST q (by simpa only [q,wcc] using spduo)) a18 a29 a935 (zq1 q (by simpa only [q,wcc] using duo)) a9 a20 a115 a118 a127 a130 a160 a161 (ujM q gFee neg) (wet q b.n3 badx6) a293 a294 a298 a300 a302 a320 a331 a337 a341 a346 a348 a349 a374 a376 a428 a1128 a1087
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnP (z:=q) a738 (by change q.dt<=0;norm_num[q]) (zo3 q (by simpa only [q,wcc] using prices)) a13 a29 a127 a130 a134 a160 a161 (ujL q gFee pos) (ugj q badL) a294 a302 a307 a320 (ubz q pos) a327 a337 a346 a348 a350 a428 a504 a935
  ·exact uBnQ (z:=q) (qRY q (by simpa only [q,wcc] using prices)) (by change q.dt<=0;norm_num[q]) (zq1 q (by simpa only [q,wcc] using duo)) a13 a29 a127 a130 a134 a140 a160 a161 (ujM q gFee neg) (ugj q badL) a294 a302 a307 a320 a327 a333 a337 a346 a348 a350 a428 a738 a935
theorem uCYY {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 256 d C S74->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 256 d C->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have a138:=uk5 q r.r7
 have a160:=um2 q cut
 have a161:=upi q mn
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
 have a337:=ueI q band.xx
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a374:=zeQ q prices
 have a376:=zjM q prices
 have a429:=zq1 q duo
 have a457:=uAwT q duo
 have a696:=uAf1 q duo
 have a738:=VHU q prices
 have a807:=uAgD q duo
 have a935:=xza q prices
 have a987:=jTT q geo.tr.2
 have a1014:=xY2 q geo.tr.1
 have a1052:=uCFC q band
 have a1053:=uCFD q
 have a1054:=uCFE q band
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtn (z:=q) (wcX q gate.crossFour73) a376 (qRY q prices) a374 (FQt q band) a10 a19 a29 a115 a117 a126 a160 a161 (ujL q gFee pos) (ugD q bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a337 a348 a349 a350 a935
  ·exact uAto (z:=q) (wcX q gate.crossFour73) a376 (qRY q prices) a374 (FQt q band) a10 a19 a29 a115 a117 a125 a126 a133 a160 a161 (ujM q gFee neg) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a337 a348 a349 a350 a935
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtp (z:=q) a19 a29 a115 a118 a127 a130 a160 a161 (ujL q gFee pos) (ugb q bad) a294 a298 a302 a307 a320 a331 a337 a349 a350 a935
  ·exact uAtq (z:=q) a19 a29 a115 a118 a127 a130 a133 a160 a161 (ujM q gFee neg) (ugb q bad) a294 a297 a298 a304 a307 a320 a327 a337 a346 a349 a350 a935
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwl (z:=q) ⟨⟨⟨⟨⟨a19,⟨a29,a696⟩⟩,⟨a807,⟨a307,a331⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨(ubz q pos),⟨a346,a349⟩⟩⟩,⟨⟨a298,⟨a160,a161⟩⟩,⟨⟨a297,(ujL q gFee pos)⟩,⟨a935,(by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT])⟩⟩⟩⟩⟩,⟨(utf q ⟨ht,bad⟩),(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zn3 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zn3 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z =>exact (Or.inr (qbT q J75 jf75 jp75)))⟩⟩
  ·exact uBwm (z:=q) ⟨⟨⟨⟨⟨a19,a29⟩,⟨a696,⟨a807,a327⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,a294⟩,⟨a346,⟨a349,a298⟩⟩⟩,⟨⟨(uiy q b.r0),⟨a160,a161⟩⟩,⟨a297,⟨(ujM q gFee neg),a935⟩⟩⟩⟩⟩,⟨(utf q ⟨ht,bad⟩),(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (wm0 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z =>exact (Or.inr ⟨(zbH q J75 jf75 jp75),(zci q J75 jf75 jp75)⟩))⟩⟩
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
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a161:=upi q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a374:=zeQ q prices
   have a457:=uAwT q duo
   have a696:=uAf1 q duo
   have a807:=uAgD q duo
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwn (z:=q) ⟨(xHS q bad11),⟨(zeg q bad9),(wix q failB)⟩⟩ (wm1 q fine256) (ueb q band.cap) (zo3 q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (wiC q bad3) (ue8 q r.r3) (ueC q b.p14) (zin q bad1) (whI q bad7) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zn3 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zn3 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z =>exact (Or.inr (qbT q J75 jf75 jp75))) (wjt q bad4) a17 a115 a118 a125 a126 a160 a161 (ujL q gFee pos) a285 a294 a295 a296 a306 a311 a320 (ubz q pos) a331 a337 a348 a349 a350 a374 a457 a696 a807
   ·exact uBwo (z:=q) (uf5 q r.tn) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (ue8 q r.r3) a126 (wm1 q fine256) (ueb q band.cap) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (zo3 q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (wiC q bad3) (wg9 q bad6) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zn3 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zn3 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z =>exact (Or.inr (qbT q J75 jf75 jp75))) (wjt q bad4) a17 a115 a118 a125 a130 a133 a160 a161 (ujM q gFee neg) a285 a294 a295 a296 a306 a311 a320 a327 a331 a337 a348 a349 a350 a374 a457 a696 a807
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a10:=wei q gate.crossFour68
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a161:=upi q mn
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a304:=ujs q r.ixn
   have a306:=ug3 q jn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a376:=zjM q prices
   have a504:=uAwd q duo
   have a696:=uAf1 q duo
   have a807:=uAgD q duo
   have a935:=xza q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwp (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (wm1 q fine256) (ujr q hoff) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (ug5 q rfl) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (zo3 q prices) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (wef q failB) a10 a115 a118 a125 a127 a130 a160 a161 (ujL q gFee pos) (ugM q bad) a294 a301 a302 a306 a320 a331 a337 a348 a350 a376 a504 a696 a807 a935
   ·exact uBwq (z:=q) (ue8 q r.r3) a125 (uen q r.r4) (uft q boost0) (wm1 q fine256) (ujr q hoff) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (ug5 q rfl) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (zo3 q prices) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (wef q failB) a10 a115 a118 a127 a130 a133 a160 a161 (ujM q gFee neg) (ugM q bad) a294 a301 a302 a304 a306 a320 a327 a337 a348 a350 a376 a504 a696 a807 a935
theorem uDfm {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 32 d C S74->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 32 d C->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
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
 have a134:=uiy q b.r0
 have a136:=umC q cut
 have a137:=uon q mn
 have a140:=uiz q b.r3
 have a149:=upJ q cutX
 have a156:=VIg q mFee
 have a264:=u1h q b.cor
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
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
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a391:=zHY q (by simpa only [q,wcc] using prices)
 have a420:=zS9 q (by simpa only [q,wcc] using prices)
 have a507:=uCJG q (by simpa only [q,wcc] using duo) rfl
 have a565:=uCJu q (by simpa only [q,wcc] using spduo)
 have a727:=uAf3 q (by simpa only [q,wcc] using duo)
 have a750:=xQN q (by simpa only [q,wcc] using prices)
 have a778:=uyt q (by simpa only [q,wcc] using prices)
 have a824:=VIQ q (by simpa only [q,wcc] using duo)
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1090:=u7N q band
 have a1094:=uAew q band
 have a1099:=uvs q geo.tr.1
 have a1111:=u0M q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnR (z:=q) a130 a149 a350 a824 (wjy q (by simpa only [q,wcc] using prices)) (by change (-1)*q.dt<=0;norm_num[q]) (wsN q band) a8 a19 a115 a118 a127 a136 a137 a156 (uim q gFee pos) (ugS q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a391 a420 a727
  ·exact uBnS (z:=q) a130 a337 a350 a824 (wjy q (by simpa only [q,wcc] using prices)) (by change (-1)*q.dt<=0;norm_num[q]) (wsN q band) a8 a19 a115 a118 a127 a134 a136 a156 (uin q gFee neg) (ugS q bad) a293 a294 a300 a302 a307 a320 a327 a331 a348 a391 a420 a727
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnT (z:=q) a9 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a149 a156 (uim q gFee pos) (uf9 q bad) a294 a300 a302 a307 a320 (ubz q pos) a327 a330 a331 a341 a348 a349 a391 a750 a824 a1094 a1010 a1111
  ·exact uBnU (z:=q) a9 a20 a115 a118 a127 a130 a134 a136 a137 a149 a156 (uin q gFee neg) (uf9 q bad) a294 a300 a302 a307 a320 a327 a331 a337 a341 a348 a349 a391 a750 a824 a1094
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnV (z:=q) a727 a824 (wjy q (by simpa only [q,wcc] using prices)) a12 (weX q bad) a115 a118 a127 a130 a136 a137 a149 a156 (uim q gFee pos) a264 a294 a300 a302 a320 a331 a346 a348 a350 a507 a778
  ·exact uBnW (z:=q) a727 a824 (wjy q (by simpa only [q,wcc] using prices)) a12 (weX q bad) a115 a118 a127 a130 a134 a136 a137 a149 a156 (uin q gFee neg) a264 a294 a300 a302 a320 a327 a346 a348 a350 a507 a778
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnX (z:=q) ⟨⟨⟨(g5ofgplain_hz q b.hz),a122⟩,⟨(g5ofgplain_p13rev q b.p13),a330⟩⟩,(g5geog5D123 q geo.tr.1)⟩ a307 a391 a824 a130 a350 (wjy q (by simpa only [q,wcc] using prices)) (by change (-1)*q.dt<=0;norm_num[q]) a8 a727 (wsN q band) a9 a19 a20 a115 a118 a127 a136 a137 a149 a156 (uim q gFee pos) (ugA q bad) a294 a300 a302 a320 (ubz q pos) a331 a346 a348 a507 a750
  ·exact uBnY (z:=q) ⟨⟨⟨⟨⟨a19,⟨a8,a9⟩⟩,⟨a727,⟨a307,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨⟨a300,a293⟩,⟨a136,(ugA q bad)⟩⟩⟩,⟨⟨(wjy q (by simpa only [q,wcc] using prices)),⟨(g5ofgplain_hz q b.hz),(uin q gFee neg)⟩⟩,⟨⟨a420,a391⟩,⟨a824,a156⟩⟩⟩⟩⟩,(g5bandg5D202 q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBna (z:=q) ⟨⟨⟨⟨⟨(wcX q gate.crossFour73),⟨a12,a13⟩⟩,⟨⟨a507,a307⟩,⟨a331,a348⟩⟩⟩,⟨⟨⟨a127,a130⟩,⟨a115,a118⟩⟩,⟨⟨a337,a320⟩,⟨a294,a302⟩⟩⟩⟩,⟨⟨⟨a346,⟨a349,(by change (-1)*q.dt<=0;norm_num[q])⟩⟩,⟨⟨a293,a136⟩,⟨a149,a137⟩⟩⟩,⟨⟨⟨(ugL q bad),(wjy q (by simpa only [q,wcc] using prices))⟩,⟨a750,(uim q gFee pos)⟩⟩,⟨⟨(zgJ q (by simpa only [q,wcc] using prices)),a391⟩,⟨a824,a156⟩⟩⟩⟩⟩,⟨a1094,(g5bandg5D201 q band)⟩⟩
  ·exact uBnb (z:=q) ⟨⟨⟨⟨⟨(wcX q gate.crossFour73),⟨a13,a115⟩⟩,⟨⟨a118,a127⟩,⟨a130,a136⟩⟩⟩,⟨⟨a156,⟨(uin q gFee neg),(ugL q bad)⟩⟩,⟨⟨a293,a294⟩,⟨a300,a302⟩⟩⟩⟩,⟨⟨⟨a307,⟨a320,a331⟩⟩,⟨⟨a337,a348⟩,⟨a349,a750⟩⟩⟩,⟨⟨a824,⟨(by change (-1)*q.dt<=0;norm_num[q]),a137⟩⟩,⟨⟨a149,a134⟩,⟨a327,(zgJ q (by simpa only [q,wcc] using prices))⟩⟩⟩⟩⟩,⟨a1094,(from_gb32band66 q band)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnc (z:=q) a307 a727 a824 (wjy q (by simpa only [q,wcc] using prices)) a12 a115 a118 a127 a130 a136 a137 a149 a156 (uim q gFee pos) (ugK77_weak q bad) a264 a294 a300 a302 a320 a331 a346 a348 a350 a507 a778
  ·exact uBnd (z:=q) a307 a727 a824 (wjy q (by simpa only [q,wcc] using prices)) a12 a115 a118 a127 a130 a134 a136 a137 a149 a156 (uin q gFee neg) (ugK77_weak q bad) a264 a294 a300 a302 a320 a327 a346 a348 a350 a507 a778
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBne (z:=q) a727 a824 (wjy q (by simpa only [q,wcc] using prices)) a12 a115 a118 a127 a130 a136 a137 a149 a156 (uim q gFee pos) (ugJ77_weak q bad) a294 a300 a302 a320 a331 a346 a348 a350 a507 a750 a778
  ·exact uBnf (z:=q) a137 a727 a824 (wjy q (by simpa only [q,wcc] using prices)) a12 a115 a118 a127 a130 a134 a136 a149 a156 (uin q gFee neg) (ugJ77_weak q bad) a294 a300 a302 a320 a327 a337 a346 a348 a350 a507 a750 a778
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBng (z:=q) ⟨⟨⟨⟨⟨a19,⟨a20,a8⟩⟩,⟨a9,⟨a307,a331⟩⟩⟩,⟨⟨a127,⟨a115,a118⟩⟩,⟨⟨a350,a320⟩,⟨a294,a302⟩⟩⟩⟩,⟨⟨⟨(ubz q pos),⟨a300,a136⟩⟩,⟨⟨a149,a137⟩,⟨(ugC q bad),(wjy q (by simpa only [q,wcc] using prices))⟩⟩⟩,⟨⟨a750,⟨(uim q gFee pos),(u2E q (by simpa only [q,wcc] using prices))⟩⟩,⟨⟨a420,a391⟩,⟨a824,a156⟩⟩⟩⟩⟩,a1090⟩
  ·exact uBnh (z:=q) (wjy q (by simpa only [q,wcc] using prices)) a8 a9 a10 a19 a115 a118 a127 a130 a134 a136 a137 a149 a156 (uin q gFee neg) (ugC q bad) a294 a300 a302 a307 a320 a327 a348 a350 a391 a420 a750 a824 a1090
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBni (z:=q) a307 a727 a824 (wjy q (by simpa only [q,wcc] using prices)) a12 a13 a127 a130 a134 a136 a137 a149 a156 (uim q gFee pos) (ugE q bad) a294 a300 a302 a320 (ubz q pos) a327 a346 a348 a507 a750 a778
  ·exact uBnj (z:=q) a130 a307 a349 a824 (wjy q (by simpa only [q,wcc] using prices)) a12 a13 a127 a134 a136 a137 a140 a149 a156 (uin q gFee neg) (ugE q bad) a294 a300 a302 a320 a327 a333 a346 a348 a350 a507 a750 a778
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBt1 (z:=q) a19 a115 a118 a127 a130 a134 a136 a137 a149 a156 (uim q gFee pos) (ugB q bad) a294 a300 a302 a320 a327 a348 a350 a727 a750 a824
  ·exact uBt2 (z:=q) a19 a127 a130 a134 a136 a137 a140 a149 a156 (uin q gFee neg) (ugB q bad) a294 a300 a302 a320 a327 a333 a348 a350 a727 a750 a824
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnl (z:=q) ⟨a750,(g3variation q bad).2.1⟩ a130 a149 (by change (-1)*q.dt<=0;norm_num[q]) (zSm q (by simpa only [q,wcc] using spduo)) (zS2 q (by simpa only [q,wcc] using spduo)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a337 a824 (wjy q (by simpa only [q,wcc] using prices)) a1090 a9 a20 a115 a118 a127 a136 a137 a156 (uim q gFee pos) (wfc q b.n3 badx23) (wet q b.n3 badx6) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a349 a391 a565
  ·exact uBnm (z:=q) ⟨a750,(g3variation q bad).2.1⟩ a293 a337 (by change (-1)*q.dt<=0;norm_num[q]) (zSm q (by simpa only [q,wcc] using spduo)) (zS2 q (by simpa only [q,wcc] using spduo)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a341 a824 (wjy q (by simpa only [q,wcc] using prices)) a1090 a9 a20 a115 a118 a127 a130 a136 a137 a156 (uin q gFee neg) (wfc q b.n3 badx23) (wet q b.n3 badx6) a294 a300 a302 a307 a320 a331 a348 a349 a391 a565
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdG (z:=q) ⟨⟨⟨⟨⟨⟨⟨a12,a13⟩,⟨(g5bandgb32cca1 q band),(g5bandgb32xxa1 q band)⟩⟩,⟨⟨(zSj q (by simpa only [q,wcc] using prices)),(u4b q (by simpa only [q,wcc] using prices))⟩,⟨a327,⟨a307,a331⟩⟩⟩⟩,⟨⟨⟨a348,a127⟩,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a320,⟨a294,a341⟩⟩⟩⟩⟩,⟨⟨⟨⟨a302,(ubz q pos)⟩,⟨a300,a349⟩⟩,⟨⟨a134,a136⟩,⟨a122,⟨a330,a149⟩⟩⟩⟩,⟨⟨⟨a137,(g5ofgplain_p13rev q b.p13)⟩,⟨(ugj q badL),⟨(wjy q (by simpa only [q,wcc] using prices)),a750⟩⟩⟩,⟨⟨(uim q gFee pos),a129⟩,⟨a420,⟨(umf q badR),a778⟩⟩⟩⟩⟩⟩,(zvh q band)⟩,⟨(g5geog5D123 q geo.tr.1),(g5bandg5D200 q band)⟩⟩
  ·exact uAdH (z:=q) ⟨⟨⟨⟨⟨a12,⟨a13,(g5bandgb32cca1 q band)⟩⟩,⟨⟨(g5bandgb32xxa1 q band),(zSj q (by simpa only [q,wcc] using prices))⟩,⟨(u4b q (by simpa only [q,wcc] using prices)),a327⟩⟩⟩,⟨⟨⟨a307,a348⟩,⟨a127,a130⟩⟩,⟨⟨a350,a320⟩,⟨a294,a341⟩⟩⟩⟩,⟨⟨⟨⟨a302,a300⟩,⟨a349,a134⟩⟩,⟨⟨a140,a333⟩,⟨a136,a149⟩⟩⟩,⟨⟨⟨a137,(ugj q badL)⟩,⟨(wjy q (by simpa only [q,wcc] using prices)),a750⟩⟩,⟨⟨(uin q gFee neg),a420⟩,⟨(umf q badR),a778⟩⟩⟩⟩⟩,⟨(zvh q band),(g5bandg5D200 q band)⟩⟩
theorem uCYZ {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 32 d C S74->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 32 d C->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ex32:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a19:=wdN q gate.short41b
 have a27:=zvD q fit.size
 have a35:=wr6 q fit.volume
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a136:=umC q cut
 have a137:=uon q mn
 have a149:=upJ q cutX
 have a156:=VIg q mFee
 have a264:=u1h q b.cor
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
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a391:=zHY q prices
 have a415:=xUB q duo
 have a419:=xWD q duo
 have a420:=zS9 q prices
 have a508:=uCJH q duo
 have a595:=VEU q duo
 have a727:=uAf3 q duo
 have a750:=xQN q prices
 have a778:=uyt q prices
 have a820:=uAyO q duo
 have a824:=VIQ q duo
 have a827:=u4b q prices
 have a876:=qCO q prices
 have a931:=uAgp q duo
 have a974:=uwt q band
 have a975:=u4R q ex32
 have a976:=u4S q band
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdV (z:=q) (wii q gate.cross15) (zgJ q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (wcX q gate.crossFour73) a149 (u2E q prices) (zUN q prices) (zDv q prices) (wjy q prices) a118 a294 (zvH q prices) a974 a10 a19 a35 a115 a117 a125 a126 a133 a136 a137 (uim q gFee pos) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a827
  ·exact uAdW (z:=q) (wii q gate.cross15) (zgJ q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (wl1 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (wcX q gate.crossFour73) a149 (u2E q prices) (zUN q prices) (zDv q prices) (wjy q prices) a294 (zvH q prices) a974 a10 a19 a35 a115 a117 a125 a126 a133 a136 a137 (uin q gFee neg) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a827
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwr (z:=q) a19 a115 a118 a127 a130 a136 a137 a149 a156 (uim q gFee pos) (ugb q bad) a264 a294 a302 a307 a320 a331 a349 a350 a750 a824
  ·exact uBws (z:=q) a19 a115 a118 a127 a130 a136 a156 (uin q gFee neg) (ugb q bad) a264 a293 a294 a302 a307 a320 a331 a337 a349 a350 a750 a824
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwt (z:=q) a10 (wcX q gate.crossFour73) a19 a27 a115 a118 a127 a130 a136 a137 a149 a156 (uim q gFee pos) a284 a293 a294 a297 a298 a302 a307 a320 (ubz q pos) a331 a337 a341 a346 a348 a349 a350 a391 a415 a419 a420 a508 a595 a727 a750 a778 a820 a824 a876 a931 a974 a975 a976 (uhm q ⟨ht,bad⟩)
  ·exact uBwu (z:=q) a10 (wcX q gate.crossFour73) a19 a27 a115 a118 a127 a130 a136 a156 (uin q gFee neg) a284 a293 a294 a298 a302 a307 a320 a331 a337 a341 a348 a349 a350 a391 a415 a419 a420 a508 a595 a727 a750 a778 a820 a824 a876 a931 a974 a975 a976 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a9:=wg1 q gate.crossPlus73
   have a11:=wcX q gate.crossFour73
   have a17:=wef q failB
   have a46:=zDC q fit.high
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a149:=upJ q cutX
   have a156:=VIg q mFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a297:=ujr q hoff
   have a298:=uf5 q r.tn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a346:=ug5 q rfl
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a415:=xUB q duo
   have a419:=xWD q duo
   have a595:=VEU q duo
   have a681:=uCKz q duo
   have a820:=uAyO q duo
   have a824:=VIQ q duo
   have a876:=qCO q prices
   have a931:=uAgp q duo
   have a974:=uwt q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwv (z:=q) ⟨⟨(zin q bad1),⟨(xHS q bad11),(zeg q bad9)⟩⟩,⟨⟨(g5ofgmove_r7 q r.r7),(wix q failB)⟩,⟨(zgJ q prices),(g5ofgmove_r5 q r.r5)⟩⟩⟩ (by change (23068672+((-12)*q.x10+((-44)*q.x14+((-27)*q.x15+((-60)*q.x17+(16*q.x18+((-22)*q.x19+((-120)*q.x4+((-112)*q.x5+52*q.x6)))))))))<=0;dsimp only [q];unfold lossE at le;linarith only [le]) (xUL q duo) (ueC q b.p14) (ug9 q b.p12) (uoP q b.r1) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (zfL q bad2) (ueR q b.p17) a133 a327 (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (ufd q r.ha) (ufe q r.sn) (wei q gate.crossFour68) (wiv q geo.tr.1) (zyj q band) (qnp q band) (wsN q band) (wwk q band) (uon q (by have v75:=band.mn;norm_num at v75;exact v75)) (qDg q duo) (wdN q gate.short41b) (qkB q band) (zSE q band) (wnp q bad5) (wiC q bad3) (zdH q bad0) a9 (wcX q gate.crossFour73) a17 a46 a115 a117 a118 a125 a126 a136 a149 a156 (uim q gFee pos) a285 a293 a294 a295 a296 a298 a301 a302 a306 a307 a312 a320 (ubz q pos) a331 a337 a348 a349 a350 a415 a419 a595 a681 a820 a824 a876 a931 a974
   ·exact uBww (z:=q) ⟨⟨⟨⟨⟨⟨⟨(wnp q bad5),⟨(zdH q bad0),(wg9 q bad6)⟩⟩,⟨a9,⟨(wcX q gate.crossFour73),a17⟩⟩⟩,⟨⟨a46,⟨a115,a117⟩⟩,⟨a118,⟨a125,a126⟩⟩⟩⟩,⟨⟨⟨a133,⟨a136,a156⟩⟩,⟨(uin q gFee neg),⟨a285,a293⟩⟩⟩,⟨⟨a294,⟨a295,a296⟩⟩,⟨a298,⟨a301,a306⟩⟩⟩⟩⟩,⟨⟨⟨⟨a307,⟨a312,a320⟩⟩,⟨a327,⟨a331,a337⟩⟩⟩,⟨⟨a348,⟨a349,a415⟩⟩,⟨a419,⟨a595,a820⟩⟩⟩⟩,⟨⟨⟨a824,⟨a931,a350⟩⟩,⟨(wiC q bad3),⟨(qDg q duo),(by change (-1)*q.l<=0;dsimp only [q];linarith only [ln])⟩⟩⟩,⟨⟨(xUL q duo),⟨(zfL q bad2),(ueC q b.p14)⟩⟩,⟨(wdN q gate.short41b),⟨(wix q failB),(from_cut32x73 q band)⟩⟩⟩⟩⟩⟩,⟨(g5Wall32_of_prop q (ex.wall32 joint cr xr band)),a974⟩⟩,⟨(zDZ q band),⟨(wsN q band),(wwk q band)⟩⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:=wii q gate.cross15
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a43:=wkr q fit.area
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a137:=uon q mn
   have a149:=upJ q cutX
   have a156:=VIg q mFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a525:=uCJS q duo
   have a727:=uAf3 q duo
   have a824:=VIQ q duo
   have a931:=uAgp q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwx (z:=q) (wdJ q gate.cross3) a293 a305 (ueb q band.cap) a313 a337 (udt q b.n3) (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (qDg q duo) (uwt q band) (wcX q gate.crossFour73) (udr q b.p10) a133 a327 (ug5 q rfl) (udh q b.n0) (VEU q duo) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCJG q duo rfl) (wjy q prices) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 a17 a19 a43 a115 a117 a125 a126 a136 a137 a149 a156 (uim q gFee pos) (ugM q bad) a285 a294 a299 a301 a302 a303 a312 a320 (ubz q pos) a331 a525 a727 a824 a931
   ·exact uBwy (z:=q) (wdJ q gate.cross3) (ueb q band.cap) (udt q b.n3) (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (qDg q duo) (wei q gate.crossFour68) (uwt q band) (wcX q gate.crossFour73) (udr q b.p10) a331 (ug5 q rfl) (udh q b.n0) (VEU q duo) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCJG q duo rfl) (wjy q prices) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 a17 a19 a43 a115 a117 a125 a126 a133 a136 a156 (uin q gFee neg) (ugM q bad) a285 a293 a294 a299 a301 a302 a303 a305 a312 a313 a320 a327 a337 a525 a727 a824 a931
theorem uDfn {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 32 d C S74->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 32 d C->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=wii q gate.cross15
 have a9:=wg1 q gate.crossPlus73
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a136:=umC q cut
 have a137:=uon q mn
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a149:=upJ q cutX
 have a263:=uAZn q b.s
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a391:=zHY q (by simpa only [q,wcc] using prices)
 have a397:=zrl q (by simpa only [q,wcc] using prices)
 have a420:=zS9 q (by simpa only [q,wcc] using prices)
 have a426:=Fvr q (by simpa only [q,wcc] using duo) rfl (by norm_num [q])
 have a436:=VkU q (by simpa only [q,wcc] using spduo)
 have a640:=VIq q (by simpa only [q,wcc] using duo)
 have a750:=xQN q (by simpa only [q,wcc] using prices)
 have a778:=uyt q (by simpa only [q,wcc] using prices)
 have a881:=u2E q (by simpa only [q,wcc] using prices)
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1046:=uAvW q
 have a1090:=u7N q band
 have a1099:=uvs q geo.tr.1
 have a1111:=u0M q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnn (z:=q) ⟨⟨(zDv q (by simpa only [q,wcc] using prices)),a881⟩,(qEo q band)⟩ a350 a130 a149 a750 a1090 a8 a19 a115 a118 a127 a136 a137 (uim q gFee pos) (ugS q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a391 a420 a640
  ·exact uBno (z:=q) ⟨⟨(zDv q (by simpa only [q,wcc] using prices)),⟨a341,a881⟩⟩,(qEo q band)⟩ a350 a149 a750 a1090 a8 a19 a115 a118 a127 a130 a134 a136 a137 (uin q gFee neg) (ugS q bad) a294 a300 a302 a307 a320 a327 a348 a391 a420 a640
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnp (z:=q) (zgJ q (by simpa only [q,wcc] using prices)) (zDZ q band) a9 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a149 (uim q gFee pos) (uf9 q bad) a294 a300 a302 a307 a320 (ubz q pos) a327 a330 a331 a348 a349 a391 a397 a750 a1090 a1010 a1111
  ·exact uBnq (z:=q) (zgJ q (by simpa only [q,wcc] using prices)) (zDZ q band) a9 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a139 a149 (uin q gFee neg) (uf9 q bad) a294 a300 a302 a307 a320 a327 a348 a349 a391 a397 a750 a1090 a1046
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnr (z:=q) a12 (weX q bad) a115 a118 a127 a136 a137 a149 (uim q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a348 a350 a640 a750 a778
  ·exact uBns (z:=q) a12 (weX q bad) a115 a118 a127 a134 a136 a137 a149 (uin q gFee neg) a294 a300 a302 a320 a327 a331 a348 a350 a640 a750 a778
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnu (z:=q) a8 a9 a18 a19 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a149 (uim q gFee pos) (ugA q bad) a294 a300 a302 a307 a320 (ubz q pos) a327 a330 a348 a349 a391 a640 a750 a881 a1090 a1010 a1011
  ·exact uBnv (z:=q) a8 a9 a18 a19 a20 a115 a118 a127 a130 a134 a136 a137 a149 (uin q gFee neg) (ugA q bad) a294 a300 a302 a307 a320 a327 a348 a349 a391 a640 a750 a881 a1090
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·let wG1112:=(g5NeedG1112_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77)
   exact uBnw (z:=q) ⟨wG1112.1,wG1112.2⟩ a640 (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (qEo q band) a12 (by change (-1)*q.dt<=0;norm_num[q]) (zgJ q (by simpa only [q,wcc] using prices)) a420 a778 a130 a349 a750 (qEA q (by simpa only [q,wcc] using duo)) a1090 (zEb q band) (wcX q gate.crossFour73) a115 a118 a127 a136 a137 a149 (u3q q mFee pos) (uim q gFee pos) (ugL q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a345 a348 a391 a397 a426 a881
  ·let wG1113:=(g5NeedG1112_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77)
   exact uBnx (z:=q) ⟨wG1113.1,wG1113.2⟩ a640 (qEo q band) a12 (by change (-1)*q.dt<=0;norm_num[q]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (zgJ q (by simpa only [q,wcc] using prices)) a420 (qEA q (by simpa only [q,wcc] using duo)) a13 a778 a349 a750 a1090 (zEb q band) (wcX q gate.crossFour73) a115 a118 a127 a130 a134 a136 a137 a149 (u6H q mFee neg) (uin q gFee neg) (ugL q bad) a294 a300 a302 a307 a320 a327 a345 a348 a391 a397 a426 a881
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBny (z:=q) a307 (qEA q (by simpa only [q,wcc] using duo)) a12 a115 a118 a127 a130 a136 a137 a149 (u3q q mFee pos) (uim q gFee pos) (ugK77_weak q bad) a294 a300 a302 a320 a331 a341 a345 a348 a426 a640 a778 a881
  ·exact uBnz (z:=q) a307 (qEA q (by simpa only [q,wcc] using duo)) a12 a115 a118 a127 a130 a134 a136 a137 a149 (u6H q mFee neg) (uin q gFee neg) (ugK77_weak q bad) a294 a300 a302 a320 a327 a341 a345 a348 a426 a640 a778 a881
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn0 (z:=q) a12 a115 a118 a127 a136 a137 a149 (uim q gFee pos) (ugJ77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a348 a350 a640 a750 a778
  ·exact uBn1 (z:=q) a12 a115 a118 a127 a134 a136 a137 a149 (uin q gFee neg) (ugJ77_weak q bad) a294 a300 a302 a320 a327 a331 a348 a350 a640 a750 a778
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn2 (z:=q) ⟨⟨⟨⟨⟨a19,⟨a20,a8⟩⟩,⟨⟨a9,(zDv q (by simpa only [q,wcc] using prices))⟩,⟨a307,a331⟩⟩⟩,⟨⟨⟨a127,a130⟩,⟨a115,a118⟩⟩,⟨⟨a350,a320⟩,⟨a294,a302⟩⟩⟩⟩,⟨⟨⟨⟨(ubz q pos),a300⟩,⟨a136,a122⟩⟩,⟨⟨a330,a149⟩,⟨a137,(g5ofgplain_p13rev q b.p13)⟩⟩⟩,⟨⟨⟨(ugC q bad),(wjy q (by simpa only [q,wcc] using prices))⟩,⟨a750,(uim q gFee pos)⟩⟩,⟨⟨a881,a420⟩,⟨a640,a391⟩⟩⟩⟩⟩,⟨a1090,a1099⟩⟩
  ·exact uBn3 (z:=q) (wjy q (by simpa only [q,wcc] using prices)) a8 a9 a19 a115 a118 a127 a130 a134 a136 a137 a149 (uin q gFee neg) (ugC q bad) a294 a300 a302 a307 a320 a327 a348 a350 a391 a420 a640 a750 a881 a1090
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn5 (z:=q) a349 (zjS q (by simpa only [q,wcc] using prices)) (wjy q (by simpa only [q,wcc] using prices)) a12 a13 a127 a130 a134 a136 a137 a149 (u3q q mFee pos) (uim q gFee pos) (ugE q bad) a294 a300 a302 a320 (ubz q pos) a327 a345 a348 a426 a750 a778 a881
  ·exact uBn6 (z:=q) a12 a13 a127 a134 a136 a137 a140 a149 (uin q gFee neg) (ugE q bad) a294 a300 a302 a307 a320 a327 a333 a348 a350 a750 a778 a881
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBt3 (z:=q) a19 a115 a118 a127 a130 a134 a136 a137 a149 (uim q gFee pos) (ugB q bad) a294 a300 a302 a320 a327 a348 a350 a640 a750
  ·exact uBt4 (z:=q) a19 a127 a130 a134 a136 a137 a140 a149 (uin q gFee neg) (ugB q bad) a294 a300 a302 a320 a327 a333 a348 a350 a640 a750
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn7 (z:=q) ⟨⟨⟨⟨a9,(zS2 q (by simpa only [q,wcc] using spduo))⟩,⟨a331,⟨a348,a127⟩⟩⟩,⟨⟨a130,⟨a115,a118⟩⟩,⟨a320,⟨a294,a302⟩⟩⟩⟩,⟨⟨⟨a300,a349⟩,⟨a136,⟨a149,a137⟩⟩⟩,⟨⟨(wjy q (by simpa only [q,wcc] using prices)),⟨a750,(g5ofgplain_hz q b.hz)⟩⟩,⟨(uim q gFee pos),⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩⟩⟩⟩
  ·exact uBn8 (z:=q) ⟨⟨⟨⟨a9,(zS2 q (by simpa only [q,wcc] using spduo))⟩,⟨a331,⟨a348,a127⟩⟩⟩,⟨⟨a130,⟨a115,a118⟩⟩,⟨a320,⟨a294,a302⟩⟩⟩⟩,⟨⟨⟨a300,a349⟩,⟨a136,⟨a149,a137⟩⟩⟩,⟨⟨(wjy q (by simpa only [q,wcc] using prices)),⟨a750,(g5ofgplain_hz q b.hz)⟩⟩,⟨(uin q gFee neg),⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩⟩⟩⟩
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdG (z:=q) ⟨⟨⟨⟨⟨⟨⟨a12,a13⟩,⟨(g5bandgb32cca1 q band),(g5bandgb32xxa1 q band)⟩⟩,⟨⟨(zSj q (by simpa only [q,wcc] using prices)),(u4b q (by simpa only [q,wcc] using prices))⟩,⟨a327,⟨a307,a331⟩⟩⟩⟩,⟨⟨⟨a348,a127⟩,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a320,⟨a294,a341⟩⟩⟩⟩⟩,⟨⟨⟨⟨a302,(ubz q pos)⟩,⟨a300,a349⟩⟩,⟨⟨a134,a136⟩,⟨a122,⟨a330,a149⟩⟩⟩⟩,⟨⟨⟨a137,(g5ofgplain_p13rev q b.p13)⟩,⟨(ugj q badL),⟨(wjy q (by simpa only [q,wcc] using prices)),a750⟩⟩⟩,⟨⟨(uim q gFee pos),a129⟩,⟨a420,⟨(umf q badR),a778⟩⟩⟩⟩⟩⟩,(zvh q band)⟩,⟨(g5geog5D123 q geo.tr.1),(g5bandg5D200 q band)⟩⟩
  ·exact uAdH (z:=q) ⟨⟨⟨⟨⟨a12,⟨a13,(g5bandgb32cca1 q band)⟩⟩,⟨⟨(g5bandgb32xxa1 q band),(zSj q (by simpa only [q,wcc] using prices))⟩,⟨(u4b q (by simpa only [q,wcc] using prices)),a327⟩⟩⟩,⟨⟨⟨a307,a348⟩,⟨a127,a130⟩⟩,⟨⟨a350,a320⟩,⟨a294,a341⟩⟩⟩⟩,⟨⟨⟨⟨a302,a300⟩,⟨a349,a134⟩⟩,⟨⟨a140,a333⟩,⟨a136,a149⟩⟩⟩,⟨⟨⟨a137,(ugj q badL)⟩,⟨(wjy q (by simpa only [q,wcc] using prices)),a750⟩⟩,⟨⟨(uin q gFee neg),a420⟩,⟨(umf q badR),a778⟩⟩⟩⟩⟩,⟨(zvh q band),(g5bandg5D200 q band)⟩⟩
theorem uCYa {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 32 d C S74->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 32 d C->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ex32:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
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
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a136:=umC q cut
 have a137:=uon q mn
 have a149:=upJ q cutX
 have a275:=ury q ri
 have a284:=unh q r.bn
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
 have a391:=zHY q prices
 have a397:=zrl q prices
 have a412:=xiC q duo
 have a750:=xQN q prices
 have a778:=uyt q prices
 have a806:=Xac q duo
 have a827:=u4b q prices
 have a876:=qCO q prices
 have a881:=u2E q prices
 have a920:=jLx q duo
 have a923:=jMk q duo
 have a966:=uml q geo.tr.1
 have a974:=uwt q band
 have a975:=u4R q ex32
 have a976:=u4S q band
 have a1055:=uCFF q band
 have a1056:=uCFG q band
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdV (z:=q) (wii q gate.cross15) (zgJ q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (wcX q gate.crossFour73) a149 (u2E q prices) (zUN q prices) (zDv q prices) (wjy q prices) a118 a294 (zvH q prices) a974 a10 a19 a35 a115 a117 a125 a126 a133 a136 a137 (uim q gFee pos) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a827
  ·exact uAdW (z:=q) (wii q gate.cross15) (zgJ q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (wl1 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (wcX q gate.crossFour73) a149 (u2E q prices) (zUN q prices) (zDv q prices) (wjy q prices) a294 (zvH q prices) a974 a10 a19 a35 a115 a117 a125 a126 a133 a136 a137 (uin q gFee neg) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a827
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwz (z:=q) a8 a19 a115 a118 a127 a130 a136 a137 a149 (uim q gFee pos) (ugb q bad) a294 a297 a298 a307 a320 a331 a341 a346 a349 a350 a881
  ·exact uAtr (z:=q) a8 a19 a115 a118 a127 a130 a133 a136 a137 a149 (uin q gFee neg) (ugb q bad) a294 a297 a298 a304 a307 a320 a327 a341 a346 a349 a350 a881
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBw0 (z:=q) ⟨⟨⟨⟨⟨⟨⟨a8,a19⟩,⟨a115,a118⟩⟩,⟨⟨a122,a127⟩,⟨a130,⟨a136,a137⟩⟩⟩⟩,⟨⟨⟨a149,(u3q q mFee pos)⟩,⟨(uim q gFee pos),a284⟩⟩,⟨⟨a293,a294⟩,⟨a297,⟨a298,a302⟩⟩⟩⟩⟩,⟨⟨⟨⟨a307,a320⟩,⟨(ubz q pos),a330⟩⟩,⟨⟨a331,a332⟩,⟨a337,⟨a346,a349⟩⟩⟩⟩,⟨⟨⟨a350,a412⟩,⟨a750,a806⟩⟩,⟨⟨a827,a876⟩,⟨a881,⟨a920,a923⟩⟩⟩⟩⟩⟩,⟨a974,a1055⟩⟩,⟨⟨a976,a966⟩,⟨(uhm q ⟨ht,bad⟩),(from_gb32cut75f q band)⟩⟩⟩
  ·exact uBw1 (z:=q) ⟨⟨⟨⟨⟨⟨⟨a10,a19⟩,⟨a8,(zDv q prices)⟩⟩,⟨⟨a827,a327⟩,⟨a307,⟨a127,a130⟩⟩⟩⟩,⟨⟨⟨a115,a118⟩,⟨a350,⟨a337,a320⟩⟩⟩,⟨⟨a294,a341⟩,⟨a302,⟨a346,a349⟩⟩⟩⟩⟩,⟨⟨⟨⟨a298,a293⟩,⟨(uiy q b.r0),a133⟩⟩,⟨⟨a136,a149⟩,⟨a137,⟨a297,a304⟩⟩⟩⟩,⟨⟨⟨(wjy q prices),a750⟩,⟨(uin q gFee neg),⟨a881,a806⟩⟩⟩,⟨⟨(u6H q mFee neg),a920⟩,⟨a923,⟨a876,(zKV q duo)⟩⟩⟩⟩⟩⟩,⟨a974,a976⟩⟩,⟨(uhm q ⟨ht,bad⟩),⟨(wwk q band),(g5bandg5D114 q band)⟩⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·obtain ⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,cash128⟩:=js
    norm_num at cashmin
    have jetE:JB+2*64<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl+2*cashmin
    let q:wb9:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a17:=wef q failB
    have a27:=zvD q fit.size
    have a46:=zDC q fit.high
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a118:=udr q b.p10
    have a125:=ud8 q r.r0
    have a126:=uen q r.r4
    have a133:=ueE q r.r6
    have a136:=umC q cut
    have a137:=uon q mn
    have a141:=uBUB q jetE
    have a149:=upJ q cutX
    have a285:=uft q boost0
    have a286:=u3s q boostT
    have a293:=uej q band.cc
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a298:=uf5 q r.tn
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
    have a350:=udt q b.n3
    have a621:=uCKZ q jetPay
    have a642:=uCKe q jetPay
    have a806:=Xac q duo
    have a876:=qCO q prices
    have a881:=u2E q prices
    have a920:=jLx q duo
    have a923:=jMk q duo
    have a1057:=Vil q band
    have a1058:=uAvY q band
    have a1059:=uAvZ q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBw6 (z:=q) ⟨⟨⟨⟨⟨⟨⟨⟨(wnp q bad5),⟨(zin q bad1),(wiC q bad3)⟩⟩,⟨⟨(whI q bad7),a115⟩,⟨a117,a118⟩⟩⟩,⟨⟨a125,⟨a126,a133⟩⟩,⟨⟨a136,a137⟩,⟨a141,(u3q q mFee pos)⟩⟩⟩⟩,⟨⟨⟨(uim q gFee pos),⟨a285,a286⟩⟩,⟨⟨a293,a294⟩,⟨a295,a296⟩⟩⟩,⟨⟨a298,⟨a306,a307⟩⟩,⟨⟨a312,a320⟩,⟨(ubz q pos),a327⟩⟩⟩⟩⟩,⟨⟨⟨⟨a331,⟨a337,a348⟩⟩,⟨⟨a349,a350⟩,⟨a621,a642⟩⟩⟩,⟨⟨a806,⟨a876,a920⟩⟩,⟨⟨a923,(by change (-1)*q.l<=0;dsimp only [q];linarith only [ln])⟩,⟨(wg9 q bad6),(xUN q jetPay)⟩⟩⟩⟩,⟨⟨⟨(xOw q jetPay),⟨(xeg q duo),(uiN q b.p16)⟩⟩,⟨⟨(ueR q b.p17),a305⟩,⟨a313,(wix q failB)⟩⟩⟩,⟨⟨(wth q bad8),⟨(ug9 q b.p12),(uoP q b.r1)⟩⟩,⟨⟨a341,(zeg q bad9)⟩,⟨(zKV q duo),(xQN q prices)⟩⟩⟩⟩⟩⟩,(g5Wall32_of_prop q (ex.wall32 joint cr xr band))⟩,⟨a1057,⟨(zem q geo.tr.1),(znX q geo.tr.2)⟩⟩⟩,⟨⟨(qnp q band),(from_gb32joint76x32k0 q band)⟩,⟨(from_gb32medium68 q band),⟨(from_gb32cut75f q band),(from_gb32cut75v10 q band)⟩⟩⟩⟩
    ·exact uBw7 (z:=q) ⟨⟨⟨⟨⟨⟨⟨⟨(wnp q bad5),⟨(zin q bad1),(wiC q bad3)⟩⟩,⟨⟨a27,a115⟩,⟨a117,a118⟩⟩⟩,⟨⟨⟨a125,a126⟩,⟨a133,a136⟩⟩,⟨⟨a141,(u6H q mFee neg)⟩,⟨(uin q gFee neg),a285⟩⟩⟩⟩,⟨⟨⟨a293,⟨a294,a295⟩⟩,⟨⟨a296,a298⟩,⟨a303,a305⟩⟩⟩,⟨⟨⟨a306,a307⟩,⟨a311,a312⟩⟩,⟨⟨a313,a320⟩,⟨a327,a331⟩⟩⟩⟩⟩,⟨⟨⟨⟨a337,⟨a341,a348⟩⟩,⟨⟨a349,a350⟩,⟨a621,a642⟩⟩⟩,⟨⟨⟨a806,a881⟩,⟨a920,(wg9 q bad6)⟩⟩,⟨⟨(xUN q jetPay),(xOw q jetPay)⟩,⟨a923,(wth q bad8)⟩⟩⟩⟩,⟨⟨⟨⟨(xCM q bad10),(xHS q bad11)⟩,⟨(zKV q duo),(g5ofG77_gG2sweep45d20 q gate.g77)⟩⟩,⟨⟨(g5ofW77_gG2phi1110 q w77),(g5ofW77_gG2phi1410 q w77)⟩,⟨(g5ofW77_gG2phi1710 q w77),(g5ofW77_gG2phi2010 q w77)⟩⟩⟩,⟨⟨⟨(g5ofW77_gG2center11 q w77),(g5ofW77_gG2center14 q w77)⟩,⟨(g5ofW77_gG2center17 q w77),(g5ofW77_gG2center12 q w77)⟩⟩,⟨⟨(g5ofW77_gG2center13 q w77),(g5ofW77_gG2center15 q w77)⟩,⟨(g5ofW77_gG2center16 q w77),(g5ofG77_gG2tightgaterv10p0f1k24 q gate.g77)⟩⟩⟩⟩⟩⟩,(g5Wall32_of_prop q (ex.wall32 joint cr xr band))⟩,⟨a1057,a1058⟩⟩,⟨⟨(zvh q band),(FEc q band)⟩,⟨(qzY q band),⟨(wiv q geo.tr.1),(qnp q band)⟩⟩⟩⟩
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,cash128⟩:=js
    norm_num at cashmin
    have jetD:JB+64<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl+cashmin
    let q:wb9:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a9:=wg1 q gate.crossPlus73
    have a17:=wef q failB
    have a19:=wdN q gate.short41b
    have a20:=wge q gate.wr72
    have a46:=zDC q fit.high
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a118:=udr q b.p10
    have a125:=ud8 q r.r0
    have a126:=uen q r.r4
    have a133:=ueE q r.r6
    have a135:=uApO q jetD
    have a136:=umC q cut
    have a137:=uon q mn
    have a149:=upJ q cutX
    have a285:=uft q boost0
    have a286:=u3s q boostT
    have a293:=uej q band.cc
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a298:=uf5 q r.tn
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
    have a348:=udh q b.n0
    have a350:=udt q b.n3
    have a412:=xiC q duo
    have a640:=VIq q duo
    have a670:=uCKt q jetPay
    have a684:=uCK1 q jetPay
    have a685:=uCK2 q jetPay
    have a778:=uyt q prices
    have a876:=qCO q prices
    have a881:=u2E q prices
    have a920:=jLx q duo
    have a923:=jMk q duo
    have a1057:=Vil q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBw4 (z:=q) ⟨⟨(xHS q bad11),⟨(zDv q prices),(zeg q bad9)⟩⟩,⟨⟨a337,(xQN q prices)⟩,⟨(wix q failB),(wth q bad8)⟩⟩⟩ a286 (xkD q jetPay) (ueC q b.p14) a293 (wio q geo.tr.2) (wsN q band) (zU1 q band) (wwk q band) (xPi q jetPay) (xN1 q jetPay) (wcX q gate.crossFour73) (uiN q b.p16) (ueR q b.p17) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (xTP q jetPay) (xUA q jetPay) (zKV q duo) (xeg q duo) (zjS q prices) (ug9 q b.p12) (ujf q b.p13) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))<=0;dsimp only [q];linarith only [mv.roof.lq]) (uml q geo.tr.1) (uCFG q band) (zem q geo.tr.1) (znX q geo.tr.2) (zEb q band) (wnp q bad5) (wiC q bad3) (wg9 q bad6) (whI q bad7) a17 a19 a20 a115 a117 a118 a125 a126 a133 a135 a136 a137 a149 (u3q q mFee pos) (uim q gFee pos) a285 a294 a295 a296 a302 a303 a305 a306 a307 a312 a313 a320 (ubz q pos) a327 a331 a348 a350 a412 a640 a670 a684 a685 a778 a876 a881 a920 a923 a1057
    ·exact uBw5 (z:=q) ⟨⟨⟨⟨⟨⟨⟨(wnp q bad5),⟨a17,(wiC q bad3)⟩⟩,⟨a46,⟨(zdH q bad0),(wg9 q bad6)⟩⟩⟩,⟨⟨(whI q bad7),⟨a9,a135⟩⟩,⟨⟨(xHS q bad11),a412⟩,⟨(juz q jetPay),(xN1 q jetPay)⟩⟩⟩⟩,⟨⟨⟨(zDv q prices),⟨a327,a307⟩⟩,⟨a331,⟨a348,(ueR q b.p17)⟩⟩⟩,⟨⟨a115,⟨a118,a350⟩⟩,⟨⟨a337,a320⟩,⟨a294,(ueC q b.p14)⟩⟩⟩⟩⟩,⟨⟨⟨⟨a298,⟨a293,a133⟩⟩,⟨a126,⟨a117,a125⟩⟩⟩,⟨⟨a136,⟨a285,a312⟩⟩,⟨⟨a306,a301⟩,⟨a295,a296⟩⟩⟩⟩,⟨⟨⟨a311,⟨(wjy q prices),(wix q failB)⟩⟩,⟨(uin q gFee neg),⟨(xkD q jetPay),(u6H q mFee neg)⟩⟩⟩,⟨⟨(xTP q jetPay),⟨a920,a923⟩⟩,⟨⟨(wth q bad8),a876⟩,⟨(zKV q duo),a286⟩⟩⟩⟩⟩⟩,a1057⟩,⟨(zEb q band),(qzY q band)⟩⟩
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,cash128⟩:=js
    norm_num at cashmin
    let q:wb9:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a17:=wef q failB
    have a19:=wdN q gate.short41b
    have a20:=wge q gate.wr72
    have a27:=zvD q fit.size
    have a46:=zDC q fit.high
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a118:=udr q b.p10
    have a125:=ud8 q r.r0
    have a126:=uen q r.r4
    have a133:=ueE q r.r6
    have a136:=umC q cut
    have a137:=uon q mn
    have a149:=upJ q cutX
    have a285:=uft q boost0
    have a293:=uej q band.cc
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a298:=uf5 q r.tn
    have a302:=udy q r.un
    have a306:=ug3 q jn
    have a307:=ueb q band.cap
    have a311:=umJ q ln
    have a312:=uge q lm
    have a320:=udX q b.p9
    have a327:=udY q b.p16
    have a331:=ud3 q b.p8
    have a337:=ueI q band.xx
    have a341:=ueC q b.p14
    have a348:=udh q b.n0
    have a349:=ueh q b.n1
    have a350:=udt q b.n3
    have a412:=xiC q duo
    have a640:=VIq q duo
    have a667:=uCKq q jetPay
    have a778:=uyt q prices
    have a806:=Xac q duo
    have a827:=u4b q prices
    have a876:=qCO q prices
    have a881:=u2E q prices
    have a920:=jLx q duo
    have a923:=jMk q duo
    have a1057:=Vil q band
    have a1058:=uAvY q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBw8 (z:=q) ⟨⟨⟨⟨⟨⟨⟨jf75,⟨(wnp q bad5),(wgk q gate.crossEven73)⟩⟩,⟨⟨a17,a19⟩,⟨(wiC q bad3),a20⟩⟩⟩,⟨⟨a46,⟨(xHS q bad11),a412⟩⟩,⟨⟨(VmW q jetPay),a327⟩,⟨a307,a331⟩⟩⟩⟩,⟨⟨⟨a348,⟨(g5ofgplain_p17 q b.p17),a115⟩⟩,⟨⟨a118,a320⟩,⟨a294,a302⟩⟩⟩,⟨⟨(ubz q pos),⟨a349,a293⟩⟩,⟨⟨a133,(g5ofgmove_ha q r.ha)⟩,⟨(g5ofgmove_sn q r.sn),a126⟩⟩⟩⟩⟩,⟨⟨⟨⟨a117,⟨a125,a136⟩⟩,⟨⟨a285,(g5ofgplain_p12 q b.p12)⟩,⟨a312,a306⟩⟩⟩,⟨⟨(g5ofgplain_p16 q b.p16),⟨a149,a137⟩⟩,⟨⟨(by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]),(g5ofgplain_p13rev q b.p13)⟩,⟨a295,a296⟩⟩⟩⟩,⟨⟨⟨a311,⟨(wix q failB),(uim q gFee pos)⟩⟩,⟨⟨a881,(xVJ q jetPay)⟩,⟨a806,(u3q q mFee pos)⟩⟩⟩,⟨⟨a920,⟨a923,(wth q bad8)⟩⟩,⟨⟨a876,a640⟩,⟨(g5ofgmove_r5 q r.r5),a778⟩⟩⟩⟩⟩⟩,a1057⟩,⟨a1058,(g5geog5D123 q geo.tr.1)⟩⟩
    ·exact uBw9 (z:=q) (wgk q gate.crossEven73) jf75 (xVJ q jetPay) (wnp q bad5) (wiC q bad3) (zfL q bad2) (zdH q bad0) (wg9 q bad6) (whI q bad7) a17 a27 a46 a115 a117 a118 a125 a126 a133 a136 (u6H q mFee neg) (uin q gFee neg) a285 a293 a294 a295 a296 a298 a306 a307 a311 a312 a320 a327 a331 a337 a341 a348 a349 a350 a412 a667 a806 a876 a881 a920 a923 a1057 a1058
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
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a115:=udf q b.p15
   have a116:=Fsq q r.hb
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a137:=uon q mn
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a304:=ujs q r.ixn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a391:=zHY q prices
   have a485:=uCIz q duo
   have a640:=VIq q duo
   have a806:=Xac q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBw2 (z:=q) a125 a133 a327 (uej q band.cc) a320 (jMk q duo) (wjy q prices) (zKV q duo) (jLx q duo) (uwt q band) a117 (uf5 q r.tn) (udh q b.n0) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 a17 a19 a115 a116 a126 a136 a137 (u3q q mFee pos) (uim q gFee pos) (ugM q bad) a284 a285 a294 a299 a302 a303 a304 a305 a307 a312 a313 (ubz q pos) a391 a485 a640 a806
   ·exact uBw3 (z:=q) (wcX q gate.crossFour73) (uej q band.cc) (ueC q b.p14) (jMk q duo) (wjy q prices) (zKV q duo) (jLx q duo) (zS9 q prices) (wei q gate.crossFour68) (qCO q prices) (uwt q band) (wl1 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (uf5 q r.tn) (udh q b.n0) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 a17 a19 a115 a117 a125 a126 a133 a136 a137 (u6H q mFee neg) (uin q gFee neg) (ugM q bad) a284 a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a391 a485 a640 a806
theorem uDfo {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 32 d C S74->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 32 d C->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have a8:=wii q gate.cross15
 have a9:=wg1 q gate.crossPlus73
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a136:=umC q cut
 have a137:=uon q mn
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a149:=upJ q cutX
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a391:=zHY q (by simpa only [q,wcc] using prices)
 have a397:=zrl q (by simpa only [q,wcc] using prices)
 have a420:=zS9 q (by simpa only [q,wcc] using prices)
 have a563:=uCJs q (by simpa only [q,wcc] using spduo) rfl
 have a582:=uCJ9 q (by simpa only [q,wcc] using duo) rfl (by norm_num [q])
 have a588:=uCKD q (by simpa only [q,wcc] using duo) rfl
 have a750:=xQN q (by simpa only [q,wcc] using prices)
 have a778:=uyt q (by simpa only [q,wcc] using prices)
 have a827:=u4b q (by simpa only [q,wcc] using prices)
 have a881:=u2E q (by simpa only [q,wcc] using prices)
 have a994:=uww q geo.tr.2
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1013:=u2A q geo.tr.1
 have a1085:=uAeu q geo.tr.1
 have a1090:=u7N q band
 have a1099:=uvs q geo.tr.1
 have a1111:=u0M q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn9 (z:=q) (zDv q (by simpa only [q,wcc] using prices)) (xVu q (by simpa only [q,wcc] using duo)) a130 a350 a750 (wsN q band) a8 a19 a115 a118 a127 a136 a137 a149 (uim q gFee pos) (ugS q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a346 a348 a391 a420 a588
  ·exact uBoA (z:=q) ⟨(zSj q (by simpa only [q,wcc] using prices)),⟨(zDv q (by simpa only [q,wcc] using prices)),a341⟩⟩ (xVu q (by simpa only [q,wcc] using duo)) a350 a750 (wsN q band) a8 a19 a115 a118 a127 a130 a134 a136 a137 a149 (uin q gFee neg) (ugS q bad) a294 a300 a302 a307 a320 a327 a346 a348 a391 a420 a588
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoB (z:=q) a139 a18 (uqA q b.hz) (by change (-1)*q.dt<=0;norm_num[q]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(zhr q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(zrg q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(zhr q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(zrg q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩) | z =>exact (Or.inr ⟨(qkO q J75 jf75 (by simpa only [q,wcc] using jp75)),(zTB q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) a9 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a149 (uim q gFee pos) (uf9 q bad) a294 a300 a302 a307 a320 (ubz q pos) a327 a330 a331 a348 a349 a391 a397 a750 a1090 a1010 a1111
  ·exact uBoC (z:=q) a18 a331 a341 (uqA q b.hz) (by change (-1)*q.dt<=0;norm_num[q]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(zhr q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(zrg q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(zhr q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(zrg q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩) | z =>exact (Or.inr ⟨(qkO q J75 jf75 (by simpa only [q,wcc] using jp75)),(zTB q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) a9 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a139 a149 (uin q gFee neg) (uf9 q bad) a294 a300 a302 a307 a320 a327 a330 a348 a349 a391 a397 a750 a1085 a1090 a1013 a994
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoD (z:=q) a12 (weX q bad) a115 a118 a127 a130 a136 a137 a149 (uim q gFee pos) a294 a300 a302 a320 a331 a341 a346 a348 a350 a588 a778 a881
  ·exact uBoE (z:=q) a12 (weX q bad) a115 a118 a127 a130 a134 a136 a137 a149 (uin q gFee neg) a294 a300 a302 a320 a327 a341 a346 a348 a350 a588 a778 a881
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoG (z:=q) a8 a9 a18 a19 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a149 (uim q gFee pos) (ugA q bad) a294 a300 a302 a307 a320 (ubz q pos) a327 a330 a348 a349 a350 a391 a750 a881 a1090 a1010 a1011
  ·exact uBoH (z:=q) a8 a9 a18 a19 a20 a115 a118 a127 a130 a134 a136 a137 a149 (uin q gFee neg) (ugA q bad) a294 a300 a302 a307 a320 a327 a348 a349 a350 a391 a750 a881 a1090
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoI (z:=q) ⟨(zSj q (by simpa only [q,wcc] using prices)),(wjy q (by simpa only [q,wcc] using prices))⟩ a134 a327 (xVu q (by simpa only [q,wcc] using duo)) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(zhr q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(zrg q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(zhr q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(zrg q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩) | z =>exact (Or.inr ⟨(qkO q J75 jf75 (by simpa only [q,wcc] using jp75)),(zTB q J75 jf75 (by simpa only [q,wcc] using jp75))⟩)) a12 a130 (by change (-1)*q.dt<=0;norm_num[q]) (zgJ q (by simpa only [q,wcc] using prices)) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) a391 a420 a13 a349 a778 a1090 (xfi q band) (wcX q gate.crossFour73) a115 a118 a127 a136 a137 a149 (uim q gFee pos) (ugL q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a345 a348 a397 a582 a750 a881
  ·exact uBoJ (z:=q) ⟨⟨⟨⟨⟨⟨(wcX q gate.crossFour73),a12⟩,⟨a13,a9⟩⟩,⟨⟨(zSj q (by simpa only [q,wcc] using prices)),a327⟩,⟨a307,a331⟩⟩⟩,⟨⟨⟨a348,a127⟩,⟨a130,a115⟩⟩,⟨⟨a118,(by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx])⟩,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨⟨a341,a302⟩,⟨a300,a349⟩⟩,⟨⟨(by change (-1)*q.dt<=0;norm_num[q]),(by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc])⟩,⟨a134,a136⟩⟩⟩,⟨⟨⟨a149,a137⟩,⟨(ugL q bad),(wjy q (by simpa only [q,wcc] using prices))⟩⟩,⟨⟨a750,(uin q gFee neg)⟩,⟨a420,a391⟩⟩⟩⟩⟩,⟨a1090,(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(zhr q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(zrg q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(zhr q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75)),(zrg q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))⟩) | z =>exact (Or.inr ⟨(qkO q J75 jf75 (by simpa only [q,wcc] using jp75)),(zTB q J75 jf75 (by simpa only [q,wcc] using jp75))⟩))⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoK (z:=q) a12 a115 a118 a127 a130 a136 a137 a149 (uim q gFee pos) (ugK77_weak q bad) a294 a300 a302 a307 a320 a331 a341 a346 a348 a588 a778 a881
  ·exact uBoL (z:=q) a12 a115 a118 a127 a130 a134 a136 a137 a149 (uin q gFee neg) (ugK77_weak q bad) a294 a300 a302 a307 a320 a327 a341 a346 a348 a588 a778 a881
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoM (z:=q) a12 a115 a118 a127 a130 a136 a137 a149 (uim q gFee pos) (ugJ77_weak q bad) a294 a300 a302 a320 a331 a341 a346 a348 a350 a588 a778 a881
  ·exact uBoN (z:=q) a12 a115 a118 a127 a130 a134 a136 a137 a149 (uin q gFee neg) (ugJ77_weak q bad) a294 a300 a302 a320 a327 a341 a346 a348 a350 a588 a778 a881
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoO (z:=q) ⟨⟨⟨⟨⟨a19,⟨a20,a8⟩⟩,⟨⟨a9,(zDv q (by simpa only [q,wcc] using prices))⟩,⟨a307,a331⟩⟩⟩,⟨⟨⟨a127,a130⟩,⟨a115,a118⟩⟩,⟨⟨a350,a320⟩,⟨a294,a302⟩⟩⟩⟩,⟨⟨⟨⟨(ubz q pos),a300⟩,⟨a136,a122⟩⟩,⟨⟨a330,a149⟩,⟨a137,(g5ofgplain_p13rev q b.p13)⟩⟩⟩,⟨⟨⟨(ugC q bad),(wjy q (by simpa only [q,wcc] using prices))⟩,⟨a750,(uim q gFee pos)⟩⟩,⟨⟨a881,(xVu q (by simpa only [q,wcc] using duo))⟩,⟨a420,a391⟩⟩⟩⟩⟩,⟨a1090,a1099⟩⟩
  ·exact uBoP (z:=q) (wjy q (by simpa only [q,wcc] using prices)) a8 a9 a19 a115 a118 a127 a130 a134 a136 a137 a149 (uin q gFee neg) (ugC q bad) a294 a300 a302 a307 a320 a327 a346 a348 a350 a391 a420 a588 a750 a881 a1090
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoR (z:=q) a12 a13 a127 a130 a134 a136 a137 a149 (uim q gFee pos) (ugE q bad) a294 a300 a302 a307 a320 (ubz q pos) a327 a348 a750 a778 a881
  ·exact uBoS (z:=q) a130 a349 (zjS q (by simpa only [q,wcc] using prices)) (wjy q (by simpa only [q,wcc] using prices)) a12 a13 a127 a134 a136 a137 a140 a149 (uin q gFee neg) (ugE q bad) a294 a300 a302 a320 a327 a333 a345 a348 a350 a582 a750 a778 a881
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBt6 (z:=q) a8 a19 a115 a118 a127 a130 a134 a136 a137 a149 (uim q gFee pos) (ugB q bad) a294 a300 a302 a320 a327 a346 a348 a350 a588 a750 a827
  ·exact uBt7 (z:=q) a8 a19 a127 a130 a134 a136 a137 a140 a149 (uin q gFee neg) (ugB q bad) a294 a300 a302 a320 a327 a333 a346 a348 a350 a588 a750 a827
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoT (z:=q) ⟨⟨⟨⟨a9,(zS2 q (by simpa only [q,wcc] using spduo))⟩,⟨a331,⟨a348,a127⟩⟩⟩,⟨⟨a115,⟨a118,a320⟩⟩,⟨a294,⟨a302,(ubz q pos)⟩⟩⟩⟩,⟨⟨⟨a300,a349⟩,⟨a136,⟨a149,a137⟩⟩⟩,⟨⟨(wjy q (by simpa only [q,wcc] using prices)),⟨a750,(uqA q b.hz)⟩⟩,⟨(uim q gFee pos),⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩⟩⟩⟩
  ·exact uBoU (z:=q) ⟨⟨⟨⟨a9,(zS2 q (by simpa only [q,wcc] using spduo))⟩,⟨a331,⟨a348,a127⟩⟩⟩,⟨⟨a130,⟨a115,a118⟩⟩,⟨a320,⟨a294,a302⟩⟩⟩⟩,⟨⟨⟨a300,a349⟩,⟨a136,⟨a149,a137⟩⟩⟩,⟨⟨(wjy q (by simpa only [q,wcc] using prices)),⟨a750,(uqA q b.hz)⟩⟩,⟨(uin q gFee neg),⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩⟩⟩⟩
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdG (z:=q) ⟨⟨⟨⟨⟨⟨⟨a12,a13⟩,⟨(g5bandgb32cca1 q band),(g5bandgb32xxa1 q band)⟩⟩,⟨⟨(zSj q (by simpa only [q,wcc] using prices)),a827⟩,⟨a327,⟨a307,a331⟩⟩⟩⟩,⟨⟨⟨a348,a127⟩,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a320,⟨a294,a341⟩⟩⟩⟩⟩,⟨⟨⟨⟨a302,(ubz q pos)⟩,⟨a300,a349⟩⟩,⟨⟨a134,a136⟩,⟨a122,⟨a330,a149⟩⟩⟩⟩,⟨⟨⟨a137,(g5ofgplain_p13rev q b.p13)⟩,⟨(ugj q badL),⟨(wjy q (by simpa only [q,wcc] using prices)),a750⟩⟩⟩,⟨⟨(uim q gFee pos),a129⟩,⟨a420,⟨(umf q badR),a778⟩⟩⟩⟩⟩⟩,(zvh q band)⟩,⟨(g5geog5D123 q geo.tr.1),(g5bandg5D200 q band)⟩⟩
  ·exact uAdH (z:=q) ⟨⟨⟨⟨⟨a12,⟨a13,(g5bandgb32cca1 q band)⟩⟩,⟨⟨(g5bandgb32xxa1 q band),(zSj q (by simpa only [q,wcc] using prices))⟩,⟨a827,a327⟩⟩⟩,⟨⟨⟨a307,a348⟩,⟨a127,a130⟩⟩,⟨⟨a350,a320⟩,⟨a294,a341⟩⟩⟩⟩,⟨⟨⟨⟨a302,a300⟩,⟨a349,a134⟩⟩,⟨⟨a140,a333⟩,⟨a136,a149⟩⟩⟩,⟨⟨⟨a137,(ugj q badL)⟩,⟨(wjy q (by simpa only [q,wcc] using prices)),a750⟩⟩,⟨⟨(uin q gFee neg),a420⟩,⟨(umf q badR),a778⟩⟩⟩⟩⟩,⟨(zvh q band),(g5bandg5D200 q band)⟩⟩
theorem uCYb {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 32 d C S74->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 32 d C->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ex32:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=wii q gate.cross15
 have a10:=wei q gate.crossFour68
 have a12:=wdJ q gate.cross3
 have a19:=wdN q gate.short41b
 have a35:=wr6 q fit.volume
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a136:=umC q cut
 have a137:=uon q mn
 have a149:=upJ q cutX
 have a275:=ury q ri
 have a284:=unh q r.bn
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
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a391:=zHY q prices
 have a397:=zrl q prices
 have a414:=qn6 q duo
 have a527:=uAwj q duo
 have a581:=uCJ8 q duo
 have a589:=xVu q duo
 have a750:=xQN q prices
 have a778:=uyt q prices
 have a816:=joZ q duo
 have a827:=u4b q prices
 have a828:=FTQ q duo
 have a881:=u2E q prices
 have a925:=uAy8 q duo
 have a952:=jUo q duo
 have a974:=uwt q band
 have a975:=u4R q ex32
 have a976:=u4S q band
 have a1060:=uCFH q band
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdV (z:=q) (wii q gate.cross15) (zgJ q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (wcX q gate.crossFour73) a149 (u2E q prices) (zUN q prices) (zDv q prices) (wjy q prices) a118 a294 (zvH q prices) a974 a10 a19 a35 a115 a117 a125 a126 a133 a136 a137 (uim q gFee pos) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a827
  ·exact uAdW (z:=q) (wii q gate.cross15) (zgJ q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (wl1 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (wcX q gate.crossFour73) a149 (u2E q prices) (zUN q prices) (zDv q prices) (wjy q prices) a294 (zvH q prices) a974 a10 a19 a35 a115 a117 a125 a126 a133 a136 a137 (uin q gFee neg) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a827
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxA (z:=q) a8 a19 a115 a118 a127 a130 a136 a137 a149 (uim q gFee pos) (ugb q bad) a294 a298 a302 a307 a320 a331 a341 a349 a350 a881
  ·exact uAtr (z:=q) a8 a19 a115 a118 a127 a130 a133 a136 a137 a149 (uin q gFee neg) (ugb q bad) a294 a297 a298 a304 a307 a320 a327 a341 a346 a349 a350 a881
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxB (z:=q) ⟨⟨⟨⟨⟨⟨⟨a10,(wgk q gate.crossEven73)⟩,⟨a19,⟨a8,a925⟩⟩⟩,⟨⟨(g5ofggate_nqFour76 q gate.nqFour76),(zDv q prices)⟩,⟨a816,⟨a827,a307⟩⟩⟩⟩,⟨⟨⟨a331,a127⟩,⟨a130,⟨a115,a118⟩⟩⟩,⟨⟨a350,a337⟩,⟨a320,⟨a294,a341⟩⟩⟩⟩⟩,⟨⟨⟨⟨a302,a346⟩,⟨a349,⟨a298,a293⟩⟩⟩,⟨⟨a136,a149⟩,⟨a137,⟨a297,(wjy q prices)⟩⟩⟩⟩,⟨⟨⟨a750,(uqA q b.hz)⟩,⟨a284,⟨(uim q gFee pos),a881⟩⟩⟩,⟨⟨a414,a828⟩,⟨a952,⟨a589,a778⟩⟩⟩⟩⟩⟩,a974⟩,⟨(uhm q ⟨ht,bad⟩),⟨(by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(zhr q T75 (by dsimp only [q];linarith only[tc75]) tp75),(zrg q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(zhr q T75 (by dsimp only [q];linarith only[tc75]) tp75),(zrg q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z =>exact (Or.inr ⟨(qkO q J75 jf75 jp75),(zTB q J75 jf75 jp75)⟩)),(wwk q band)⟩⟩⟩
  ·exact uBxC (z:=q) ⟨⟨⟨⟨⟨⟨⟨a10,a19⟩,⟨a8,(zDv q prices)⟩⟩,⟨⟨a816,a827⟩,⟨a327,⟨a307,a127⟩⟩⟩⟩,⟨⟨⟨a130,a115⟩,⟨a118,a350⟩⟩,⟨⟨a337,a320⟩,⟨a294,⟨a341,a302⟩⟩⟩⟩⟩,⟨⟨⟨⟨a346,a349⟩,⟨a298,a293⟩⟩,⟨⟨(uiy q b.r0),a136⟩,⟨a149,⟨a137,a297⟩⟩⟩⟩,⟨⟨⟨(wjy q prices),a750⟩,⟨a284,⟨(uin q gFee neg),a881⟩⟩⟩,⟨⟨a414,a828⟩,⟨a952,⟨a589,a778⟩⟩⟩⟩⟩⟩,a974⟩,⟨(uhm q ⟨ht,bad⟩),(wwk q band)⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·obtain ⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,cash128⟩:=js
    norm_num at cashmin
    obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl
    let q:wb9:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,trial,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have a11:=wcX q gate.crossFour73
    have a12:=wdJ q gate.cross3
    have a13:=wgk q gate.crossEven73
    have a17:=wef q failB
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a118:=udr q b.p10
    have a125:=ud8 q r.r0
    have a126:=uen q r.r4
    have a127:=ueo q b.p11
    have a130:=ueR q b.p17
    have a133:=ueE q r.r6
    have a136:=umC q cut
    have a137:=uon q mn
    have a149:=upJ q cutX
    have a285:=uft q boost0
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a302:=udy q r.un
    have a306:=ug3 q jn
    have a307:=ueb q band.cap
    have a311:=umJ q ln
    have a312:=uge q lm
    have a319:=uBUE q trialCap
    have a320:=udX q b.p9
    have a327:=udY q b.p16
    have a331:=ud3 q b.p8
    have a348:=udh q b.n0
    have a350:=udt q b.n3
    have a414:=qn6 q duo
    have a451:=uCIh q trialPay
    have a778:=uyt q prices
    have a816:=joZ q duo
    have a827:=u4b q prices
    have a881:=u2E q prices
    have a952:=jUo q duo
    have a1057:=Vil q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBxH (z:=q) (wg9 q bad6) (ugu q r.ht) (by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact zhr q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (zDZ q band) a117 a295 a348 a816 a952 (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact qBW q trial (by dsimp only [q];linarith only[trialCap]) trialPay) a130 a133 a327 (zjS q prices) (wjy q prices) (wnp q bad5) (zfL q bad2) (qCO q prices) (uwt q band) (wiC q bad3) (whI q bad7) a12 a13 a17 a115 a118 a125 a126 a136 a137 a149 (uim q gFee pos) a285 a294 a296 a302 a306 a307 a312 a319 a320 (ubz q pos) a331 a350 a414 a451 a778
    ·exact uBxI (z:=q) ⟨⟨⟨⟨⟨⟨(wnp q bad5),a17⟩,⟨(wiC q bad3),(zfL q bad2)⟩⟩,⟨⟨(whI q bad7),a816⟩,⟨a327,⟨a307,a331⟩⟩⟩⟩,⟨⟨⟨a348,a130⟩,⟨a115,⟨a118,a350⟩⟩⟩,⟨⟨(ueI q band.xx),a320⟩,⟨a294,⟨(uej q band.cc),a133⟩⟩⟩⟩⟩,⟨⟨⟨⟨a126,a117⟩,⟨a125,⟨a136,a285⟩⟩⟩,⟨⟨a312,a306⟩,⟨a149,⟨a137,(ugu q r.ht)⟩⟩⟩⟩,⟨⟨⟨a295,a296⟩,⟨a311,⟨(wjy q prices),(wix q failB)⟩⟩⟩,⟨⟨(uin q gFee neg),a952⟩,⟨(by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact qBW q trial (by dsimp only [q];linarith only[trialCap]) trialPay),⟨(qCO q prices),(by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact zhr q trial (by dsimp only [q];linarith only[trialCap]) trialPay)⟩⟩⟩⟩⟩⟩,a1057⟩
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,cash128⟩:=js
    norm_num at cashmin
    have jetD:JB+64<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl+cashmin
    let q:wb9:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have a9:=wg1 q gate.crossPlus73
    have a12:=wdJ q gate.cross3
    have a17:=wef q failB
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
    have a135:=uApO q jetD
    have a136:=umC q cut
    have a137:=uon q mn
    have a138:=uk5 q r.r7
    have a149:=upJ q cutX
    have a273:=uApR q le
    have a275:=ury q ri
    have a285:=uft q boost0
    have a286:=u3s q boostT
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a301:=ugu q r.ht
    have a305:=ufd q r.ha
    have a306:=ug3 q jn
    have a307:=ueb q band.cap
    have a311:=umJ q ln
    have a312:=uge q lm
    have a313:=ufe q r.sn
    have a320:=udX q b.p9
    have a327:=udY q b.p16
    have a330:=uiN q b.p16
    have a331:=ud3 q b.p8
    have a332:=ujf q b.p13
    have a348:=udh q b.n0
    have a349:=ueh q b.n1
    have a350:=udt q b.n3
    have a627:=uCKb q jetPay
    have a645:=uCKg q jetPay
    have a778:=uyt q prices
    have a816:=joZ q duo
    have a827:=u4b q prices
    have a828:=FTQ q duo
    have a925:=uAy8 q duo
    have a952:=jUo q duo
    have a1001:=uqG q geo.tr.1
    have a1057:=Vil q band
    have a1059:=uAvZ q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBxF (z:=q) a301 (by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact zhr q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (zDZ q band) (by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact qBW q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (zjS q prices) (wjy q prices) (zfL q bad2) (qCO q prices) (uej q band.cc) (ueI q band.xx) (wnp q bad5) (zin q bad1) (wiC q bad3) (wg9 q bad6) (whI q bad7) a9 a12 a17 a114 a115 a117 a118 a121 a122 a125 a126 a130 a133 a135 a136 a137 a138 a149 (uim q gFee pos) a273 a275 a285 a286 a294 a295 a296 a305 a306 a307 a311 a312 a313 a320 (ubz q pos) a327 a330 a331 a332 a348 a349 a350 a627 a645 a778 a816 a827 a828 a925 a952 a1057 a1059 a1001
    ·exact uBxG (z:=q) ⟨⟨⟨⟨⟨⟨(wnp q bad5),a17⟩,⟨(wiC q bad3),(zfL q bad2)⟩⟩,⟨⟨(whI q bad7),a816⟩,⟨a827,⟨a327,a307⟩⟩⟩⟩,⟨⟨⟨a331,a348⟩,⟨a130,⟨a115,a118⟩⟩⟩,⟨⟨a350,(ueI q band.xx)⟩,⟨a320,⟨a294,(uej q band.cc)⟩⟩⟩⟩⟩,⟨⟨⟨⟨a133,a126⟩,⟨a117,a125⟩⟩,⟨⟨a136,a285⟩,⟨a312,⟨a306,a149⟩⟩⟩⟩,⟨⟨⟨a137,a295⟩,⟨a296,⟨a311,(wjy q prices)⟩⟩⟩,⟨⟨(wix q failB),(uin q gFee neg)⟩,⟨a952,⟨(by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact qBW q trial (by dsimp only [q];linarith only[trialCap]) trialPay),(qCO q prices)⟩⟩⟩⟩⟩⟩,a1057⟩
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,cash128⟩:=js
    norm_num at cashmin
    let q:wb9:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
    have a136:=umC q cut
    have a264:=u1h q b.cor
    have a275:=ury q ri
    have a285:=uft q boost0
    have a286:=u3s q boostT
    have a293:=uej q band.cc
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a305:=ufd q r.ha
    have a306:=ug3 q jn
    have a311:=umJ q ln
    have a312:=uge q lm
    have a313:=ufe q r.sn
    have a320:=udX q b.p9
    have a331:=ud3 q b.p8
    have a337:=ueI q band.xx
    have a348:=udh q b.n0
    have a414:=qn6 q duo
    have a589:=xVu q duo
    have a669:=uCKs q jetPay
    have a697:=uCLA q jetPay
    have a748:=uCLW q jetPay
    have a778:=uyt q prices
    have a827:=u4b q prices
    have a881:=u2E q prices
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBxJ (z:=q) ⟨(xHS q bad11),⟨(zeg q bad9),(wix q failB)⟩⟩ (ugu q r.ht) (zTB q JB jf75 jetPay) (ueR q b.p17) (uiy q b.r0) (uqG q geo.tr.1) a118 (wdJ q gate.cross3) a125 (uon q (by have v75:=band.mn;norm_num at v75;exact v75)) (upJ q cutX) a285 a294 (udy q r.un) (ueb q band.cap) a331 (ueh q b.n1) (udt q b.n3) (wiC q bad3) (joZ q duo) (uAy8 q duo) (jUo q duo) (ueo q b.p11) (zgJ q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (wdN q gate.short41b) (zjS q prices) (wjy q prices) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (xRM q JB jf75 jetPay) (wcX q gate.crossFour73) (FTQ q duo) (zin q bad1) (ug9 q b.p12) (uk5 q r.r7) (uiN q b.p16) (ujf q b.p13) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (qCO q prices) (ueE q r.r6) (udY q b.p16) (uwt q band) (uqG q geo.tr.1) (zEb q band) (wnp q bad5) (wg9 q bad6) (whI q bad7) a17 a115 a117 a126 a136 (uim q gFee pos) a264 a275 a286 a293 a295 a296 a305 a306 a312 a313 a320 a337 a348 a414 a589 a669 a778 a881
    ·exact uBxK (z:=q) (wix q failB) a117 (ueE q r.r6) (uon q (by have v75:=band.mn;norm_num at v75;exact v75)) (upJ q cutX) (ueb q band.cap) (udY q b.p16) (udt q b.n3) (joZ q duo) (jUo q duo) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (whI q bad7) a286 (zjS q prices) (wjy q prices) (wnp q bad5) (xRM q JB jf75 jetPay) (qCO q prices) (wiC q bad3) (uwt q band) (wg9 q bad6) a17 a115 a118 a125 a126 a136 (uin q gFee neg) a285 a293 a294 a295 a296 a306 a311 a320 (u6I q neg) a331 a337 a348 a414 a669 a697 a748 a778 a827 a881
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have gFee:=rebate.1.1
   norm_num at gFee
   have a8:=wii q gate.cross15
   have a9:=wg1 q gate.crossPlus73
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a137:=uon q mn
   have a149:=upJ q cutX
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a298:=uf5 q r.tn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a527:=uAwj q duo
   have a952:=jUo q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxD (z:=q) ⟨⟨⟨⟨⟨⟨(wei q gate.crossFour68),a17⟩,⟨(g5ofggate_nqFour76 q gate.nqFour76),(zDv q prices)⟩⟩,⟨⟨(joZ q duo),a327⟩,⟨(udh q b.n0),⟨a115,(udt q b.n3)⟩⟩⟩⟩,⟨⟨⟨(ueI q band.xx),a320⟩,⟨a294,⟨(g5ofgplain_p14 q b.p14),a302⟩⟩⟩,⟨⟨(ubz q pos),(uej q band.cc)⟩,⟨a133,⟨a305,a313⟩⟩⟩⟩⟩,⟨⟨⟨⟨a126,a117⟩,⟨a125,⟨a136,a285⟩⟩⟩,⟨⟨a312,a149⟩,⟨a137,⟨(by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]),a303⟩⟩⟩⟩,⟨⟨⟨(ugM q bad),(wjy q prices)⟩,⟨a299,⟨a284,(uim q gFee pos)⟩⟩⟩,⟨⟨(u2E q prices),(FTQ q duo)⟩,⟨a952,⟨(xVu q duo),(by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low])⟩⟩⟩⟩⟩⟩,⟨(uwt q band),(g5bandg5D200 q band)⟩⟩
   ·exact uBxE (z:=q) ⟨⟨⟨⟨⟨⟨(wei q gate.crossFour68),a17⟩,⟨(g5ofggate_nqFour76 q gate.nqFour76),(zDv q prices)⟩⟩,⟨⟨(joZ q duo),a327⟩,⟨(udh q b.n0),⟨a115,(udt q b.n3)⟩⟩⟩⟩,⟨⟨⟨(ueI q band.xx),a320⟩,⟨a294,⟨(g5ofgplain_p14 q b.p14),a302⟩⟩⟩,⟨⟨(uej q band.cc),a133⟩,⟨a305,⟨a313,a126⟩⟩⟩⟩⟩,⟨⟨⟨⟨a117,a125⟩,⟨a136,⟨a285,a312⟩⟩⟩,⟨⟨a149,a137⟩,⟨(by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]),⟨a303,(ugM q bad)⟩⟩⟩⟩,⟨⟨⟨(wjy q prices),a299⟩,⟨(xQN q prices),⟨(uin q gFee neg),(u2E q prices)⟩⟩⟩,⟨⟨(FTQ q duo),a952⟩,⟨(xVu q duo),⟨(zS9 q prices),(by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low])⟩⟩⟩⟩⟩⟩,⟨(uwt q band),(g5bandg5D200 q band)⟩⟩
end ProximityPrize.SubmissionBinaryLower.ucl
