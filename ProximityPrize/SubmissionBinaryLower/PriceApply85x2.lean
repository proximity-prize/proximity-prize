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
import ProximityPrize.SubmissionBinaryLower.Geo74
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
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem uDfR {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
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
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a160:=um2 q cut
 have a161:=upi q mn
 have a264:=u1h q b.cor
 have a272:=uAZo q le
 have a274:=u3r q ri
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a378:=give31 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a501:=uCJB q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have a547:=uCJi q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a550:=uCJk q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a765:=uAxw q (by simpa only [q,mul_zero,add_zero] using prices)
 have a790:=uAyB q (by simpa only [q,mul_zero,add_zero] using prices)
 have a839:=uCLt q (by simpa only [q,mul_zero,add_zero] using prices)
 have a957:=uCL8 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 constructor
 ·by_contra! bad
  exact uB1b (z:=q) a10 a19 a29 a127 a130 a134 a140 a160 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a378 a790
 ·by_contra! bad
  exact uB1c (z:=q) a9 a20 a127 a129 a130 a134 a160 (uf9 q bad) a264 a293 a294 a300 a302 a320 a327 a333 a346 a348 a349 a550
 ·by_contra! bad
  exact uB1d (z:=q) a348 a378 (LF5052 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5051 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (by change (-1)*q.dt≤0;norm_num[q]) a12 (LF5047 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (BF8040 q band) a13 a29 (atom34 q bad) a127 a129 a130 a134 a139 a160 a274 a293 a294 a300 a302 a327 a333 a349 a350 a765 a839
 ·by_contra! bad
  exact uB1e (z:=q) a9 a20 a127 a130 a134 a140 a160 (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a348 a378 a550 a957
 ·by_contra! bad
  exact uB1f (z:=q) a307 a320 a839 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (LF5052 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5050 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (atom11 q gate.crossFour73) a12 a13 a127 a130 a134 a139 a140 a160 (ugL q bad) a293 a294 a300 a302 a327 a333 a341 a345 a348 a501
 ·by_contra! bad
  exact uB1g (z:=q) (LF5052 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5050 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (by change (-1)*q.dt≤0;norm_num[q]) (LF5047 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (BF8040 q band) a13 a29 a127 a130 a134 a139 a140 a160 (ugK q bad) a293 a294 a300 a302 a327 a333 a348 a349 a350 a765 a839
 ·by_contra! bad
  exact uB1h (z:=q) a12 a13 a29 a127 a130 a134 a139 a140 a160 (ugJ q bad) a293 a294 a300 a302 a327 a333 a348 a350 a765 a839
 ·by_contra! bad
  exact uB1i (z:=q) (LF5049 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a9 a20 a127 a130 a134 a140 a160 (ugC q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a348 a378 a547 a550
 ·by_contra! bad
  exact uB1j (z:=q) a10 (LF5049 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5047 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5050 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a12 a29 a122 a127 a130 a134 a139 a160 a161 (ugE q bad) a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a350 a501 a765 a790 a991
 ·by_contra! bad
  exact uBtL (z:=q) a10 a13 a19 a122 a127 a130 a134 a139 a140 a160 a161 (ugB q bad) a272 a293 a294 a300 a302 a320 a327 a333 a341 a347 a348 a350 a765 a790 a957 a981 a986
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1k (z:=q) a378 (by change (-1)*q.dt≤0;norm_num[q]) (LF5051 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5046 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a29 (LF5049 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (BF8040 q band) a9 a20 a115 a118 a127 a130 a134 a160 a161 (uhR q badx6) a294 a300 a302 a320 a327 a346 a348 a349 a547 a790 a957
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1l (z:=q) a12 a160 (by change (-1)*q.dt≤0;norm_num[q]) (LF5047 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5050 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a13 a29 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a348 a349 a350 a765 a839
theorem uCYB {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a21:=atom21 q fit.spread
 have a29:=atom29 q fine256
 have a35:=atom35 q fit.volume
 have a43:=atom43 q fit.area
 have a115:=udf q b.p15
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
 have a274:=u3r q ri
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a638:=uAxC q prices
 have a688:=uAxT q prices
 have a765:=uAxw q prices
 have a841:=uAya q prices
 have a849:=uAyd q prices
 have a926:=uAgn q prices
 have a929:=uAzA q prices
 have a980:=uwu q fst
 have a987:=uAAn q geo.tr.2
 have a991:=uyj q geo.tr.1
 have a992:=uAe0 q band
 constructor
 ·by_contra! bad
  exact done50 (z:=q) a350 a765 (LF5046 q prices) (LF5047 q prices) (LF5048 q prices) a274 (LF5049 q prices) a29 a320 a349 (LF5050 q prices) a298 (give31 q prices) (LF5051 q prices) (LF5052 q prices) a992 a10 (atom11 q gate.crossFour73) a43 a125 a126 a130 a133 a138 a160 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 a327 a333 a341 a348 a841
 ·by_contra! bad
  exact done51 (z:=q) a19 a43 a127 a130 a133 a138 a161 (ugb q bad) a274 a304 a320 a327 a333 a350
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done52 (z:=q) (uiy q b.r0) (uiz q b.r3) (LF5052 q prices) a9 a10 (atom11 q gate.crossFour73) a21 a29 a35 a115 a118 a122 a127 a130 a133 a138 a160 a161 a274 a293 a294 a298 a302 a304 a320 a327 a332 a333 a341 a348 a349 a350 a638 a688 a765 a849 a926 a929 a980 a992 a991 a987 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have a17:=atom17 q failB
   have a29:=atom29 q fine256
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a160:=um2 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a304:=ujs q r.ixn
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a638:=uAxC q prices
   have a688:=uAxT q prices
   have a841:=uAya q prices
   have a849:=uAyd q prices
   have a926:=uAgn q prices
   have a929:=uAzA q prices
   have a980:=uwu q fst
   have a991:=uyj q geo.tr.1
   have a992:=uAe0 q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done53 (z:=q) (atom3 q bad4) (atom6 q bad6) a17 a29 a115 a118 a122 a127 a130 a133 a138 a160 a285 a293 a294 a295 a296 a304 a306 a311 a320 a327 a341 a348 a349 a638 a688 a841 a849 a926 a929 a980 a992 a991
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a160:=um2 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a678:=uCKy q prices
   have a790:=uAyB q prices
   have a926:=uAgn q prices
   by_contra! bad
   exact done54 (z:=q) (atom12 q gate.cross3) (uwd q b.r2) (atom29 q fine256) (uf5 q r.tn) (ueb q band.cap) (uAyd q prices) (by change ((-19610)+(q.x4+q.x5))≤0;dsimp only [q];linarith only [fit.low]) (by change ((-346100)+(q.x1+(3*q.x4+3*q.x5)))≤0;dsimp only [q];linarith only [fit.range]) a10 a17 a35 a43 a125 a133 a138 a160 (ugM q bad) a285 a293 a294 a301 a302 a303 a305 a306 a312 a313 a327 a333 a341 a348 a350 a678 a790 a926
theorem uDfS {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 have easy:=T60.uDeG b gate geo.degrees aux
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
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
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a136:=umC q cut
 have a137:=uon q mn
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a353:=give4 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a423:=give77 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a601:=uCKN q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have a671:=uCKu q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a703:=uAxY q (by simpa only [q,mul_zero,add_zero] using prices)
 have a712:=uCLF q (by simpa only [q,mul_zero,add_zero] using prices)
 have a763:=uAxv q (by simpa only [q,mul_zero,add_zero] using prices)
 have a786:=uCLg q (by simpa only [q,mul_zero,add_zero] using prices)
 have a799:=uCLo q (by simpa only [q,mul_zero,add_zero] using prices)
 have a880:=uCL2 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 have a994:=uww q geo.tr.2
 have a1013:=u2A q geo.tr.1
 have a1066:=uAva q geo.tr.1
 have a1088:=uAev q geo.tr.2
 have a1089:=uATa q band
 have a1090:=u7N q band
 have a1094:=uAew q band
 have a1095:=uCFd q geo.tr.1
 have a1096:=uCFe q band
 have a1097:=uCFf q band
 constructor
 ·by_contra! bad
  exact uB1m (z:=q) a8 a10 a19 a118 a122 a127 a130 a134 a136 a137 a140 (ugS q bad) a293 a294 a300 a302 a307 a320 a327 a330 a333 a346 a348 a350 a423 a671 a703 a763 a981 a1089 a1013 a994
 ·by_contra! bad
  exact uB1n (z:=q) a9 a20 a127 a130 a134 a136 a140 (uf9 q bad) a293 a294 a298 a300 a302 a307 a320 a327 a333 a341 a348 a349 a353 a423 a763 a1094
 ·exact easy.1
 ·by_contra! bad
  exact uB1o (z:=q) a8 (atom11 q gate.crossFour73) a19 a127 a130 a134 a136 a140 (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a348 a353 a423 a671 a703 a763 a799 a880 a1094
 ·by_contra! bad
  exact uB1p (z:=q) a12 a298 (uCKv q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a341 a9 a1089 (atom11 q gate.crossFour73) a127 a130 a134 a136 a140 (ugL q bad) a293 a294 a300 a302 a307 a320 a327 a333 a345 a348 a349 a601 a763 a880
 ·exact easy.2.1
 ·exact easy.2.2
 ·by_contra! bad
  exact uB1q (z:=q) a8 a9 a10 a19 a118 a122 a127 a130 a134 a136 a137 a140 (ugC q bad) a293 a294 a300 a302 a307 a320 a327 a330 a346 a348 a350 a423 a671 a703 a763 a799 a1089 a1095 a994
 ·by_contra! bad
  exact uB1r (z:=q) a763 (LF5054 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a140 a9 (atom11 q gate.crossFour73) a12 a122 a127 a130 a134 a136 a137 a139 (ugE q bad) a293 a294 a300 a302 a307 a320 a327 a333 a341 a345 a347 a348 a353 a601 a703 a880 a991
 ·by_contra! bad
  exact uBtM (z:=q) a8 (atom11 q gate.crossFour73) a12 a19 a122 a127 a130 a134 a136 a137 a139 a140 (ugB q bad) a293 a294 a300 a302 a307 a320 a327 a333 a341 a348 a350 a703 a763 a786 a981 a986
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1s (z:=q) a298 (LF5167 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (BF8041 q band) a9 a19 a20 a115 a118 a127 a130 a134 a136 a137 (uhR q badx6) a294 a300 a302 a307 a320 a327 a348 a349 a353 a423 a763 a1096 a1094 a1097
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1t (z:=q) (uCKv q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5054 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (uwd q b.r2) a423 a1090 (BF8002 q band) a12 a13 a118 a122 a127 a130 a134 a136 a137 a140 (umf q badR) (ugj q badL) a293 a294 a298 a300 a302 a307 a320 a327 a330 a333 a341 a345 a348 a349 a350 a601 a671 a703 a712 a763 a880 a981 a1090 a1066 a1088
theorem uCYC {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ex32:(x 15-2*x 19)<2048∨2048<(x 15-2*x 19)∨((x 18-x 19)/2)<0∨0<((x 18-x 19)/2)∨joint≤1800∨cr≤0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a136:=umC q cut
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
 have a330:=uiN q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a353:=give4 q prices
 have a452:=uAwR q prices
 have a594:=uCKH q prices
 have a600:=uCKM q prices
 have a672:=uCKv q prices
 have a703:=uAxY q prices
 have a713:=uCLG q prices
 have a763:=uAxv q prices
 have a771:=uAx0 q prices
 have a808:=uAyH q prices
 have a818:=uAyN q prices
 have a974:=uwt q band
 have a975:=u4R q ex32
 have a976:=u4S q band
 have a986:=u4T q geo.tr.1
 have a993:=uCGH q band
 have a994:=uww q geo.tr.2
 constructor
 ·by_contra! bad
  exact done55 (z:=q) a133 (LF5053 q prices) a349 (uen q r.r4) (LF5054 q prices) a974 (BF8005 q band) a10 (atom11 q gate.crossFour73) a35 a125 a130 a136 a138 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 a320 a327 a333 a348 a350 a353 a594
 ·by_contra! bad
  exact done56 (z:=q) (uiy q b.r0) (uiz q b.r3) (LF5054 q prices) a8 a10 a127 a130 a133 a136 a138 (ugb q bad) a293 a294 a302 a304 a307 a320 a327 a333 a349 a350 a353 a600 a763
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done57 (z:=q) (uiy q b.r0) (uiz q b.r3) a8 a9 a10 (atom11 q gate.crossFour73) a12 a19 a35 a115 a118 a122 a127 a130 a133 a136 a138 a293 a294 a297 a298 a302 a304 a307 a320 a327 a330 a333 a341 a346 a349 a350 a353 a452 a672 a703 a713 a763 a771 a808 a818 a974 a975 a976 a993 a986 a994 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
    rcases geo.degrees.shifted with e|e
    ·left
     unfold terminalSmall.ut8 at e
     linear_combination e
    ·right
     unfold terminalSmall.umR at e
     linear_combination e
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have ex32:(x 15-2*x 19)<2048∨2048<(x 15-2*x 19)∨((x 18-x 19)/2)<0∨0<((x 18-x 19)/2)∨joint≤1800∨cr≤0:=by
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
   have a9:=atom9 q gate.crossPlus73
   have a11:=atom11 q gate.crossFour73
   have a12:=atom12 q gate.cross3
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a35:=atom35 q fit.volume
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a120:=uADr q r.r1
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a137:=uon q mn
   have a138:=uk5 q r.r7
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a452:=uAwR q prices
   have a771:=uAx0 q prices
   have a808:=uAyH q prices
   have a818:=uAyN q prices
   have a974:=uwt q band
   have a975:=u4R q ex32
   have a976:=u4S q band
   have a980:=uwu q fst
   have a981:=uwv q shift
   have a995:=uAvm q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done58 (z:=q) (ufd q r.ha) (ufe q r.sn) (atom6 q bad6) (LF5267 q prices) (LF5268 q prices) (uiz q b.r3) (uiy q b.r0) (BF8050 q band) (BF8007 q band) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom7 q bad7) a9 (atom11 q gate.crossFour73) a12 a13 a17 a19 a35 a117 a118 a120 a122 a125 a127 a130 a133 a136 a137 a138 a285 a293 a294 a296 a301 a302 a306 a307 a311 a320 a327 a333 a341 a348 a349 a350 a452 a771 a808 a818 a980 a981 a974 a975 a976 a995
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a138:=uk5 q r.r7
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a348:=udh q b.n0
   have a858:=uCLz q prices
   by_contra! bad
   exact done59 (z:=q) a8 a9 a17 a35 a43 a125 a126 a130 a133 a136 a138 (ugM q bad) a285 a293 a294 a299 a301 a302 a303 a305 a307 a312 a313 a327 a333 a348 a858
theorem uDfT {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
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
 have fine512:=band.fine512 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a272:=uAZo q le
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a378:=give32 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a433:=give87 q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have a790:=uAyC q (by simpa only [q,mul_zero,add_zero] using prices)
 have a839:=uCLu q (by simpa only [q,mul_zero,add_zero] using prices)
 have a900:=uAgg q (by simpa only [q,mul_zero,add_zero] using prices)
 have a936:=uAzC q (by simpa only [q,mul_zero,add_zero] using prices)
 have a956:=uAzK q (by simpa only [q,mul_zero,add_zero] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 constructor
 ·by_contra! bad
  exact uB1u (z:=q) a10 a19 a30 a127 a130 a134 a140 a174 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a378 a790
 ·by_contra! bad
  exact uB1v (z:=q) a20 a127 a130 a134 a140 a174 a175 (uf9 q bad) a294 a300 a302 a320 a327 a333 a341 a345 a348 a349 a433 a900 a956
 ·by_contra! bad
  exact uB1w (z:=q) a307 a378 a936 (LF5168 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5169 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a13 a30 (atom34 q bad) a127 a130 a134 a139 a174 a293 a294 a300 a302 a327 a333 a341 a345 a348 a350 a433 a839 a900
 ·by_contra! bad
  exact uB1x (z:=q) a9 a20 a127 a130 a134 a140 a174 a175 (ugA q bad) a294 a300 a302 a307 a320 a327 a333 a341 a345 a348 a378 a433
 ·by_contra! bad
  exact uB1y (z:=q) a30 (give86 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5170 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a12 a127 a130 a134 a140 a174 a175 (ugL q bad) a294 a300 a302 a307 a320 a327 a333 a341 a345 a348 a378 a433 a839
 ·by_contra! bad
  exact uB1z (z:=q) a349 (by change (-1)*q.dt≤0;norm_num[q]) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))≤0;dsimp only [q];linarith only [e75]) (LF5169 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5171 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (give86 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (BF8042 q band) a13 a30 a127 a130 a134 a139 a174 (ugK q bad) a293 a294 a300 a302 a327 a333 a341 a345 a348 a350 a433 a839 a900
 ·by_contra! bad
  exact uB10 (z:=q) a12 a13 a30 a127 a130 a134 a139 a140 a174 (ugJ q bad) a293 a294 a300 a302 a327 a333 a345 a348 a350 a433 a839
 ·by_contra! bad
  exact uB11 (z:=q) a9 a20 a30 a127 a130 a134 a140 a174 (ugC q bad) a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a378 a433
 ·by_contra! bad
  exact uB12 (z:=q) a12 a30 a122 a127 a130 a134 a139 a174 a175 (ugE q bad) a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a350 a433 a790 a900 a991
 ·by_contra! bad
  exact uBtN (z:=q) a10 a13 a122 a127 a130 a134 a139 a174 a175 (ugB q bad) a272 a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a350 a433 a790 a900 a936 a956 a981 a986
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB13 (z:=q) a9 (by change (-1)*q.dt≤0;norm_num[q]) (LF5172 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5173 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a293 a30 (BF8042 q band) a20 a115 a118 a127 a130 a134 a174 a175 (uhR q badx6) a294 a300 a302 a320 a327 a341 a345 a348 a349 a433 a900 a956
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB14 (z:=q) a12 a30 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a350 a433 a839 a900
theorem uCYD {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have a35:=atom35 q fit.volume
 have a43:=atom43 q fit.area
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a274:=u3r q ri
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a432:=give86 q prices
 have a675:=uAxO q prices
 have a676:=uAxP q prices
 have a736:=uAxl q prices
 have a846:=uAyc q prices
 have a869:=uAyj q prices
 have a877:=uAgV q prices
 have a900:=uAgg q prices
 have a936:=uAzC q prices
 have a956:=uAzK q prices
 have a980:=uwu q fst
 have a981:=uwv q shift
 have a995:=uAvm q geo.tr.1
 have a996:=uCGI q band
 have a997:=uATc q geo.tr.2
 constructor
 ·by_contra! bad
  exact done60 (z:=q) a349 (LF5168 q prices) (LF5172 q prices) a320 a293 (uiY q bound) a304 (LF5173 q prices) a30 a996 a10 (atom11 q gate.crossFour73) a125 a126 a130 a133 a138 a174 a175 (ugD q bad) a294 a301 a302 a305 a307 a313 a327 a333 a341 a348 a350 a936
 ·by_contra! bad
  exact done61 (z:=q) a8 a43 a127 a130 a133 a138 a174 a175 (ugb q bad) a274 a294 a302 a304 a320 a327 a333 a341 a350 a432 a900 a956
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done62 (z:=q) (uiy q b.r0) (LF5271 q prices) (LF5170 q prices) (LF5171 q prices) a348 (by change ((-1)*q.x20+((-1)*q.x27+q.x8))≤0;dsimp only [q];ring_nf <;> norm_num) (give87 q prices rfl (by dsimp only[q];linarith only[ht,hu])) (LF5169 q prices) (uiz q b.r3) a8 a19 a30 a35 a115 a118 a122 a127 a130 a133 a138 a174 a175 a293 a294 a298 a302 a304 a320 a327 a333 a341 a347 a349 a350 a432 a675 a676 a736 a846 a869 a877 a900 a956 a980 a981 a996 a995 a997 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a174:=um3 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a432:=give86 q prices
   have a675:=uAxO q prices
   have a736:=uAxl q prices
   have a846:=uAyc q prices
   have a869:=uAyj q prices
   have a877:=uAgV q prices
   have a900:=uAgg q prices
   have a980:=uwu q fst
   have a998:=uAvn q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done63 (z:=q) (uwd q b.r2) (uiy q b.r0) (LF5169 q prices) (LF5171 q prices) (atom12 q gate.cross3) (atom6 q bad6) (LF5272 q prices) (LF5170 q prices) (BF8051 q band) (atom2 q bad3) (atom3 q bad4) (atom7 q bad7) a13 a17 a30 a118 a122 a125 a127 a130 a133 a138 a174 a285 a293 a294 a295 a296 a302 a306 a311 a320 a327 a341 a348 a349 a350 a432 a675 a736 a846 a869 a877 a900 a980 a998
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a676:=uAxP q prices
   have a790:=uAyC q prices
   have a877:=uAgV q prices
   by_contra! bad
   exact done64 (z:=q) (uwd q b.r2) (uiY q bound) (uf5 q r.tn) (atom30 q fine512) (by change ((-19610)+(q.x4+q.x5))≤0;dsimp only [q];linarith only [fit.low]) (by change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0;dsimp only [q];linarith only [fit.width]) (by change ((-346100)+(q.x1+(3*q.x4+3*q.x5)))≤0;dsimp only [q];linarith only [fit.range]) (LF5170 q prices) a9 a10 a17 a43 a125 a126 a133 a138 a174 a175 (ugM q bad) a285 a294 a302 a303 a305 a306 a307 a312 a313 a327 a333 a341 a348 a676 a790 a877
theorem uDfU {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q triple
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a143:=ume q cut
 have a144:=uph q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a383:=give37 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a407:=give61 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a408:=give62 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a425:=give79 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a437:=give91 q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a450:=uCIg q (by simpa only [q,mul_zero,add_zero] using prices)
 have a455:=uCIj q (by simpa only [q,mul_zero,add_zero] using prices)
 have a470:=uCIp q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a660:=uCKn q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have a700:=uAxX q (by simpa only [q,mul_zero,add_zero] using prices)
 have a788:=uAx7 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a857:=uCLy q (by simpa only [q,mul_zero,add_zero] using prices)
 constructor
 ·by_contra! bad
  exact uB15 (z:=q) a9 a19 a65 a127 a130 a134 a140 a143 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a345 a348 a437 a660 a788
 ·by_contra! bad
  exact uB16 (z:=q) a9 a20 a65 a127 a130 a134 a140 a143 (uf9 q bad) a293 a294 a302 a320 a327 a333 a348 a349 a407 a408 a700
 ·by_contra! bad
  exact uB17 (z:=q) (atom12 q gate.cross3) a348 (uAxJ q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a788 a857 (by change (-1)*q.dt≤0;norm_num[q]) (LF5174 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a144 a341 (BF8022 q band) (BF8030 q band) (BF8043 q gate.crossEven75) a13 (atom34 q bad) a65 a127 a130 a134 a140 a143 a293 a294 a300 a302 a307 a320 a327 a333 a345 a349 a350 a455 a660
 ·by_contra! bad
  exact uB18 (z:=q) a9 a65 a127 a130 a134 a140 a143 (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a407 a437 a660 a700
 ·by_contra! bad
  exact uB19 (z:=q) (atom11 q gate.crossFour73) a65 a127 a130 a134 a139 a140 a143 (ugL q bad) a293 a294 a300 a302 a307 a327 a333 a345 a348 a425 a660 a700
 ·by_contra! bad
  exact uB2A (z:=q) a139 a307 a348 (by change (-1)*q.dt≤0;norm_num[q]) (uAxJ q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5174 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a144 a341 (BF8022 q band) (BF8030 q band) (BF8043 q gate.crossEven75) a13 a65 a127 a130 a134 a140 a143 (ugK q bad) a293 a294 a300 a302 a320 a327 a333 a345 a350 a425 a450 a455 a660
 ·by_contra! bad
  exact uB2B (z:=q) (atom12 q gate.cross3) a349 a350 a788 a857 (by change (-1)*q.dt≤0;norm_num[q]) (uAxJ q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (LF5174 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a341 (BF8022 q band) (BF8030 q band) a13 a65 a127 a130 a134 a140 a143 (ugJ q bad) a293 a294 a300 a302 a307 a320 a327 a333 a345 a348 a450 a455 a660
 ·by_contra! bad
  exact uB2C (z:=q) a9 a65 a127 a130 a134 a140 a143 (ugC q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a348 a383 a407 a437
 ·by_contra! bad
  exact uB2D (z:=q) (atom12 q gate.cross3) a127 a13 a134 a143 a144 (by change q.dt≤0;norm_num[q]) (ug9 q b.p12) (BF8003 q geo.tr.1) (atom11 q gate.crossFour73) a65 a130 a140 (ugE q bad) a293 a294 a302 a320 a327 a333 a341 a345 a348 a350 a450 a660 a700 a788 a857
 ·by_contra! bad
  exact uBtO (z:=q) (atom11 q gate.crossFour73) a127 a134 a139 a143 (uqA q b.hz) a857 (uAxJ q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (by change (-1)*q.dt≤0;norm_num[q]) (atom12 q gate.cross3) (ug9 q b.p12) a13 (give92 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) (BF8003 q geo.tr.1) a10 a65 a130 a140 (ugB q bad) a293 a294 a300 a302 a320 a327 a333 a341 a346 a348 a350 a408 a470 a660 a788
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB2E (z:=q) (by change (-1)*q.dt≤0;norm_num[q]) (LF5177 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a9 a20 a65 a115 a118 a127 a130 a134 a143 a144 (uhR q badx6) a294 a300 a302 a320 a327 a348 a349 a407 a700
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB2F (z:=q) a348 a425 (LF5174 q (by simpa only [q,mul_zero,add_zero,zero_add] using prices)) a13 a65 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a345 a349 a450 a455 a660 a857
theorem uCYE {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have a65:=atom65 q triple
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a143:=ume q cut
 have a274:=u3r q ri
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a471:=uCIq q prices
 have a659:=uAxJ q prices
 have a700:=uAxX q prices
 have a768:=uAf9 q prices
 have a788:=uAx7 q prices
 have a801:=uAyF q prices
 have a870:=uAyk q prices
 have a980:=uwu q fst
 constructor
 ·by_contra! bad
  exact done65 (z:=q) a10 (atom11 q gate.crossFour73) a65 a125 a130 a133 a138 a143 (ugD q bad) a293 a294 a301 a302 a305 a313 a320 a327 a333 a348 a350 a700 a788
 ·by_contra! bad
  exact done66 (z:=q) (uiy q b.r0) (uiz q b.r3) a301 a659 (atom8 q gate.cross15) a10 a35 a65 a127 a130 a138 a143 (ugb q bad) a274 a293 a294 a302 a304 a307 a320 a327 a333 a349 a350 a471 a700
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done67 (z:=q) a10 a19 a35 a65 a115 a118 a122 a127 a130 a133 a138 a143 a293 a294 a297 a302 a304 a307 a320 a327 a333 a346 a347 a349 a471 a659 a768 a801 a870 a980 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have a11:=atom11 q gate.crossFour73
   have a17:=atom17 q failB
   have a65:=atom65 q triple
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a143:=ume q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a768:=uAf9 q prices
   have a801:=uAyF q prices
   have a870:=uAyk q prices
   have a980:=uwu q fst
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done68 (z:=q) (atom2 q bad3) (atom4 q bad2) (atom6 q bad6) (atom11 q gate.crossFour73) a17 a65 a118 a122 a125 a127 a130 a133 a138 a143 a285 a293 a294 a295 a296 a306 a307 a311 a320 a327 a768 a801 a870 a980
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a65:=atom65 q triple
   have a125:=ud8 q r.r0
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a143:=ume q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a348:=udh q b.n0
   have a438:=give92 q prices
   have a659:=uAxJ q prices
   have a768:=uAf9 q prices
   by_contra! bad
   exact done69 (z:=q) a10 a17 a35 a43 a65 a125 a133 a138 a143 (ugM q bad) a285 a293 a294 a301 a302 a303 a305 a306 a312 a313 a320 a327 a333 a348 a438 a659 a768
theorem uDfV {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a189:=um4 q cut
 have a190:=unM q mn
 have a234:=uAR1 q tFee
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a545:=uAfm q (by simpa only [q,mul_zero,add_zero] using prices)
 have a560:=uAfo q (by simpa only [q,mul_zero,add_zero] using prices)
 have a784:=uCLe q (by simpa only [q,mul_zero,add_zero] using prices)
 have a856:=uAgQ q (by simpa only [q,mul_zero,add_zero] using prices)
 have a862:=uAgT q (by simpa only [q,mul_zero,add_zero] using prices)
 have a906:=uAyx q (by simpa only [q,mul_zero,add_zero] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2G (z:=q) a19 a115 a118 a127 a189 a190 a234 (ugS q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a350 a560 a862 a906
  ·exact uB2H (z:=q) a19 a115 a118 a127 a130 a189 a190 a234 (ugS q bad) a294 a300 a302 a320 a331 a341 a350 a560 a862 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2I (z:=q) a20 a30 a115 a118 a127 a189 a190 a234 (uf9 q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a545 a906
  ·exact uB2J (z:=q) a20 a30 a115 a118 a127 a130 a189 a190 a234 (uf9 q bad) a294 a300 a302 a320 a331 a341 a348 a545 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2K (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a189 a190 a234 a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a560 a784
  ·exact uB2L (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a130 a134 a189 a190 a234 a294 a300 a302 a320 a327 a341 a348 a350 a560 a784
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2M (z:=q) a20 a30 a115 a118 a127 a189 a190 a234 (ugA q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a560 a862 a906
  ·exact uB2N (z:=q) a20 a30 a115 a118 a127 a130 a189 a190 a234 (ugA q bad) a294 a300 a302 a320 a331 a341 a560 a862 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2O (z:=q) (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a189 a190 a234 (ugL q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a545 a906
  ·exact uB2P (z:=q) (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a130 a189 a190 a234 (ugL q bad) a294 a300 a302 a320 a331 a341 a348 a545 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2Q (z:=q) a13 a30 a115 a118 a127 a189 a190 a234 (ugK q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a560 a784
  ·exact uB2R (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 a234 (ugK q bad) a294 a300 a302 a320 a327 a341 a348 a350 a560 a784
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2S (z:=q) a13 a30 a115 a118 a127 a189 a190 a234 (ugJ q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a560 a784
  ·exact uB2T (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 a234 (ugJ q bad) a294 a300 a302 a320 a327 a341 a348 a350 a560 a784
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2U (z:=q) a20 a30 a115 a118 a127 a189 a190 a234 (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a560 a906
  ·exact uB2V (z:=q) a20 a30 a115 a118 a127 a130 a189 a190 a234 (ugC q bad) a294 a300 a302 a320 a331 a341 a348 a560 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2W (z:=q) a13 a30 a127 a130 a134 a189 a190 a234 (ugE q bad) a294 a300 a302 a320 (ubz q pos) a327 a348 a560 a784 a856 a862
  ·exact uB2X (z:=q) a13 a30 a127 a134 a140 a189 a190 a234 (ugE q bad) a294 a300 a302 a307 a320 a327 a333 a348 a350 a784 a856 a862
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtP (z:=q) a19 a30 a127 a130 a134 a189 a190 a234 (ugB q bad) a294 a302 a320 (ubz q pos) a327 a348 a350 a545 a560 a856
  ·exact uBtQ (z:=q) a19 a30 a127 a130 a134 a140 a189 a190 a234 (ugB q bad) a294 a302 a320 a327 a333 a348 a350 a545 a560 a856
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2Y (z:=q) (ulD q badx23) a30 a906 (LF5178 q (by simpa only [q,mul_zero,add_zero,zero_add] using spprices)) a20 a115 a118 a127 a189 a190 a234 (uhR q badx6) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a349 a545
  ·exact uB2Z (z:=q) (ulD q badx23) a30 a906 (LF5178 q (by simpa only [q,mul_zero,add_zero,zero_add] using spprices)) a20 a115 a118 a127 a130 a189 a190 a234 (uhR q badx6) a294 a300 a302 a320 a331 a341 a348 a349 a545
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2a (z:=q) a13 a30 a127 a130 a134 a189 a190 a234 (ugj q badL) a294 a300 a302 a307 a320 (ubz q pos) a327 a348 a545 a784 a906
  ·exact uB2b (z:=q) a13 a30 a127 a134 a140 a189 a190 a234 (ugj q badL) a294 a300 a302 a320 a327 a333 a341 a348 a350 a545 a784 a906
theorem uCYF {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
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
 have a189:=um4 q cut
 have a190:=unM q mn
 have a234:=uAR1 q tFee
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
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a545:=uAfm q prices
 have a560:=uAfo q prices
 have a709:=uAxe q prices
 have a819:=uAgH q prices
 have a856:=uAgQ q prices
 have a862:=uAgT q prices
 have a966:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done70 (z:=q) a10 a19 a30 a115 a117 a126 a189 a190 a234 (ugD q bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a350 a856 a862
  ·exact done71 (z:=q) a10 a19 a30 a115 a117 a125 a126 a133 a189 a190 a234 (ugD q bad) a301 a302 a305 a313 a320 a327 a341 a348 a350 a856 a862
 ·by_contra! bad
  exact done72 (z:=q) a19 a30 a115 a118 a127 a130 a189 a234 (ugb q bad) a294 a298 a302 a307 a320 a331 a341 a350 a856 a862
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done73 (z:=q) a30 a114 a115 a118 a122 a127 a130 a189 a190 a234 a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a341 a346 a348 a349 a350 a545 a560 a709 a819 a856 a862 a966 (uhm q ⟨ht,bad⟩)
  ·exact done74 (z:=q) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))≤0;dsimp only [q];linarith only [band.xx]) (LF5274 q prices) (LF5275 q prices) a30 a115 a118 a127 a130 a189 a190 a234 a294 a297 a298 a302 a320 a331 a341 a346 a348 a349 a350 a545 a560 a709 a819 a856 a862 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a234:=uAR1 q tFee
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
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a545:=uAfm q prices
   have a709:=uAxe q prices
   have a819:=uAgH q prices
   have a856:=uAgQ q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact done75 (z:=q) (udr q b.p10) (udt q b.n3) (atom6 q bad6) (atom7 q bad7) (by change (-1)*q.l≤0;dsimp only [q];linarith only [ln]) (by change ((-1)*q.db+q.g)≤0;dsimp only [q];linarith only [gm]) (LF5274 q prices) (LF5275 q prices) (atom30 q fine512) (atom2 q bad3) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))≤0;dsimp only [q];linarith only [band.xx]) (LF5276 q prices) (BF8033 q band) (atom3 q bad4) a17 a115 a117 a126 a189 a190 a234 a285 a294 a295 a303 a305 a306 a312 a313 a320 (ubz q pos) a341 a348 a349 a545 a709 a819 a856
   ·exact done76 (z:=q) (udr q b.p10) (udt q b.n3) (atom6 q bad6) (atom7 q bad7) (by change (-1)*q.l≤0;dsimp only [q];linarith only [ln]) (by change ((-1)*q.db+q.g)≤0;dsimp only [q];linarith only [gm]) (LF5274 q prices) (LF5275 q prices) (atom30 q fine512) (ud3 q b.p8) (atom2 q bad3) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))≤0;dsimp only [q];linarith only [band.xx]) (LF5276 q prices) (BF8033 q band) (atom3 q bad4) a17 a115 a117 a125 a126 a133 a189 a190 a234 a285 a294 a295 a303 a305 a306 a312 a313 a320 a327 a341 a348 a349 a545 a709 a819 a856
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a10:=atom10 q gate.crossFour68
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a234:=uAR1 q tFee
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a560:=uAfo q prices
   have a819:=uAgH q prices
   have a862:=uAgT q prices
   have a906:=uAyx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact done77 (z:=q) a10 a115 a118 a125 a127 a189 a190 a234 (ugM q bad) a294 a301 a302 a306 a320 (ubz q pos) a331 a341 a348 a350 a560 a819 a862 a906
   ·exact done78 (z:=q) a10 a115 a118 a125 a130 a133 a189 a190 a234 (ugM q bad) a294 a301 a302 a306 a320 a327 a331 a341 a348 a350 a560 a819 a862 a906
end ProximityPrize.SubmissionBinaryLower.ucl
