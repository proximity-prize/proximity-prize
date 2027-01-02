import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
import ProximityPrize.SubmissionBinaryLower.BetaTapeSecond70
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
local notation:max "Q1" h:max g:max => (by clear * - h g;omega)
local notation "oQ" => (by decide)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
private abbrev _k:=FQ.E.k
private abbrev _a:=FQ.E.add
private abbrev _s:=FQ.E.sub
private abbrev _m:=FQ.E.mul
private abbrev _g:=FQ.E.neg
private abbrev _l:=FQ.R.le
private abbrev _t:=FQ.R.lt
private abbrev wk:FQ.E:=.v 0
private abbrev wl:FQ.E:=.v 1
private abbrev wz:FQ.E:=.v 2
private abbrev wn:FQ.E:=.v 3
private abbrev wD:FQ.E:=.v 4
private abbrev wK:FQ.E:=.v 5
private abbrev wX:FQ.E:=.v 6
private abbrev wY:FQ.E:=.v 7
private abbrev ub:FQ.E:=.v 8
private abbrev uJ:FQ.E:=.v 9
private abbrev va:FQ.E:=.v 10
private abbrev vb:FQ.E:=.v 11
private abbrev wV:FQ.E:=.v 13
private abbrev ue:FQ.E:=.v 14
private abbrev vc:FQ.E:=.v 15
private abbrev uG:FQ.E:=.v 17
private abbrev we:FQ.R:=(_l (_k 0) wY)
private abbrev wf:FQ.R:=(_l (_k 0) wX)
private abbrev wh:FQ.R:=(_l (_k 0) (_s (_k 1) wK))
private abbrev uW:FQ.R:=(_l (_k 0) uJ)
private abbrev wi:FQ.R:=(_l (_k 0) wD)
private abbrev wA:FQ.R:=(_l (_k 0) (_g (_s (_s (_s (_m 2 ub) wl) wD) wz)))
private abbrev wr:FQ.R:=(_l (_k 0) (_s (_k 1) wz))
private abbrev wx:FQ.R:=(_l (_k 0) (_a wD (_k 1)))
private abbrev ve:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk))) (_m 1470912 wD)) (_m 315511 wz)) (_m 1472734 wk)) (_m 5000 uJ)) (_m 1562000 va)) (_m 56791 wX)) (_m 224671 wY)) (_m 1003588 wK)) (_k 0))))
private abbrev wC:FQ.R:=(_l (_k 0) (_g wz))
private abbrev wm:FQ.R:=(_t wz (_k 1))
private abbrev wF:FQ.R:=(_l (_k 0) (_s wl wK))
private abbrev wN:FQ.R:=(_l (_k 0) wz)
private abbrev wQ:FQ.R:=(_l (_k 0) wl)
private abbrev wg:FQ.R:=(_l (_k 0) wV)
private abbrev wu:FQ.R:=(_l (_k 0) (_g wk))
private abbrev wR:FQ.R:=(_l (_k 0) (_s (_s (_s (_m 2 ub) wl) wD) wz))
private abbrev wp:FQ.R:=(_l (_k 0) (_s (_a (_a wl wz) wn) (_m 2 wk)))
private abbrev wE:FQ.R:=(_l (_k 0) (_s wk (_k 1)))
private abbrev wJ:FQ.R:=(_l (_k 0) (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)))
private abbrev vf:FQ.R:=(_l (_k 0) (_a (_s uJ wk) (_k 2)))
private abbrev wB:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) (_k 1)))
private abbrev wO:FQ.R:=(_l (_k 0) (_g (_a (_s wK wl) (_m 2 ue))))
private abbrev wT:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) (_k 7)))
private abbrev vd:FQ.R:=(_l (_k 0) va)
private abbrev ut:FQ.R:=(_l (_k 0) (_s wz (_k 1)))
private abbrev wH:FQ.R:=(_l (_k 1) ub)
private abbrev w7:FQ.R:=(_l (_k 0) wk)
private abbrev w8:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) (_m 4 wl)) (_m 4 wD)))
private abbrev ug:FQ.R:=(_l (_k 0) (_a (_s wK wl) (_m 2 ue)))
private abbrev ws:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk))) (_m 1475712 wD)) (_m 191351 wz)) (_m 1477322 wk)) (_m 2766709 wV)) (_m 56791 wX)) (_m 224671 wY)) (_m 1003588 wK)) (_k 0))))
private abbrev wt:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk))) (_m 1475712 wD)) (_m 193351 wz)) (_m 1493322 wk)) (_m 2782709 wV)) (_m 56791 wX)) (_m 224671 wY)) (_m 979588 wK)) (_k 0))))
private abbrev w9:FQ.R:=(_l (_k 0) wn)
private abbrev ua:FQ.R:=(_l (_k 0) (_s (_s (_a (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) (_m 4 wD)) (_m 4 wl)) (_m 4 wz)))
private abbrev wI:FQ.R:=(_l (_k 0) (_g wK))
private abbrev uh:FQ.R:=(_l (_k 0) (_s (_s (_s (_a (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) (_m 3 wz)) wl) (_m 16 wk)) (_m 3 wD)))
private abbrev wy:FQ.R:=(_l (_k 0) (_a (_s wV wk) (_k 1)))
private abbrev wP:FQ.R:=(_l (_k 1) wk)
private abbrev w6:FQ.R:=(_l (_k 0) (_s (_s (_a (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) (_m 5 wz)) (_m 3 wl)) (_m 32 wk)))
private abbrev uB:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) wl))
private abbrev uf:FQ.R:=(_t wn (_k 0))
private abbrev uC:FQ.R:=(_l (_k 2) ue)
private abbrev wW:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) (_k 16)))
private abbrev ul:FQ.R:=(_t wn (_k 1))
private abbrev uH:FQ.R:=(_l (_k 1) wn)
private abbrev uI:FQ.R:=(_l (_k 0) (_g wl))
private abbrev uV:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk))) (_m 2257344 wD)) (_m 255312 wz)) (_m 2257169 wk)) (_m 2906816 uJ)) (_m 56791 wX)) (_m 224671 wY)) (_m 1003588 wK)) (_k 6226243))))
private abbrev wU:FQ.R:=(_l (_k 0) wK)
private abbrev uw:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) wl) (_m 3 wz)))
private abbrev uj:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) (_k 12)))
private abbrev uk:FQ.R:=(_l (_k 1) ue)
private abbrev ur:FQ.R:=(_l (_k 2) ub)
private abbrev u1:FQ.R:=(_t wl (_k 1))
private abbrev wL:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk))) (_m 1475712 wD)) (_m 191351 wz)) (_m 1477322 wk)) (_m 2766709 wV)) (_m 56791 wX)) (_m 224671 wY)) (_m 1003588 wK)) (_k 3014490))))
private abbrev u2:FQ.R:=(_t ue (_k 2))
private abbrev ux:FQ.R:=(_t ub (_k 2))
private abbrev vv:FQ.R:=(_l (_k 1) wl)
private abbrev wM:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk))) (_m 1475712 wD)) (_m 193351 wz)) (_m 1493322 wk)) (_m 2782709 wV)) (_m 56791 wX)) (_m 224671 wY)) (_m 979588 wK)) (_k 3014490))))
private abbrev wS:FQ.R:=(_t wk (_k 1))
private abbrev vw:FQ.R:=(_t ub (_k 3))
private abbrev uN:FQ.R:=(_l (_k 0) (_g (_s wl (_k 1))))
private abbrev uO:FQ.R:=(_l (_k 0) (_s wl (_k 1)))
private abbrev vt:FQ.R:=(_l (_k 0) (_g (_s wk (_m 2 vb))))
private abbrev up:FQ.R:=(_t ub (_k 1))
private abbrev uD:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) wl) (_k 11)))
private abbrev uX:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) (_k 8)))
private abbrev uY:FQ.R:=(_l (_k 0) (_s (_s wD wl) (_k 1)))
private abbrev uZ:FQ.R:=(_l (_k 3) ub)
private abbrev uE:FQ.R:=(_l (_k 1) wz)
private abbrev u0:FQ.R:=(_l (_k 0) (_s wk (_k 5)))
private abbrev uu:FQ.R:=(_t ue (_k 1))
private abbrev uq:FQ.R:=(_l (_k 0) (_s (_k 1) wk))
private abbrev uc:FQ.R:=(_l (_k 0) (_s wk (_k 3)))
private abbrev uv:FQ.R:=(_t wD (_k 0))
private abbrev ui:FQ.R:=(_t (_s (_a (_a wl wz) wn) (_m 2 wk)) (_k 0))
private abbrev ud:FQ.R:=(_l (_k 0) (_s wV wk))
private abbrev vu:FQ.R:=(_l (_k 0) (_s (_k 3) wk))
private abbrev uM:FQ.R:=(_l (_k 0) (_s wn (_m 2 uG)))
private abbrev vs:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) (_m 4 wl)) (_m 4 wD)) (_k 16)))
private abbrev uF:FQ.R:=(_l (_k (-1)) wn)
private abbrev us:FQ.R:=(_l (_k (-1)) (_s (_a (_m 2 wl) (_m 5 wn)) (_m 2 wk)))
private abbrev vD:FQ.R:=(_l (_k 0) (_a (_s (_k 1) wn) (_m 2 uG)))
private abbrev vE:FQ.R:=(_t (_s (_a (_m 2 wl) (_m 5 wn)) (_m 2 wk)) (_k 1))
private abbrev u6:FQ.R:=(_t wn (_k (-1)))
private abbrev vF:FQ.R:=(_l (_k 3) ue)
private abbrev vG:FQ.R:=(_t wl (_k 3))
private abbrev u7:FQ.R:=(_l (_k 1) (_s (_a (_m 2 wl) (_m 5 wn)) (_m 2 wk)))
private abbrev vH:FQ.R:=(_t ue (_k 3))
private abbrev uA:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk))) (_m 1475712 wD)) (_m 191351 wz)) (_m 1477322 wk)) (_m 2766709 wV)) (_m 56791 wX)) (_m 224671 wY)) (_m 1003588 wK)) (_k 3936928))))
private abbrev vI:FQ.R:=(_t vb (_k 1))
private abbrev uy:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk))) (_m 1475712 wD)) (_m 193351 wz)) (_m 1493322 wk)) (_m 2782709 wV)) (_m 56791 wX)) (_m 224671 wY)) (_m 979588 wK)) (_k 6291243))))
private abbrev uz:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk))) (_m 1475712 wD)) (_m 193351 wz)) (_m 1493322 wk)) (_m 2782709 wV)) (_m 56791 wX)) (_m 224671 wY)) (_m 979588 wK)) (_k 3936928))))
private abbrev u3:FQ.R:=(_l (_k 0) (_s (_a (_m 2 wl) (_m 5 wn)) (_m 2 wk)))
private abbrev vB:FQ.R:=(_t wn (_k (-2)))
private abbrev u4:FQ.R:=(_l (_k (-2)) wn)
private abbrev vC:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) (_k (-3))))
private abbrev u5:FQ.R:=(_t (_s (_a (_m 2 wl) (_m 5 wn)) (_m 2 wk)) (_k 0))
private abbrev uQ:FQ.R:=(_l (_k 0) (_s wk (_k 2)))
private abbrev uR:FQ.R:=(_l (_k 0) uG)
private abbrev uP:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk))) (_m 1475712 wD)) (_m 191351 wz)) (_m 1477322 wk)) (_m 2766709 wV)) (_m 56791 wX)) (_m 224671 wY)) (_m 1003588 wK)) (_k 6291243))))
private abbrev vx:FQ.R:=(_l (_k 0) (_s (_k (-5)) (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk))))
private abbrev vy:FQ.R:=(_l (_k 0) (_s wl (_k 8)))
private abbrev vz:FQ.R:=(_l (_k 0) (_s (_k 6) wl))
private abbrev vA:FQ.R:=(_l (_k 0) (_s wD (_k 5)))
private abbrev vJ:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 wl) (_m 20 wn)) (_m 8 wk)) wl) (_k 0)))
private abbrev u8:FQ.R:=(_l (_k 0) (_s (_a (_a wl wD) wz) (_m 2 ub)))
private abbrev u9:FQ.R:=(_t (_s (_a (_a wl wz) wn) (_m 2 wk)) (_k 2))
private abbrev vK:FQ.R:=(_l (_k 0) (_s (_m 2 vc) (_s (_a (_a wl wz) wn) (_m 2 wk))))
namespace m4t
def Wa:Int:=224671
def Wb:Int:=56791
def Wf:Int:=1003588
def WN:Int:=5000
def WO:Int:=1562000
def WF:Int:=2906816
def Wc:Int:=1475712
def WP:Int:=217832
def WQ:Int:=2257344
def Wd:Int:=315536
def Wr:Int:=3594736
def Ws:Int:=908656
def WG:Int:=4356640
def WH:Int:=255312
def We:Int:=2782709
def Wg:Int:=2766709
def WR:Int:=2257169
def Wz:Int:=16057408
def WS:Int:=514688
def Wh:Int:=979588
def WI:Int:=2007176
def WT:Int:=1742656
def WU:Int:=80000
def Wt:Int:=1797368
def Wu:Int:=454328
def Wv:Int:=1123355
def Ww:Int:=283955
def Wi:Int:=6310720
def WA:Int:=5017940
def Wj:Int:=1289387
def Wk:Int:=193351
def Wl:Int:=191351
def WJ:Int:=24992000
def WB:Int:=8028704
def Wx:Int:=674013
def Wy:Int:=170373
def Wm:Int:=2951424
def WC:Int:=449342
def WD:Int:=113582
def WK:Int:=2392303
def WL:Int:=14727340
def Wn:Int:=1477322
def Wo:Int:=1262144
def WE:Int:=3010764
def Wp:Int:=1493322
def Wq:Int:=2524288
def WM:Int:=1056354
end m4t
open m4t
private abbrev uS:List FQ.C:=[⟨[uP,we,wx,uj,wg,wu,wC,wh,wf],[1,Wa,Wc,Wd,Wg,Wn,Wl,Wf,Wb]⟩,⟨[wE,wu],[1,1]⟩,⟨[uP,we,wx,wg,wy,wr,uB,wh,wf,uf],[7,1572697,10329984,11549997,7816966,1339457,Wq,7025116,397537,Wi]⟩,⟨[uP,we,wx,uj,wy,wr,wF,wQ,wf,w9],[8,Wt,11805696,1234901,22133672,1530808,WB,2286392,Wu,25787740]⟩,⟨[wx,wN,wR,wQ,(_t ub (_k 0))],[1,1,1,1,2]⟩,⟨[wT,ug,wh,w7,uu,uf],[1,8,8,8,16,20]⟩,⟨[wL,we,wx,wg,wu,wC,wh,wQ,wf,w9],[1,Wa,Wc,Wg,4001610,Wl,Wf,Wq,Wb,Wi]⟩,⟨[wx,wN,wO,wU,wR,uk,up],[1,1,1,1,1,2,2]⟩,⟨[wT,ug,wh,w7,u2,u6],[1,8,8,8,16,20]⟩,⟨[wL,we,wx,wg,wu,wC,wO,wU,wf,uk,uF],[1,Wa,Wc,Wg,4001610,Wl,Wq,1520700,Wb,5048576,Wi]⟩,⟨[wL,we,wx,wg,wu,wC,wh,wf,u3],[1,Wa,Wc,Wg,Wn,Wl,Wf,Wb,Wo]⟩,⟨[wx,wN,wO,wU,wR,uC,ux],[1,1,1,1,1,2,2]⟩,⟨[wT,ug,wh,w7,vB,vH],[1,8,8,8,20,16]⟩,⟨[wL,we,wg,wu,wC,wO,wA,wf,u4,uv,uC,ur],[1,Wa,Wg,4001610,1712051,Wf,1520700,Wb,Wi,44988,WI,3041400]⟩,⟨[wx,wN,wO,wU,wR,vF,vw],[1,1,1,1,1,2,2]⟩,⟨[wu,wE],[1,1]⟩,⟨[vC,u5],[1,4]⟩,⟨[wC,uD,vx,wA,uv,uZ],[1,1,1,1,1,2]⟩,⟨[(_l (_k 0) (_s (_k (-1)) wk)),w7],[1,1]⟩,⟨[uD,vy,u5],[1,1,4]⟩,⟨[wC,vz,wA,uv,uZ],[1,1,1,1,2]⟩,⟨[vA,uv],[1,1]⟩,⟨[wL,we,wg,wN,wu,wT,wF,wR,wf,wi,up],[1,Wa,Wg,812237,Wn,Wd,Wf,Wf,Wb,2479300,WI]⟩,⟨[wL,we,wg,wu,wC,wT,ug,wh,wA,wf,wH,uu],[1,Wa,Wg,Wn,1667063,Wd,Wc,2479300,Wc,Wb,Wm,Wm]⟩,⟨[wT,ug,wh,w7,u6,u2],[1,8,8,8,20,16]⟩,⟨[wL,we,wg,wu,wC,uD,wO,wh,wf,wi,uC],[1,Wa,Wg,Wn,Wl,Wd,Wd,688052,Wb,Wc,631072]⟩,⟨[wL,we,wg,wu,wC,wO,wU,wf,wi,uk,uF],[1,Wa,Wg,4001610,Wl,Wq,1520700,Wb,Wc,5048576,Wi]⟩,⟨[wT,(_t (_s (_a (_m 2 wl) (_m 5 wn)) (_m 2 wk)) (_k (-1)))],[1,4]⟩,⟨[wx,wE,ut,wT,wR,up,ul],[8,8,8,1,8,16,20]⟩,⟨[wL,we,wx,wy,wr,wT,wF,wQ,wf,uH],[8,Wt,11805696,22133672,1530808,1234901,WB,2286392,Wu,25787740]⟩,⟨[wL,we,wg,uq,ut,wF,wA,wf,wH,us,ui],[3,Wx,8300127,24266366,7395311,WE,4427136,Wy,8854272,6265732,12396500]⟩,⟨[wL,we,wx,wy,uc,wr,wh,wf,us],[1,Wa,Wc,Wg,Wj,Wl,Wf,Wb,Wo]⟩]
private lemma vL:FQ.bQm 0 uS=true:=by decide+kernel
private lemma wj(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC uS i).rs:=FQ.cTt e 0 uS vL i
private abbrev uT:List FQ.C:=[⟨[wL,we,wx,ud,wr,wE,wh,wf,us],[1,Wa,Wc,Wg,Wl,Wj,Wf,Wb,Wo]⟩,⟨[wL,we,wx,wg,wy,wr,uB,wh,wf,uf],[7,1572697,10329984,11549997,7816966,1339457,Wq,7025116,397537,Wi]⟩,⟨[wL,we,wy,wr,wh,wF,wA,wf,wH,wp,w9],[2,WC,5533418,4569027,1144925,862251,Wm,WD,5902848,1234901,11386539]⟩,⟨[wL,we,uX,wg,wy,wr,uY,wF,wQ,wf],[1,Wa,Wd,Wj,Wn,Wl,Wc,Wf,472124,Wb]⟩,⟨[wR,w7,wi,wJ,wN,uf,ux],[8,8,8,1,8,20,16]⟩,⟨[wR,wi,wE,ut,vJ,ux,ul],[7,7,8,7,1,14,20]⟩,⟨[uA,we,wi,wW,wg,wu,wC,wh,wf],[1,Wa,Wc,Wd,Wg,Wn,Wl,Wf,Wb]⟩,⟨[uQ,uq],[1,1]⟩,⟨[uA,we,wi,wW,wy,uc,wr,wh,wf],[1,Wa,Wc,Wd,Wg,Wj,Wl,Wf,Wb]⟩,⟨[uA,we,uQ,wi,wW,ud,wr,wh,wf],[1,Wa,Wj,Wc,Wd,Wg,Wl,Wf,Wb]⟩,⟨[(_l (_k 0) (_g wn)),wW,wE,uN],[20,1,8,8]⟩,⟨[uA,we,(_l (_k 0) (_s wn (_k 2))),wi,wW,wy,wr,uO,wh,wf],[8,Wt,25787740,11805696,1234901,22133672,1530808,10315096,WB,Wu]⟩,⟨[wR,(_l (_k 0) (_s wD (_k 1))),ut,uO,ux],[1,1,1,1,2]⟩,⟨[uA,we,u8,wW,wg,wy,wr,uN,wh,wf,ur],[1,Wa,Wc,Wd,Wj,Wn,1667063,Wc,Wf,Wb,Wm]⟩,⟨[ws,we,wi,wJ,wg,wN,wF,wf,ui,wS],[3,Wx,4427136,1197505,8300127,4443887,WE,Wy,WA,12460670]⟩,⟨[uq,wN,uw,ui,ul],[6,4,1,7,13]⟩,⟨[ws,we,wi,wJ,wy,uc,wh,wf,wm],[1,Wa,Wc,Wd,Wg,Wj,Wf,Wb,Wl]⟩,⟨[ws,we,wi,wJ,ud,wh,wf,wm,wP],[1,Wa,Wc,Wd,Wg,Wf,Wb,Wl,Wj]⟩,⟨[wu,wP],[1,1]⟩,⟨[uq,wN,wB,ui,ul],[8,8,1,8,12]⟩,⟨[ws,we,wi,wy,uc,wB,wh,wf,wm],[1,Wa,Wc,Wg,Wj,Wd,Wf,Wb,Wl]⟩,⟨[ws,we,wi,ud,wB,wh,wf,wm,wP],[1,Wa,Wc,Wg,Wd,Wf,Wb,Wl,Wj]⟩,⟨[wJ,wN,(_l (_k 0) (_s (_m 3 wl) (_m 8 wk))),ui],[1,20,4,20]⟩,⟨[ws,we,wi,wJ,wy,wF,wQ,wf,wm,uH],[8,Wt,11805696,1234901,22133672,WB,2286392,Wu,1530808,25787740]⟩,⟨[ws,we,wi,wg,wE,ua,wh,wf,wm,wp],[1,Wa,529104,Wg,1046966,236652,Wf,Wb,822423,1577680]⟩,⟨[ws,we,wi,wg,wE,uh,wh,wf,wm,wp],[1,Wa,2349504,Wg,3959606,291264,Wf,Wb,1550583,485440]⟩,⟨[ws,we,wi,wg,wE,w6,wh,wf,wm,wp],[5,Wv,7378560,13833545,43099150,Wo,WA,Ww,13578195,Wi]⟩,⟨[ws,we,wi,wg,wI,wB,ua,wf,wm,wp],[16,Wr,14747460,44267344,Wz,2093932,2215983,Ws,8970904,14773220]⟩,⟨[ws,we,wi,wg,wI,wB,uh,wf,wm,wp],[16,Wr,27410220,44267344,Wz,3676777,1266276,Ws,8970904,2110460]⟩,⟨[ws,we,wi,wg,wI,wB,w6,wf,wm,wp],[80,17973680,118056960,221336720,80287040,21549575,2954644,4543280,44854520,14773220]⟩,⟨[ws,we,wi,wg,wI,wE,ua,wf,wm,wp],[1,Wa,529104,Wg,Wf,1046966,236652,Wb,822423,1577680]⟩,⟨[ws,we,wi,wg,wI,wE,uh,wf,wm,wp],[1,Wa,2349504,Wg,Wf,3959606,291264,Wb,1550583,485440]⟩]
private lemma vM:FQ.bQm 0 uT=true:=by decide+kernel
private lemma wo(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC uT i).rs:=FQ.cTt e 0 uT vM i
private abbrev uU:List FQ.C:=[⟨[ws,we,wi,wg,wI,wE,w6,wf,wm,wp],[5,Wv,7378560,13833545,WA,43099150,Wo,Ww,13578195,Wi]⟩,⟨[ws,we,wi,wJ,wg,wI,uI,wf,wm,wp],[16,Wr,23611392,4309915,44267344,Wz,8863932,Ws,17834836,14773220]⟩,⟨[ws,we,wi,wg,wB,wF,wf,wm,wp,u1],[16,Wr,23611392,44267344,4309915,Wz,Ws,17834836,14773220,24921340]⟩,⟨[wi,wN,wR,vv,up],[1,1,1,1,2]⟩,⟨[ws,we,wg,uw,ua,wh,wA,wf,wm,wH,wS],[7,1572697,19366963,1048576,1160176,7025116,5689280,397537,5533761,11378560,10341254]⟩,⟨[ws,we,wg,wB,ug,wh,wA,wf,wm,wH,wS,uu],[1,Wa,Wg,Wd,Wc,2479300,Wc,Wb,1667063,Wm,Wn,Wm]⟩,⟨[w7,vD,wi,wN,wB,wR,ux,(_t uG (_k 0))],[8,20,8,8,1,8,16,40]⟩,⟨[ws,we,wi,wg,uw,wh,wA,wf,wm,ur,wS],[1,Wa,1160176,Wg,Wd,Wf,Wd,Wb,1453495,631072,Wn]⟩,⟨[ws,we,uM,wi,wg,wO,wU,wf,wm,wS,uk,uR],[1,Wa,Wi,Wc,Wg,Wq,1520700,Wb,Wl,4001610,5048576,12621440]⟩,⟨[ws,we,w7,wi,wg,w6,wh,wA,wf,wm,wH],[1,Wa,8619830,529104,Wg,Wd,Wf,946608,Wb,2715639,1893216]⟩,⟨[ws,we,wi,wg,ua,wh,wf,wm,wp,wP],[1,Wa,529104,Wg,236652,Wf,Wb,822423,1577680,1046966]⟩,⟨[ws,we,wi,wg,uh,wh,wf,wm,wp,wP],[1,Wa,2349504,Wg,291264,Wf,Wb,1550583,485440,3959606]⟩,⟨[ws,we,wi,wg,w6,wh,wf,wm,wp,wP],[5,Wv,7378560,13833545,Wo,WA,Ww,13578195,Wi,43099150]⟩,⟨[ws,we,wi,wg,wE,w8,wh,wf,wm,wp],[1,Wa,529104,Wg,1046966,236652,Wf,Wb,1769031,1577680]⟩,⟨[ws,we,wi,wJ,wg,wI,w8,wf,wm,wp],[16,Wr,14747460,2093932,44267344,Wz,2215983,Ws,17834836,14773220]⟩,⟨[ws,we,wg,wB,w8,wh,wA,wf,wm,wH,wS],[1,Wa,Wg,131072,184464,Wf,737856,Wb,929207,Wc,Wn]⟩,⟨[ws,we,wi,wg,w8,wh,wf,wm,wp,wP],[1,Wa,529104,Wg,236652,Wf,Wb,1769031,1577680,1046966]⟩,⟨[wi,wR,wQ,uE,up],[1,1,1,1,2]⟩,⟨[ws,we,wi,wg,wr,wu,wI,wB,wf],[1,Wa,Wc,Wg,Wl,Wn,Wf,Wd,Wb]⟩,⟨[ws,we,wJ,wg,wr,wu,wI,uI,wA,wf,wH],[1,Wa,Wd,Wg,1667063,Wn,Wf,Wc,Wc,Wb,Wm]⟩,⟨[ws,we,wg,wu,wB,wF,wA,wf,uE,wH,u9],[3,Wx,8300127,24266366,1566433,WE,4427136,Wy,7395311,8854272,12396500]⟩,⟨[w7,wB,uf,vG],[8,1,20,8]⟩,⟨[wB,vE],[1,4]⟩,⟨[ws,we,wi,wg,wr,wu,wh,wf,u7],[1,Wa,Wc,Wg,Wl,Wn,Wf,Wb,Wo]⟩,⟨[uM,uf,uR],[1,1,2]⟩,⟨[ws,we,wg,wr,wu,wh,wA,wQ,wf,wH,w9],[1,Wa,Wg,1667063,4001610,Wf,Wc,1048576,Wb,Wm,Wi]⟩,⟨[wC,uE],[1,1]⟩,⟨[uV,we,wx,uj,uW,wu,wC,wh,wf],[1,Wa,WQ,WP,WF,WR,WH,Wf,Wb]⟩,⟨[vt,wE,vI],[1,1,2]⟩,⟨[vK,uj,vu,ut,(_t vc (_k (-1))),ul],[8,1,8,8,16,12]⟩,⟨[uV,we,wx,vf,u0,wr,uB,wh,wf,ul],[7,1572697,15801408,20347712,6290185,1787184,WT,7025116,397537,WG]⟩,⟨[uV,we,wx,vf,u0,wr,vs,wh,wf,ul],[1,Wa,WS,WF,WK,WH,435664,Wf,Wb,WG]⟩]
private lemma vN:FQ.bQm 0 uU=true:=by decide+kernel
private lemma wq(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC uU i).rs:=FQ.cTt e 0 uU vN i
private abbrev uK:List FQ.C:=[⟨[ve,uW,we,wC,w8,(_l (_k 0) (_s wD (_k 1))),wB,wh,wf,vd,wp],[16,WU,Wr,9679164,2209101,14698188,2112708,Wz,Ws,WJ,WL]⟩,⟨[ve,uW,we,wi,wC,w8,wE,wh,wf,vd,wp],[1,WN,Wa,522504,1265169,237102,WM,Wf,Wb,WO,1580680]⟩,⟨[uy,we,wx,uj,wg,wu,wC,wh,wf],[1,Wa,Wc,Wd,We,Wp,Wk,Wh,Wb]⟩,⟨[uy,we,wx,wg,wy,wr,uB,wh,wf,uf],[7,1572697,10329984,11549997,7928966,1353457,Wq,6857116,397537,Wi]⟩,⟨[uy,we,wx,wy,wr,wU,wF,wf,w9,uq],[1,Wa,Wc,We,Wk,1544700,Wq,Wb,Wi,1234901]⟩,⟨[uy,we,wx,uj,wy,wr,wF,wf,w9,uc],[2,WC,Wm,386175,5565418,386702,1959176,WD,4897940,619598]⟩,⟨[uy,we,wx,uj,wr,wU,wF,wf,w9,ud],[8,Wt,11805696,1234901,1546808,2478392,10315096,Wu,25787740,22261672]⟩,⟨[wM,we,wx,wg,wu,wC,wh,wQ,wf,w9],[1,Wa,Wc,We,4017610,Wk,Wh,Wq,Wb,Wi]⟩,⟨[wM,we,wx,wg,wu,wC,wO,wU,wf,uk,uF],[1,Wa,Wc,We,4017610,Wk,Wq,1544700,Wb,5048576,Wi]⟩,⟨[wM,we,wx,wg,wu,wC,wh,wf,u3],[1,Wa,Wc,We,Wp,Wk,Wh,Wb,Wo]⟩,⟨[wM,we,wg,wu,wC,wO,wA,wf,u4,uv,uC,ur],[1,Wa,We,4017610,1738051,Wh,1544700,Wb,Wi,68988,1959176,3089400]⟩,⟨[wM,we,wg,wN,wu,wT,wF,wR,wf,wi,up],[1,Wa,We,786237,Wp,Wd,Wh,Wh,Wb,2455300,1959176]⟩,⟨[wM,we,wg,wu,wC,wT,ug,wh,wA,wf,wH,uu],[1,Wa,We,Wp,1669063,Wd,Wc,2455300,Wc,Wb,Wm,Wm]⟩,⟨[wM,we,wg,wu,wC,uD,wO,wh,wf,wi,uC],[1,Wa,We,Wp,Wk,Wd,Wd,664052,Wb,Wc,631072]⟩,⟨[wM,we,wg,wu,wC,wO,wU,wf,wi,uk,uF],[1,Wa,We,4017610,Wk,Wq,1544700,Wb,Wc,5048576,Wi]⟩,⟨[wM,we,wx,wy,wr,wT,wF,wQ,wf,uH],[8,Wt,11805696,22261672,1546808,1234901,7836704,2478392,Wu,25787740]⟩,⟨[wM,we,wg,uq,ut,wF,wA,wf,wH,us,ui],[3,Wx,8348127,24122366,7269311,2938764,4427136,Wy,8854272,6241732,12276500]⟩,⟨[wM,we,wx,wy,uc,wr,wh,wf,us],[1,Wa,Wc,We,Wj,Wk,Wh,Wb,Wo]⟩,⟨[wM,we,wx,ud,wr,wE,wh,wf,us],[1,Wa,Wc,We,Wk,Wj,Wh,Wb,Wo]⟩,⟨[wM,we,wx,wg,wy,wr,uB,wh,wf,uf],[7,1572697,10329984,11549997,7928966,1353457,Wq,6857116,397537,Wi]⟩,⟨[wM,we,wy,wr,wh,wF,wA,wf,wH,wp,w9],[2,WC,5565418,4573027,1096925,862251,Wm,WD,5902848,1234901,11386539]⟩,⟨[wM,we,uX,wg,wy,wr,uY,wF,wQ,wf],[1,Wa,Wd,Wj,Wp,Wk,Wc,Wh,496124,Wb]⟩,⟨[uz,we,wi,wW,wg,wu,wC,wh,wf],[1,Wa,Wc,Wd,We,Wp,Wk,Wh,Wb]⟩,⟨[uz,we,wi,wW,wy,uc,wr,wh,wf],[1,Wa,Wc,Wd,We,Wj,Wk,Wh,Wb]⟩,⟨[uz,we,uQ,wi,wW,ud,wr,wh,wf],[1,Wa,Wj,Wc,Wd,We,Wk,Wh,Wb]⟩,⟨[uz,we,(_l (_k 0) (_s wn (_k 2))),wi,wW,wy,wr,uO,wh,wf],[8,Wt,25787740,11805696,1234901,22261672,1546808,10315096,7836704,Wu]⟩,⟨[uz,we,u8,wW,wg,wy,wr,uN,wh,wf,ur],[1,Wa,Wc,Wd,Wj,Wp,1669063,Wc,Wh,Wb,Wm]⟩,⟨[wt,we,wi,wJ,wg,wN,wF,wf,ui,wS],[3,Wx,4427136,1191505,8348127,4317887,2938764,Wy,4897940,12316670]⟩,⟨[wt,we,wi,wJ,wy,uc,wh,wf,wm],[1,Wa,Wc,Wd,We,Wj,Wh,Wb,Wk]⟩,⟨[wt,we,wi,wJ,ud,wh,wf,wm,wP],[1,Wa,Wc,Wd,We,Wh,Wb,Wk,Wj]⟩,⟨[wt,we,wi,wy,uc,wB,wh,wf,wm],[1,Wa,Wc,We,Wj,Wd,Wh,Wb,Wk]⟩,⟨[wt,we,wi,ud,wB,wh,wf,wm,wP],[1,Wa,Wc,We,Wd,Wh,Wb,Wk,Wj]⟩]
private lemma vq:FQ.bQm 0 uK=true:=by decide+kernel
private lemma wv(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC uK i).rs:=FQ.cTt e 0 uK vq i
private abbrev uL:List FQ.C:=[⟨[wt,we,wi,wJ,wy,wF,wQ,wf,wm,uH],[8,Wt,11805696,1234901,22261672,7836704,2478392,Wu,1546808,25787740]⟩,⟨[wt,we,wi,wg,wE,ua,wh,wf,wm,wp],[1,Wa,529104,We,1030966,236652,Wh,Wb,824423,1577680]⟩,⟨[wt,we,wi,wg,wE,uh,wh,wf,wm,wp],[1,Wa,2349504,We,3943606,291264,Wh,Wb,1552583,485440]⟩,⟨[wt,we,wi,wg,wE,w6,wh,wf,wm,wp],[5,Wv,7378560,13913545,43019150,Wo,4897940,Ww,13588195,Wi]⟩,⟨[wt,we,wi,wg,wI,wB,ua,wf,wm,wp],[16,Wr,14651460,44523344,15673408,2061932,2239983,Ws,9066904,14933220]⟩,⟨[wt,we,wi,wg,wI,wB,uh,wf,wm,wp],[112,25163152,192159540,311663408,109713856,25633439,8959932,6360592,63468328,14933220]⟩,⟨[wt,we,wi,wg,wI,wB,w6,wf,wm,wp],[80,17973680,118056960,222616720,78367040,21509575,2986644,4543280,45334520,14933220]⟩,⟨[wt,we,wi,wg,wI,wE,ua,wf,wm,wp],[1,Wa,529104,We,Wh,1030966,236652,Wb,824423,1577680]⟩,⟨[wt,we,wi,wg,wI,wE,uh,wf,wm,wp],[1,Wa,2349504,We,Wh,3943606,291264,Wb,1552583,485440]⟩,⟨[wt,we,wi,wg,wI,wE,w6,wf,wm,wp],[5,Wv,7378560,13913545,4897940,43019150,Wo,Ww,13588195,Wi]⟩,⟨[wt,we,wi,wJ,wg,wI,uI,wf,wm,wp],[16,Wr,23611392,4301915,44523344,15673408,8959932,Ws,18026836,14933220]⟩,⟨[wt,we,wi,wg,wB,wF,wf,wm,wp,u1],[16,Wr,23611392,44523344,4301915,15673408,Ws,18026836,14933220,24633340]⟩,⟨[wt,we,wg,uw,ua,wh,wA,wf,wm,wH,wS],[7,1572697,19478963,1048576,1160176,6857116,5689280,397537,5547761,11378560,10453254]⟩,⟨[wt,we,wg,wB,ug,wh,wA,wf,wm,wH,wS,uu],[1,Wa,We,Wd,Wc,2455300,Wc,Wb,1669063,Wm,Wp,Wm]⟩,⟨[wt,we,wi,wg,uw,wh,wA,wf,wm,ur,wS],[1,Wa,1160176,We,Wd,Wh,Wd,Wb,1455495,631072,Wp]⟩,⟨[wt,we,uM,wi,wg,wO,wU,wf,wm,wS,uk,uR],[1,Wa,Wi,Wc,We,Wq,1544700,Wb,Wk,4017610,5048576,12621440]⟩,⟨[wt,we,w7,wi,wg,w6,wh,wA,wf,wm,wH],[1,Wa,8603830,529104,We,Wd,Wh,946608,Wb,2717639,1893216]⟩,⟨[wt,we,wi,wg,ua,wh,wf,wm,wp,wP],[1,Wa,529104,We,236652,Wh,Wb,824423,1577680,1030966]⟩,⟨[wt,we,wi,wg,uh,wh,wf,wm,wp,wP],[1,Wa,2349504,We,291264,Wh,Wb,1552583,485440,3943606]⟩,⟨[wt,we,wi,wg,w6,wh,wf,wm,wp,wP],[5,Wv,7378560,13913545,Wo,4897940,Ww,13588195,Wi,43019150]⟩,⟨[wt,we,wi,wg,wE,w8,wh,wf,wm,wp],[1,Wa,529104,We,1030966,236652,Wh,Wb,1771031,1577680]⟩,⟨[wt,we,wi,wJ,wg,wI,w8,wf,wm,wp],[16,Wr,14651460,2061932,44523344,15673408,2239983,Ws,18026836,14933220]⟩,⟨[wt,we,wg,wB,w8,wh,wA,wf,wm,wH,wS],[1,Wa,We,131072,184464,Wh,737856,Wb,931207,Wc,Wp]⟩,⟨[wt,we,wi,wg,w8,wh,wf,wm,wp,wP],[1,Wa,529104,We,236652,Wh,Wb,1771031,1577680,1030966]⟩,⟨[wt,we,wi,wg,wr,wu,wI,wB,wf],[1,Wa,Wc,We,Wk,Wp,Wh,Wd,Wb]⟩,⟨[wt,we,wJ,wg,wr,wu,wI,uI,wA,wf,wH],[1,Wa,Wd,We,1669063,Wp,Wh,Wc,Wc,Wb,Wm]⟩,⟨[wt,we,wg,wu,wB,wF,wA,wf,uE,wH,u9],[3,Wx,8348127,24122366,1560433,2938764,4427136,Wy,7269311,8854272,12276500]⟩,⟨[wt,we,wi,wg,wr,wu,wh,wf,u7],[1,Wa,Wc,We,Wk,Wp,Wh,Wb,Wo]⟩,⟨[wt,we,wg,wr,wu,wh,wA,wQ,wf,wH,w9],[1,Wa,We,1669063,4017610,Wh,Wc,1048576,Wb,Wm,Wi]⟩]
private lemma vr:FQ.bQm 0 uL=true:=by decide+kernel
private lemma ww(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC uL i).rs:=FQ.cTt e 0 uL vr i
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
private lemma vW(x:ℤ):0<=x-x/\0 <=-(x-x):=by omega
private lemma w3(a ρ τ:ℤ):0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
private lemma um(a y ρ τ:ℤ):0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
private lemma un(a ρ τ:ℤ):0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
private lemma uo(a:ℤ):0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
private lemma w4(a:ℤ):0<=(a%2)/\0<=1-(a%2):=by omega
private lemma w5{a:ℤ}(h:0<=a):0<=a-(a%2):=by omega
private lemma wZ(x:ℤ):0<=x-2*(x/2)/\0<=1-x+2*(x/2):=by omega
private lemma vQ{x:ℤ}(h:(2:ℤ)∣x):0<=x-2*(x/2)/\0 <=-(x-2*(x/2)):=by omega
private lemma vO{x:ℤ}(h:(2:ℤ)∣x):0<=x-2*(x/2)/\0<=2*(x/2)-x:=by omega
private lemma vP(x:ℤ):0<=(x/2)-2*(x/4)/\0<=1-(x/2)+2*(x/4):=by omega
private lemma vR{x y:ℤ}(h:x=y):0<=x-y/\0 <=-(x-y):=by omega
private lemma w0{a H y t:ℤ}(h:2*t=a+H+y):0<=2*t-a-H-y/\0<=a+H+y-2*t:=by omega
private lemma wG(τ:ℤ):0<=(Ce 1 τ):=by unfold Ce BG;split_ifs<;>omega
private lemma w1(τ:ℤ):0<=(Ce 1 τ)-τ+1:=by unfold Ce BG;split_ifs<;>omega
private lemma w2{τ:ℤ}(h:0<=τ):0<=1-τ \/ 0<=τ-3\/0<=(Ce 1 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
private lemma vS(τ:ℤ):0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
private lemma vT(τ:ℤ):0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
private lemma vU(τ:ℤ):0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
private lemma vV(τ:ℤ):0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bGg:tK:=⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩
private lemma vl{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(P:(1:ℤ)∣τ)
 (C:aa8 j a ρ τ y t φ)(N:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((Ce 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,0,0,0,0,0,Ce 1 τ]
 have ha:=s.ha
 have mn:=s.mn
 have M:=s.nn
 have O:=s.low oQ
 have u:=s.node oQ
 obtain⟨d,Bk⟩:=s.z rfl
 have B (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at B
 have Q:=w3 a ρ τ
 have R:=um a y ρ τ
 have v:=w4 a
 have J:=w5 ha
 have K:0<=a:=ha
 have r:0<=i:=M
 have g:0<=m:=mn
 have D:=wZ τ
 have E:=wZ ρ
 have l:0<=H+1:=Q0 O
 have n:0<=(8*a+20*ρ-8*τ)+12:=Q0 d
 have o:=wG τ
 have q:=w1 τ
 have p:0<=y/\0<=1-y:=by clear*-u;split_ifs at u<;>omega
 have c:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-u;split_ifs at u<;>omega
 have G:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=Q0 B
 have I:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=Q0 Bk
 have e:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=Q0 Bk
 have L:=wG τ
 have x:=w0 s.intt
 have A:0<=τ:=by exact s.ht
 have w:=w2 s.ht
 by_contra! b
 have f:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((Ce 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=Q0 b
 obtain c|c:=c
 ·exact wj _E 0 f g l n o c.1 c.2 v.2 r
 ·obtain k|k:=lt_or_ge ρ 0
  ·obtain e|e|e:=e
   ·exact wj _E 1 c.1 e
   ·exact wj _E 2 f g l o q p.2 e v.2 r k
   ·first | linarith only[f,g,n,o,p,c,e,v,r,k] | (unfold Ce BG at b;split_ifs at b<;>omega)
  ·exact wj _E 3 f g l n q p.2 J K r k
private lemma vm{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)
 (F:aa8 j a ρ τ y t φ)(wd:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((Ce 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,Ce 1 τ,a/2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have S:=s.intt
 have mh:=s.low oQ
 have Q:=s.node oQ
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have W (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at W
 have f0:=w3 a ρ τ
 have f1:=um a y ρ τ
 have f2:=un a ρ τ
 have I:=uo a
 have x:=w4 a
 have N:=w5 ha
 have J:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 S
 have P:0<=a:=ha
 have O:0<=τ:=ht
 have z:0<=i:=hn
 have e:0<=m:=mn
 have wa:=wZ τ
 have p:0<=H+1:=Q0 mh
 have R:0<=(8*a+20*ρ-8*τ)+8:=Q0 d
 have q:=wG τ
 have K:=w1 τ
 have B:0<=1-τ \/ 0<=τ-3\/0<=(Ce 1 τ)-τ:=by clear*-;unfold Ce BG;split_ifs<;>omega
 have u:0<=y/\0<=1-y:=by clear*-Q;split_ifs at Q<;>omega
 have b:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-Q;split_ifs at Q<;>omega
 have wb:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=Q0 W
 have v:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=Q0 Bk
 have C:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=Q0 Bk
 have f:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=Q1 d pos
 have l:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ \/ 0<=a-(8)\/0<=(6)-a\/0<=H-5:=Q0 first
 have wc:=wG τ
 have U:=w0 s.intt
 have V:0<=τ:=by exact s.ht
 have T:=w2 s.ht
 by_contra! A
 have c:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((Ce 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=Q0 A
 obtain b|b:=b
 ·obtain f|f:=f
  ·obtain r|r:=lt_or_ge H 0
   ·obtain g|g:=lt_or_ge t 0
    ·exact wj _E 4 p u.1 J.1 P g
    ·obtain k|k:=lt_or_ge (a/2) 1
     ·obtain n|n:=lt_or_ge ρ 0
      ·exact wj _E 5 f I.1 x.2 O k n
      ·exact wj _E 6 c e p q b.1 b.2 x.2 P z n
     ·obtain n|n:=lt_or_ge t 1
      ·exact wj _E 7 p u.1 I.2 x.1 J.1 k n
      ·obtain M|M:=lt_or_ge (a/2) 2
       ·obtain w|w:=lt_or_ge (2*a+5*ρ-2*τ) 0
        ·obtain D|D:=lt_or_ge ρ (-1)
         ·exact wj _E 8 f I.1 x.2 O M D
         ·exact wj _E 9 c e p q b.1 b.2 I.2 x.1 z k D
        ·exact wj _E 10 c e p q b.1 b.2 x.2 z w
       ·obtain w|w:=lt_or_ge t 2
        ·exact wj _E 11 p u.1 I.2 x.1 J.1 M w
        ·obtain D|D:=lt_or_ge (a/2) 3
         ·obtain E|E:=lt_or_ge (2*a+5*ρ-2*τ) 0
          ·obtain L|L:=lt_or_ge ρ (-2)
           ·exact wj _E 12 f I.1 x.2 O L D
           ·exact wj _E 13 c e q b.1 b.2 I.2 J.2 z L r M w
          ·exact wj _E 10 c e p q b.1 b.2 x.2 z E
         ·obtain E|E:=lt_or_ge t 3
          ·exact wj _E 14 p u.1 I.2 x.1 J.1 D E
          ·obtain v|v:=v
           ·exact wj _E 15 b.1 v
           ·obtain G|G:=lt_or_ge (2*a+5*ρ-2*τ) 0
            ·obtain l|l|l|l|l|l|l:=l
             ·exact wj _E 16 l G
             ·exact wj _E 17 b.2 v l J.2 r E
             ·exact wj _E 15 b.1 l
             ·exact wj _E 18 l O
             ·exact wj _E 19 v l G
             ·exact wj _E 20 b.2 l J.2 r E
             ·exact wj _E 21 l r
            ·exact wj _E 10 c e p q b.1 b.2 x.2 z G
   ·obtain g|g:=lt_or_ge t 1
    ·exact wj _E 22 c e q u.1 b.1 f N J.1 z r g
    ·obtain k|k:=lt_or_ge (a/2) 1
     ·exact wj _E 23 c e q b.1 b.2 f I.1 x.2 J.2 z g k
     ·obtain n|n:=lt_or_ge ρ (-1)
      ·obtain v|v:=v
       ·exact wj _E 15 b.1 v
       ·obtain w|w:=lt_or_ge (a/2) 2
        ·exact wj _E 24 f I.1 x.2 O n w
        ·exact wj _E 25 c e q b.1 b.2 v I.2 x.2 z r w
      ·exact wj _E 26 c e q b.1 b.2 I.2 x.1 z r k n
  ·exact wj _E 15 b.1 f.2
 ·obtain f|f:=f
  ·obtain r|r:=lt_or_ge t 1
   ·obtain g|g:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·exact wj _E 27 f g
    ·obtain k|k:=lt_or_ge ρ 1
     ·exact wj _E 28 p b.1 b.2 f J.1 r k
     ·exact wj _E 29 c e p K u.2 f N P z k
   ·obtain g|g:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·exact wj _E 27 f g
    ·obtain k|k:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain B|B|B:=B
      ·exact wj _E 30 c e q B b.2 N J.2 z r g k
      ·exact wj _E 31 c e p K B u.2 x.2 z g
      ·exact wo _E 0 c e p B u.2 b.1 x.2 z g
     ·obtain n|n:=lt_or_ge ρ 0
      ·obtain C|C|C:=C
       ·exact wj _E 1 b.1 C
       ·exact wo _E 1 c e p q K u.2 C x.2 z n
       ·first | linarith only[c,e,q,u,b,C,x,z,g,n] | (unfold Ce BG at A;split_ifs at A<;>omega)
      ·exact wo _E 2 c e K u.2 x.2 N J.2 z r k n
  ·exact wo _E 3 c e R q K u.2 f.1 N P z
private lemma vn{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(R:(1:ℤ)∣τ)
 (L:aa8 j a ρ τ y t φ)(P:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((Ce 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-279000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have N:=s.nn
 have Q:=s.mid oQ
 have E:=s.node oQ
 obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl
 have O:=s.umi
 have S:=w3 a ρ τ
 have T:=un a ρ τ
 have J:=uo a
 have B:=w4 a
 have K:=w5 ha
 have G:0<=a:=ha
 have A:0<=i:=N
 have e:0<=m:=mn
 have h:0<=H:=Q0 Q
 have x:0<=(8*a+20*ρ-8*τ):=Q0 d
 have k:=wG τ
 have z:=w1 τ
 have l:0<=y/\0<=1-y:=by clear*-E;split_ifs at E<;>omega
 have b:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-E;split_ifs at E<;>omega
 have f:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=Q0 O
 have o:0<=(8*a+20*ρ-8*τ)-a+0\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=Q0 Bk
 have g:0 <=-a/\0 <=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have n:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have M:=wG τ
 have w:=w0 s.intt
 have D:0<=τ:=by exact s.ht
 have I:=w2 s.ht
 by_contra! p
 have c:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((Ce 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-279000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=Q0 p
 obtain g|g:=g
 ·obtain b|b:=b
  ·linarith only[c,e,h,x,k,b,g,K,A]
  ·obtain f|f|f|f:=f
   ·exact wj [τ] 1 b.1 f
   ·obtain q|q:=lt_or_ge ρ 1
    ·linarith only[x,b,g,q]
    ·linarith only[c,e,h,x,z,l,g,K,G,A,q]
   ·linarith only[c,e,h,k,l,b,f,g,B,G,A]
   ·linarith only[c,e,h,k,l,b,f,g,B,G,A]
 ·obtain b|b:=b
  ·obtain o|o:=o
   ·obtain q|q:=lt_or_ge t 1
    ·linarith only[w,h,l,g,q]
    ·obtain r|r:=lt_or_ge ρ 0
     ·obtain u|u:=lt_or_ge t 2
      ·exact wo [τ,a,y,ρ,H,0,0,0,t] 4 w.1 D h x l.1 r u
      ·obtain v|v:=lt_or_ge (a/2) 2
       ·linarith only[c,e,w,x,k,b,n,J,B,A,u,v]
       ·linarith only[c,e,h,k,b,o,n,J,B,A,v]
     ·linarith only[c,e,h,k,b,g,n,B,A,r]
   ·linarith only[c,e,h,k,b,o,g,n,B,A]
  ·obtain o|o:=o
   ·obtain f|f|f|f:=f
    ·exact wj [τ] 1 b.1 f
    ·obtain r|r:=lt_or_ge H 2
     ·obtain u|u:=lt_or_ge t 2
      ·obtain v|v:=lt_or_ge (a%2) 1
       ·linarith only[c,e,h,k,z,l,f,g,n,A,v]
       ·obtain C|C:=lt_or_ge ρ 1
        ·exact wo [τ,a,y,ρ,H,0,0,0,t] 5 w.1 h b.1 b.2 o u C
        ·linarith only[c,e,h,x,z,l,g,n,B,A,C]
      ·linarith only[c,e,w,k,z,l,f,n,B,A,r,u]
     ·first | linarith only[c,e,x,k,z,l,n,B,A,r] | (unfold Ce BG at p;split_ifs at p<;>omega)
    ·linarith only[c,e,h,k,l,b,f,g,n,B,A]
    ·linarith only[c,e,h,k,l,b,f,g,n,B,A]
   ·obtain q|q:=lt_or_ge H 2
    ·obtain r|r:=lt_or_ge t 2
     ·obtain u|u:=lt_or_ge (a%2) 1
      ·linarith only[c,e,h,k,z,l,o,g,n,A,u]
      ·obtain v|v:=lt_or_ge ρ 1
       ·linarith only[c,e,k,l,b,o,n,B,A,q,v]
       ·linarith only[c,e,h,x,z,l,g,n,B,A,v]
     ·linarith only[c,e,w,k,z,l,o,n,B,A,q,r]
    ·first | linarith only[c,e,x,k,z,l,n,B,A,q] | (unfold Ce BG at p;split_ifs at p<;>(first | omega | (obtain ht|ht:=lt_or_ge t 3<;>omega)))
private lemma vo{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(O:(1:ℤ)∣τ)
 (E:aa8 j a ρ τ y t φ)(K:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((Ce 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,Ce 1 τ]
 have ha:=s.ha
 have mn:=s.mn
 have J:=s.nn
 have L:=s.mid oQ
 have A:=s.node oQ
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have Q:=w3 a ρ τ
 have x:=w4 a
 have R:=w5 ha
 have z:0<=i:=J
 have h:0<=m:=mn
 have k:0<=H:=Q0 L
 have f:0<=(8*a+20*ρ-8*τ)-16:=Q0 d
 have w:=wG τ
 have r:=w1 τ
 have e:0<=1-τ \/ 0<=τ-3\/0<=(Ce 1 τ)-τ:=by clear*-;unfold Ce BG;split_ifs<;>omega
 have l:0<=y/\0<=1-y:=by clear*-A;split_ifs at A<;>omega
 have c:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-A;split_ifs at A<;>omega
 have n:0<=a-1/\0 <=-(a-1):=Q0 sim
 have I:=wG τ
 have o:=w0 s.intt
 have D:0<=τ:=by exact s.ht
 have b:0 <= -τ \/ 0<=τ-2\/0 <= -ρ \/ 0<=ρ-2\/0<=H-1:=by
  obtain⟨θ,γ,u,B⟩:=s.node63 oQ
  have N:=B.middle_wronskian_contact
  norm_num[ubQ.uhx] at N
  have P:=B.wronskian_order
  have M:=B.middle_high_odd_contact oQ
  by_contra! q
  have T:y=1:=A.trans (if_pos (by omega))
  have S:u<0:=by omega
  have G:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num[ubQ.ufX] at G
  omega
 have C:=w2 s.ht
 by_contra! p
 have g:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((Ce 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=Q0 p
 obtain c|c:=c
 ·exact wo _E 6 g h k f w c.1 c.2 x.2 z
 ·obtain b|b|b|b|b:=b
  ·exact wj _E 15 b c.1
  ·obtain e|e|e:=e
   ·exact wo _E 7 b e
   ·exact wo _E 8 g h k f r e l.2 x.2 z
   ·exact wo _E 9 g h b k f e l.2 x.2 z
  ·exact wo _E 10 b f c.1 n.2
  ·exact wo _E 11 g h b k f r l.2 n.1 x.2 z
  ·obtain v|v:=lt_or_ge t 2
   ·exact wo _E 12 o.1 b c.2 n.1 v
   ·exact wo _E 13 g h o.2 f w r l.2 n.2 x.2 z v
private lemma vp{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)
 (F:aa8 j a ρ τ y t φ)(wc:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((Ce 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,Ce 1 τ,a/2,0,0,ρ/2]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have T:=s.intt
 have mh:=s.mid oQ
 have P:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0:=w3 a ρ τ
 have f1:=um a y ρ τ
 have f2:=un a ρ τ
 have W:=uo a
 have A:=w4 a
 have Q:=w5 ha
 have G:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 T
 have S:0<=a:=ha
 have o:0<=i:=hn
 have c:0<=m:=mn
 have wa:=wZ τ
 have M:=wZ ρ
 have h:0<=H:=Q0 mh
 have B:0<=(8*a+20*ρ-8*τ):=Q0 d
 have k:=wG τ
 have N:=w1 τ
 have q:0<=1-τ \/ 0<=τ-3\/0<=(Ce 1 τ)-τ:=by clear*-;unfold Ce BG;split_ifs<;>omega
 have v:0<=y/\0<=1-y:=Q1 yl yh
 have w:0 <= -τ \/ 0 <=-y:=Q0 yu
 have e:0<=τ-1\/0 <=-(a%2)\/0<=(8*a+20*ρ-8*τ)-1:=by have L:=s.ht;clear*-do0 L;omega
 have r:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=Q0 Bk
 have x:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-1\/0 <=-(a%2)\/0 <= -ρ-2/\0<=3*a-8*τ:=Q1 pos d
 have n:0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0 <=-a:=by have L:=s.ht;clear*-d e0 L;omega
 have f:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=Q0 P
 have wb:=wG τ
 have V:=w0 s.intt
 have I:0<=τ:=by exact s.ht
 have U:=w2 s.ht
 by_contra! C
 have b:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((Ce 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0):=Q0 C
 obtain g|g:=lt_or_ge y 1
 ·obtain l|l:=lt_or_ge (a+y+ρ-2*τ) 0
  ·obtain E|E:=lt_or_ge τ 1
   ·exact wo _E 14 b c h B k v.1 Q o l E
   ·obtain K|K:=lt_or_ge ρ 1
    ·obtain r|r:=r
     ·obtain q|q|q:=q
      ·exact wo _E 15 q v.1 r l K
      ·exact wo _E 16 b c h B N q A.2 o g
      ·exact wo _E 17 b c h B q A.2 o g E
     ·obtain x|x|x|x:=x
      ·exact wo _E 18 x E
      ·obtain q|q|q:=q
       ·exact wo _E 19 q v.1 x l K
       ·exact wo _E 20 b c h N q x A.2 o g
       ·exact wo _E 21 b c h q x A.2 o g E
      ·first | linarith only[b,c,B,k,r,x,o,g,E,K] | (unfold Ce BG at C;split_ifs at C<;>omega)
      ·exact wo _E 22 B v.1 x.2 l
    ·exact wo _E 23 b c h B N Q S o g K
  ·obtain r|r:=r
   ·obtain e|e|e:=e
    ·obtain f|f|f:=f
     ·exact wo _E 24 b c h k e f A.2 o g l
     ·exact wo _E 25 b c h k e f A.2 o g l
     ·exact wo _E 26 b c h k e f A.2 o g l
    ·obtain n|n|n:=n
     ·obtain f|f|f:=f
      ·exact wo _E 27 b c h k e n f o g l
      ·exact wo _E 28 b c h k e n f o g l
      ·exact wo _E 29 b c h k e n f o g l
     ·obtain f|f|f:=f
      ·exact wo _E 30 b c h k e n f o g l
      ·exact wo _E 31 b c h k e n f o g l
      ·exact wq _E 0 b c h k e n f o g l
     ·exact wq _E 1 b c h B k e n o g l
    ·obtain z|z:=lt_or_ge a 1
     ·exact wq _E 2 b c h k e Q o g l z
     ·obtain u|u:=lt_or_ge t 1
      ·exact wq _E 3 h v.1 G.1 z u
      ·obtain p|p:=lt_or_ge τ 1
       ·obtain f|f|f:=f
        ·exact wq _E 4 b c k r f A.2 G.2 o g u p
        ·obtain D|D:=lt_or_ge (a/2) 1
         ·exact wq _E 5 b c k e W.1 A.2 G.2 o g u p D
         ·obtain O|O:=lt_or_ge (ρ/2) 0
          ·obtain J|J:=lt_or_ge t 2
           ·exact wq _E 6 I M.2 h v.1 e G.1 J O
           ·exact wq _E 7 b c h k r A.2 G.2 o g J p
          ·exact wq _E 8 b c M.1 h k W.2 A.1 o g p D O
        ·exact wq _E 9 b c I h k f A.2 G.2 o g u
       ·obtain f|f|f:=f
        ·exact wq _E 10 b c h k f A.2 o g l p
        ·exact wq _E 11 b c h k f A.2 o g l p
        ·exact wq _E 12 b c h k f A.2 o g l p
   ·obtain e|e|e:=e
    ·exact wq _E 13 b c h k e r A.2 o g l
    ·exact wq _E 14 b c h B k e r o g l
    ·obtain z|z:=lt_or_ge a 1
     ·exact wq _E 2 b c h k e Q o g l z
     ·obtain u|u:=lt_or_ge t 1
      ·exact wq _E 3 h v.1 G.1 z u
      ·obtain p|p:=lt_or_ge τ 1
       ·exact wq _E 15 b c k e r A.2 G.2 o g u p
       ·exact wq _E 16 b c h k r A.2 o g l p
 ·obtain l|l:=lt_or_ge t 1
  ·exact wq _E 17 h G.1 S g l
  ·obtain w|w:=w
   ·obtain e|e|e:=e
    ·exact wj _E 15 w e
    ·obtain n|n|n:=n
     ·exact wq _E 18 b c h k v.2 w e n o
     ·exact wj _E 15 w n
     ·exact wq _E 19 b c B k v.2 w e n G.2 o l
    ·obtain z|z:=lt_or_ge (a+y+ρ-2*τ) 2
     ·exact wq _E 20 b c k w e Q G.2 o g l z
     ·obtain u|u:=lt_or_ge ρ 0
      ·obtain p|p:=lt_or_ge (ρ/2) 0
       ·obtain R|R:=lt_or_ge a 3
        ·exact wq _E 21 I e u R
        ·obtain D|D:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·exact wq _E 22 e D
         ·exact wq _E 23 b c h k v.2 w A.2 o D
       ·exact wq _E 24 M.1 u p
      ·exact wq _E 25 b c k v.2 w A.2 G.2 S o l u
   ·exact wq _E 26 w g
lemma jdD{j:ℕ}(d:True):
 a9E ⟨315536,1475712,0,-191351,-1477322,2766709,0⟩ bGg 1 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=vl s c b d
  norm_num[bGg,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=vm s c b d
  norm_num[bGg,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=vn s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[bGg,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=vo s c b d
  norm_num[bGg,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=vp s c b d
  norm_num[bGg,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
def bys:tK:=⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
private lemma vg{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(P:(1:ℤ)∣τ)
 (E:aa8 j a ρ τ y t φ)(N:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((Ce 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+6291243:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,0,0,0,0,0,Ce 1 τ]
 have ha:=s.ha
 have mn:=s.mn
 have M:=s.nn
 have O:=s.low oQ
 have x:=s.node oQ
 obtain⟨d,Bk⟩:=s.z rfl
 have D (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at D
 have Q:=w3 a ρ τ
 have R:=um a y ρ τ
 have w:=w4 a
 have A:=w5 ha
 have S:0<=a:=ha
 have r:0<=i:=M
 have g:0<=m:=mn
 have G:=wZ τ
 have I:=wZ ρ
 have l:0<=H+1:=Q0 O
 have o:0<=(8*a+20*ρ-8*τ)+12:=Q0 d
 have p:=wG τ
 have q:=w1 τ
 have n:0<=y/\0<=1-y:=by clear*-x;split_ifs at x<;>omega
 have c:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-x;split_ifs at x<;>omega
 have J:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=Q0 D
 have K:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=Q0 Bk
 have e:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=Q0 Bk
 have L:=wG τ
 have B:=w0 s.intt
 have C:0<=τ:=by exact s.ht
 have v:=w2 s.ht
 by_contra! b
 have f:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((Ce 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+6291243):=Q0 b
 obtain c|c:=c
 ·exact wv _E 2 f g l o p c.1 c.2 w.2 r
 ·obtain k|k:=lt_or_ge ρ 0
  ·obtain e|e|e:=e
   ·exact wj _E 1 c.1 e
   ·exact wv _E 3 f g l p q n.2 e w.2 r k
   ·first | linarith only[f,g,o,p,n,c,e,w,r,k] | (unfold Ce BG at b;split_ifs at b<;>omega)
  ·rcases v with u|u|u
   ·exact wv _E 4 f g l q n.2 w.1 A r k u
   ·exact wv _E 5 f g l o q n.2 A r k u
   ·exact wv _E 6 f g l o n.2 w.1 A r k u
private lemma vh{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)
 (F:aa8 j a ρ τ y t φ)(wd:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((Ce 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,Ce 1 τ,a/2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have S:=s.intt
 have mh:=s.low oQ
 have Q:=s.node oQ
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have W (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at W
 have f0:=w3 a ρ τ
 have f1:=um a y ρ τ
 have f2:=un a ρ τ
 have I:=uo a
 have x:=w4 a
 have N:=w5 ha
 have J:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 S
 have P:0<=a:=ha
 have O:0<=τ:=ht
 have z:0<=i:=hn
 have e:0<=m:=mn
 have wa:=wZ τ
 have p:0<=H+1:=Q0 mh
 have R:0<=(8*a+20*ρ-8*τ)+8:=Q0 d
 have q:=wG τ
 have K:=w1 τ
 have B:0<=1-τ \/ 0<=τ-3\/0<=(Ce 1 τ)-τ:=by clear*-;unfold Ce BG;split_ifs<;>omega
 have u:0<=y/\0<=1-y:=by clear*-Q;split_ifs at Q<;>omega
 have b:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-Q;split_ifs at Q<;>omega
 have wb:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=Q0 W
 have v:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=Q0 Bk
 have C:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=Q0 Bk
 have f:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=Q1 d pos
 have l:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ \/ 0<=a-(8)\/0<=(6)-a\/0<=H-5:=Q0 first
 have wc:=wG τ
 have U:=w0 s.intt
 have V:0<=τ:=by exact s.ht
 have T:=w2 s.ht
 by_contra! A
 have c:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((Ce 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+3014490):=Q0 A
 obtain b|b:=b
 ·obtain f|f:=f
  ·obtain r|r:=lt_or_ge H 0
   ·obtain g|g:=lt_or_ge t 0
    ·exact wj _E 4 p u.1 J.1 P g
    ·obtain k|k:=lt_or_ge (a/2) 1
     ·obtain n|n:=lt_or_ge ρ 0
      ·exact wj _E 5 f I.1 x.2 O k n
      ·exact wv _E 7 c e p q b.1 b.2 x.2 P z n
     ·obtain n|n:=lt_or_ge t 1
      ·exact wj _E 7 p u.1 I.2 x.1 J.1 k n
      ·obtain M|M:=lt_or_ge (a/2) 2
       ·obtain w|w:=lt_or_ge (2*a+5*ρ-2*τ) 0
        ·obtain D|D:=lt_or_ge ρ (-1)
         ·exact wj _E 8 f I.1 x.2 O M D
         ·exact wv _E 8 c e p q b.1 b.2 I.2 x.1 z k D
        ·exact wv _E 9 c e p q b.1 b.2 x.2 z w
       ·obtain w|w:=lt_or_ge t 2
        ·exact wj _E 11 p u.1 I.2 x.1 J.1 M w
        ·obtain D|D:=lt_or_ge (a/2) 3
         ·obtain E|E:=lt_or_ge (2*a+5*ρ-2*τ) 0
          ·obtain L|L:=lt_or_ge ρ (-2)
           ·exact wj _E 12 f I.1 x.2 O L D
           ·exact wv _E 10 c e q b.1 b.2 I.2 J.2 z L r M w
          ·exact wv _E 9 c e p q b.1 b.2 x.2 z E
         ·obtain E|E:=lt_or_ge t 3
          ·exact wj _E 14 p u.1 I.2 x.1 J.1 D E
          ·obtain v|v:=v
           ·exact wj _E 15 b.1 v
           ·obtain G|G:=lt_or_ge (2*a+5*ρ-2*τ) 0
            ·obtain l|l|l|l|l|l|l:=l
             ·exact wj _E 16 l G
             ·exact wj _E 17 b.2 v l J.2 r E
             ·exact wj _E 15 b.1 l
             ·exact wj _E 18 l O
             ·exact wj _E 19 v l G
             ·exact wj _E 20 b.2 l J.2 r E
             ·exact wj _E 21 l r
            ·exact wv _E 9 c e p q b.1 b.2 x.2 z G
   ·obtain g|g:=lt_or_ge t 1
    ·exact wv _E 11 c e q u.1 b.1 f N J.1 z r g
    ·obtain k|k:=lt_or_ge (a/2) 1
     ·exact wv _E 12 c e q b.1 b.2 f I.1 x.2 J.2 z g k
     ·obtain n|n:=lt_or_ge ρ (-1)
      ·obtain v|v:=v
       ·exact wj _E 15 b.1 v
       ·obtain w|w:=lt_or_ge (a/2) 2
        ·exact wj _E 24 f I.1 x.2 O n w
        ·exact wv _E 13 c e q b.1 b.2 v I.2 x.2 z r w
      ·exact wv _E 14 c e q b.1 b.2 I.2 x.1 z r k n
  ·exact wj _E 15 b.1 f.2
 ·obtain f|f:=f
  ·obtain r|r:=lt_or_ge t 1
   ·obtain g|g:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·exact wj _E 27 f g
    ·obtain k|k:=lt_or_ge ρ 1
     ·exact wj _E 28 p b.1 b.2 f J.1 r k
     ·exact wv _E 15 c e p K u.2 f N P z k
   ·obtain g|g:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·exact wj _E 27 f g
    ·obtain k|k:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain B|B|B:=B
      ·exact wv _E 16 c e q B b.2 N J.2 z r g k
      ·exact wv _E 17 c e p K B u.2 x.2 z g
      ·exact wv _E 18 c e p B u.2 b.1 x.2 z g
     ·obtain n|n:=lt_or_ge ρ 0
      ·obtain C|C|C:=C
       ·exact wj _E 1 b.1 C
       ·exact wv _E 19 c e p q K u.2 C x.2 z n
       ·first | linarith only[c,e,q,u,b,C,x,z,g,n] | (unfold Ce BG at A;split_ifs at A<;>omega)
      ·exact wv _E 20 c e K u.2 x.2 N J.2 z r k n
  ·exact wv _E 21 c e R q K u.2 f.1 N P z
private lemma vi{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(R:(1:ℤ)∣τ)
 (L:aa8 j a ρ τ y t φ)(P:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((Ce 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have N:=s.nn
 have Q:=s.mid oQ
 have E:=s.node oQ
 obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl
 have O:=s.umi
 have S:=w3 a ρ τ
 have T:=un a ρ τ
 have J:=uo a
 have B:=w4 a
 have K:=w5 ha
 have G:0<=a:=ha
 have A:0<=i:=N
 have e:0<=m:=mn
 have h:0<=H:=Q0 Q
 have x:0<=(8*a+20*ρ-8*τ):=Q0 d
 have k:=wG τ
 have z:=w1 τ
 have l:0<=y/\0<=1-y:=by clear*-E;split_ifs at E<;>omega
 have b:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-E;split_ifs at E<;>omega
 have f:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=Q0 O
 have o:0<=(8*a+20*ρ-8*τ)-a+0\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=Q0 Bk
 have g:0 <=-a/\0 <=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have n:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have M:=wG τ
 have w:=w0 s.intt
 have D:0<=τ:=by exact s.ht
 have I:=w2 s.ht
 by_contra! p
 have c:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((Ce 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=Q0 p
 obtain g|g:=g
 ·obtain b|b:=b
  ·linarith only[c,e,h,x,k,b,g,K,A]
  ·obtain f|f|f|f:=f
   ·exact wj [τ] 1 b.1 f
   ·obtain q|q:=lt_or_ge ρ 1
    ·linarith only[x,b,g,q]
    ·linarith only[c,e,h,x,z,l,g,K,G,A,q]
   ·linarith only[c,e,h,k,l,b,f,g,B,G,A]
   ·linarith only[c,e,h,k,l,b,f,g,B,G,A]
 ·obtain b|b:=b
  ·obtain o|o:=o
   ·obtain q|q:=lt_or_ge t 1
    ·linarith only[w,h,l,g,q]
    ·obtain r|r:=lt_or_ge ρ 0
     ·obtain u|u:=lt_or_ge t 2
      ·exact wo [τ,a,y,ρ,H,0,0,0,t] 4 w.1 D h x l.1 r u
      ·obtain v|v:=lt_or_ge (a/2) 2
       ·linarith only[c,e,w,x,k,b,n,J,B,A,u,v]
       ·linarith only[c,e,h,k,b,o,n,J,B,A,v]
     ·linarith only[c,e,h,k,b,g,n,B,A,r]
   ·linarith only[c,e,h,k,b,o,g,n,B,A]
  ·obtain o|o:=o
   ·obtain f|f|f|f:=f
    ·exact wj [τ] 1 b.1 f
    ·obtain r|r:=lt_or_ge H 2
     ·obtain u|u:=lt_or_ge t 2
      ·obtain v|v:=lt_or_ge (a%2) 1
       ·linarith only[c,e,h,k,z,l,f,g,n,A,v]
       ·obtain C|C:=lt_or_ge ρ 1
        ·exact wo [τ,a,y,ρ,H,0,0,0,t] 5 w.1 h b.1 b.2 o u C
        ·linarith only[c,e,h,x,z,l,g,n,B,A,C]
      ·linarith only[c,e,w,k,z,l,f,n,B,A,r,u]
     ·first | linarith only[c,e,x,k,z,l,n,B,A,r] | (unfold Ce BG at p;split_ifs at p<;>omega)
    ·linarith only[c,e,h,k,l,b,f,g,n,B,A]
    ·linarith only[c,e,h,k,l,b,f,g,n,B,A]
   ·obtain q|q:=lt_or_ge H 2
    ·obtain r|r:=lt_or_ge t 2
     ·obtain u|u:=lt_or_ge (a%2) 1
      ·linarith only[c,e,h,k,z,l,o,g,n,A,u]
      ·obtain v|v:=lt_or_ge ρ 1
       ·linarith only[c,e,k,l,b,o,n,B,A,q,v]
       ·linarith only[c,e,h,x,z,l,g,n,B,A,v]
     ·linarith only[c,e,w,k,z,l,o,n,B,A,q,r]
    ·first | linarith only[c,e,x,k,z,l,n,B,A,q] | (unfold Ce BG at p;split_ifs at p<;>(first | omega | (obtain ht|ht:=lt_or_ge t 3<;>omega)))
private lemma vj{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(O:(1:ℤ)∣τ)
 (E:aa8 j a ρ τ y t φ)(K:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((Ce 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,Ce 1 τ]
 have ha:=s.ha
 have mn:=s.mn
 have J:=s.nn
 have L:=s.mid oQ
 have A:=s.node oQ
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have Q:=w3 a ρ τ
 have x:=w4 a
 have R:=w5 ha
 have z:0<=i:=J
 have h:0<=m:=mn
 have k:0<=H:=Q0 L
 have f:0<=(8*a+20*ρ-8*τ)-16:=Q0 d
 have w:=wG τ
 have r:=w1 τ
 have e:0<=1-τ \/ 0<=τ-3\/0<=(Ce 1 τ)-τ:=by clear*-;unfold Ce BG;split_ifs<;>omega
 have l:0<=y/\0<=1-y:=by clear*-A;split_ifs at A<;>omega
 have c:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-A;split_ifs at A<;>omega
 have n:0<=a-1/\0 <=-(a-1):=Q0 sim
 have I:=wG τ
 have o:=w0 s.intt
 have D:0<=τ:=by exact s.ht
 have b:0 <= -τ \/ 0<=τ-2\/0 <= -ρ \/ 0<=ρ-2\/0<=H-1:=by
  obtain⟨θ,γ,u,B⟩:=s.node63 oQ
  have N:=B.middle_wronskian_contact
  norm_num[ubQ.uhx] at N
  have P:=B.wronskian_order
  have M:=B.middle_high_odd_contact oQ
  by_contra! q
  have T:y=1:=A.trans (if_pos (by omega))
  have S:u<0:=by omega
  have G:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num[ubQ.ufX] at G
  omega
 have C:=w2 s.ht
 by_contra! p
 have g:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((Ce 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-3936928):=Q0 p
 obtain c|c:=c
 ·exact wv _E 22 g h k f w c.1 c.2 x.2 z
 ·obtain b|b|b|b|b:=b
  ·exact wj _E 15 b c.1
  ·obtain e|e|e:=e
   ·exact wo _E 7 b e
   ·exact wv _E 23 g h k f r e l.2 x.2 z
   ·exact wv _E 24 g h b k f e l.2 x.2 z
  ·exact wo _E 10 b f c.1 n.2
  ·exact wv _E 25 g h b k f r l.2 n.1 x.2 z
  ·obtain v|v:=lt_or_ge t 2
   ·exact wo _E 12 o.1 b c.2 n.1 v
   ·exact wv _E 26 g h o.2 f w r l.2 n.2 x.2 z v
private lemma vk{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)
 (F:aa8 j a ρ τ y t φ)(wc:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((Ce 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,Ce 1 τ,a/2,0,0,ρ/2]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have T:=s.intt
 have mh:=s.mid oQ
 have P:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0:=w3 a ρ τ
 have f1:=um a y ρ τ
 have f2:=un a ρ τ
 have W:=uo a
 have A:=w4 a
 have Q:=w5 ha
 have G:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 T
 have S:0<=a:=ha
 have o:0<=i:=hn
 have c:0<=m:=mn
 have wa:=wZ τ
 have M:=wZ ρ
 have h:0<=H:=Q0 mh
 have B:0<=(8*a+20*ρ-8*τ):=Q0 d
 have k:=wG τ
 have N:=w1 τ
 have q:0<=1-τ \/ 0<=τ-3\/0<=(Ce 1 τ)-τ:=by clear*-;unfold Ce BG;split_ifs<;>omega
 have v:0<=y/\0<=1-y:=Q1 yl yh
 have w:0 <= -τ \/ 0 <=-y:=Q0 yu
 have e:0<=τ-1\/0 <=-(a%2)\/0<=(8*a+20*ρ-8*τ)-1:=by have L:=s.ht;clear*-do0 L;omega
 have r:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=Q0 Bk
 have x:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-1\/0 <=-(a%2)\/0 <= -ρ-2/\0<=3*a-8*τ:=Q1 pos d
 have n:0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0 <=-a:=by have L:=s.ht;clear*-d e0 L;omega
 have f:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=Q0 P
 have wb:=wG τ
 have V:=w0 s.intt
 have I:0<=τ:=by exact s.ht
 have U:=w2 s.ht
 by_contra! C
 have b:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((Ce 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+0):=Q0 C
 obtain g|g:=lt_or_ge y 1
 ·obtain l|l:=lt_or_ge (a+y+ρ-2*τ) 0
  ·obtain E|E:=lt_or_ge τ 1
   ·exact wv _E 27 b c h B k v.1 Q o l E
   ·obtain K|K:=lt_or_ge ρ 1
    ·obtain r|r:=r
     ·obtain q|q|q:=q
      ·exact wo _E 15 q v.1 r l K
      ·exact wv _E 28 b c h B N q A.2 o g
      ·exact wv _E 29 b c h B q A.2 o g E
     ·obtain x|x|x|x:=x
      ·exact wo _E 18 x E
      ·obtain q|q|q:=q
       ·exact wo _E 19 q v.1 x l K
       ·exact wv _E 30 b c h N q x A.2 o g
       ·exact wv _E 31 b c h q x A.2 o g E
      ·first | linarith only[b,c,B,k,r,x,o,g,E,K] | (unfold Ce BG at C;split_ifs at C<;>omega)
      ·exact wo _E 22 B v.1 x.2 l
    ·exact ww _E 0 b c h B N Q S o g K
  ·obtain r|r:=r
   ·obtain e|e|e:=e
    ·obtain f|f|f:=f
     ·exact ww _E 1 b c h k e f A.2 o g l
     ·exact ww _E 2 b c h k e f A.2 o g l
     ·exact ww _E 3 b c h k e f A.2 o g l
    ·obtain n|n|n:=n
     ·obtain f|f|f:=f
      ·exact ww _E 4 b c h k e n f o g l
      ·exact ww _E 5 b c h k e n f o g l
      ·exact ww _E 6 b c h k e n f o g l
     ·obtain f|f|f:=f
      ·exact ww _E 7 b c h k e n f o g l
      ·exact ww _E 8 b c h k e n f o g l
      ·exact ww _E 9 b c h k e n f o g l
     ·exact ww _E 10 b c h B k e n o g l
    ·obtain z|z:=lt_or_ge a 1
     ·exact ww _E 11 b c h k e Q o g l z
     ·obtain u|u:=lt_or_ge t 1
      ·exact wq _E 3 h v.1 G.1 z u
      ·obtain p|p:=lt_or_ge τ 1
       ·obtain f|f|f:=f
        ·exact ww _E 12 b c k r f A.2 G.2 o g u p
        ·obtain D|D:=lt_or_ge (a/2) 1
         ·exact ww _E 13 b c k e W.1 A.2 G.2 o g u p D
         ·obtain O|O:=lt_or_ge (ρ/2) 0
          ·obtain J|J:=lt_or_ge t 2
           ·exact wq _E 6 I M.2 h v.1 e G.1 J O
           ·exact ww _E 14 b c h k r A.2 G.2 o g J p
          ·exact ww _E 15 b c M.1 h k W.2 A.1 o g p D O
        ·exact ww _E 16 b c I h k f A.2 G.2 o g u
       ·obtain f|f|f:=f
        ·exact ww _E 17 b c h k f A.2 o g l p
        ·exact ww _E 18 b c h k f A.2 o g l p
        ·exact ww _E 19 b c h k f A.2 o g l p
   ·obtain e|e|e:=e
    ·exact ww _E 20 b c h k e r A.2 o g l
    ·exact ww _E 21 b c h B k e r o g l
    ·obtain z|z:=lt_or_ge a 1
     ·exact ww _E 11 b c h k e Q o g l z
     ·obtain u|u:=lt_or_ge t 1
      ·exact wq _E 3 h v.1 G.1 z u
      ·obtain p|p:=lt_or_ge τ 1
       ·exact ww _E 22 b c k e r A.2 G.2 o g u p
       ·exact ww _E 23 b c h k r A.2 o g l p
 ·obtain l|l:=lt_or_ge t 1
  ·exact wq _E 17 h G.1 S g l
  ·obtain w|w:=w
   ·obtain e|e|e:=e
    ·exact wj _E 15 w e
    ·obtain n|n|n:=n
     ·exact ww _E 24 b c h k v.2 w e n o
     ·exact wj _E 15 w n
     ·exact ww _E 25 b c B k v.2 w e n G.2 o l
    ·obtain z|z:=lt_or_ge (a+y+ρ-2*τ) 2
     ·exact ww _E 26 b c k w e Q G.2 o g l z
     ·obtain u|u:=lt_or_ge ρ 0
      ·obtain p|p:=lt_or_ge (ρ/2) 0
       ·obtain R|R:=lt_or_ge a 3
        ·exact wq _E 21 I e u R
        ·obtain D|D:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·exact wq _E 22 e D
         ·exact ww _E 27 b c h k v.2 w A.2 o D
       ·exact wq _E 24 M.1 u p
      ·exact ww _E 28 b c k v.2 w A.2 G.2 S o l u
   ·exact wq _E 26 w g
lemma iuk{j:ℕ}(d:True):
 a9E ⟨315536,1475712,0,-193351,-1493322,2782709,0⟩ bys 1 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=vg s c b d
  norm_num[bys,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=vh s c b d
  norm_num[bys,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=vi s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[bys,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=vj s c b d
  norm_num[bys,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=vk s c b d
  norm_num[bys,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
