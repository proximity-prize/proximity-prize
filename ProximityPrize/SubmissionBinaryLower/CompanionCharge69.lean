import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CompanionSecond69
import ProximityPrize.SubmissionBinaryLower.CompanionCharge67
import ProximityPrize.SubmissionBinaryLower.CompanionRoot67
import ProximityPrize.SubmissionBinaryLower.CompanionEa69
import ProximityPrize.SubmissionBinaryLower.CompanionPaFlat69
import ProximityPrize.SubmissionBinaryLower.CompanionQaRoot69
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthRoot69
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthRootEven69
set_option Elab.async false
set_option linter.all false
local infixr:15 " & " => And.intro
section
namespace ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69
open ProximityPrize.SubmissionBinaryLower.IntSum67
private abbrev E:=Int.Internal.Linear.Expr
private abbrev F:=Formula
private abbrev A:=Lean.RArray Formula
abbrev Xa:E:=(.num 0)
abbrev Xo:E:=(.var 7)
abbrev Xw:E:=(.var 15)
abbrev Xr:E:=(.num 1)
abbrev XR:E:=(.var 11)
abbrev XK2:F:=(.le Xa XR)
abbrev Xp:E:=(.var 3)
abbrev XB:E:=(.var 6)
abbrev XI:E:=(.var 16)
abbrev Xq:E:=(.var 5)
abbrev XW:E:=(.mulL 2 Xq)
abbrev Xv:E:=(.var 14)
abbrev Xa2:E:=(.mulL 4 Xv)
abbrev XF:E:=(.var 0)
abbrev Xt:E:=(.var 4)
abbrev X2:E:=(.mulL 2 Xt)
abbrev Xel:E:=(.neg Xp)
abbrev X1:A:=(.leaf (.le Xa Xv))
abbrev XS:E:=(.var 2)
abbrev XaN:A:=(.leaf (.le Xa XS))
abbrev XK:E:=(.var 9)
abbrev XC:A:=(.leaf (.le Xa XK))
abbrev Xpw:E:=(.neg Xv)
abbrev Xcp:F:=(.le Xa Xpw)
abbrev Xd6:E:=(.neg XK)
abbrev XqA:F:=(.le Xa Xd6)
abbrev XQ:E:=(.var 1)
abbrev Xet:E:=(.neg XQ)
abbrev Xbv:E:=(.mulL 2 XS)
abbrev Xgj:E:=(.neg XS)
abbrev Xcq:F:=(.le Xa Xgj)
abbrev Xbw:E:=(.neg Xt)
abbrev Xb:E:=(.var 12)
abbrev Xb2:E:=(.mulL 4 Xb)
abbrev XG:E:=(.var 17)
abbrev X0:E:=(.mulL 2 Xp)
abbrev Xbu:E:=(.mulL 2 XI)
abbrev XN:E:=(.mulL 2 Xv)
abbrev Xd:E:=(.var 10)
abbrev Xat:E:=(.mulL 4 Xd)
abbrev XA:E:=(.neg Xr)
abbrev Xu:E:=(.num 2)
abbrev XaB:E:=(.neg XF)
abbrev Xl:E:=(.var 18)
abbrev Xg:E:=(.var 19)
abbrev Xk:E:=(.var 20)
abbrev Xi:E:=(.var 21)
abbrev XE:E:=(.var 13)
abbrev XM:E:=(.mulL 2 XE)
abbrev Xal:E:=(.var 8)
abbrev Xb8:E:=(.mulL 2 Xal)
abbrev XbJ:E:=(.mulL 4 XB)
abbrev XbO:E:=(.mulL 4 Xal)
abbrev Xc:E:=(.var 22)
abbrev XD:E:=(.num 4)
abbrev XX:E:=(.neg XD)
abbrev XaF:E:=(.mulL 4 XK)
abbrev Xcu:E:=(.mulL 3 Xv)
abbrev Xah:E:=(.num 8)
abbrev Xy:E:=(.neg Xu)
abbrev Xa0:A:=(.leaf (.le Xa XB))
abbrev Xz0:E:=(.add XA Xp)
abbrev XKv:F:=(.le Xa Xz0)
abbrev XJ:E:=(.mulL 2 Xb)
abbrev XkH:E:=(.sub XA Xd)
abbrev XGw:E:=(.add XA XK)
abbrev Xf1:A:=(.leaf (.alt XqA (.le Xa XGw)))
abbrev XkD:E:=(.neg XB)
abbrev Xr6:E:=(.sub Xr XB)
abbrev X3:A:=(.leaf (.le Xa Xr6))
abbrev Xe:E:=(.var 23)
abbrev Xm:E:=(.var 24)
abbrev Xar:E:=(.mulL 2 Xi)
abbrev Xsv:E:=(.add Xr Xat)
abbrev Xno:E:=(.neg Xi)
abbrev Xjk:F:=(.le Xa Xno)
abbrev Xnn:E:=(.neg XI)
abbrev XcU:F:=(.le Xa Xnn)
abbrev XiF:F:=(.le Xa Xel)
abbrev XL:E:=(.mulL 2 Xc)
abbrev Xlw:E:=(.mulL 3 Xm)
abbrev Xf:E:=(.var 25)
abbrev XcJ:A:=(.leaf (.le Xa (.sub Xr Xf)))
abbrev Xj:E:=(.var 26)
abbrev Xn:E:=(.var 27)
abbrev XeL:E:=(.sub XX XF)
abbrev Xbj:A:=(.leaf (.le Xa Xo))
abbrev XcR:E:=(.mulL 2 XG)
abbrev XcN:E:=(.mulL 3 XB)
abbrev Xcz:E:=(.mulL 4 Xp)
abbrev Xaa:E:=(.mulL 2 XB)
abbrev Xaq:A:=(.leaf (.le Xa Xm))
abbrev XcT:E:=(.sub Xy XF)
abbrev Xcw:A:=(.leaf (.alt (.le Xa XcT) (.le Xa XF)))
abbrev XdW:E:=(.add XF Xaa)
abbrev XlH:E:=(.mulL (-2) Xp)
abbrev XbG:E:=(.num 6)
abbrev XlD:E:=(.mulL 8 XB)
abbrev XjL:E:=(.mulL 3 XR)
abbrev Xbd:E:=(.mulL 2 Xk)
abbrev XaO:A:=(.leaf (.le Xa Xj))
abbrev Xee:A:=(.leaf (.alt XiF XKv))
abbrev Xy5:E:=(.neg XE)
abbrev Xev:F:=(.le Xa Xy5)
abbrev Xam:E:=(.mulL 2 Xe)
abbrev Xao:A:=(.leaf (.le Xa (.sub Xr Xc)))
abbrev XzB:E:=(.sub XF X2)
abbrev XcS:E:=(.mulL 3 Xf)
abbrev Xba:A:=(.leaf (.le Xa Xn))
abbrev Xdr:E:=(.mulL 3 XQ)
abbrev XU:E:=(.var 28)
abbrev Xg4:E:=(.mulL 3 Xal)
abbrev XdC:A:=(.leaf (.le Xa XU))
abbrev Xco:E:=(.mulL 2 XF)
abbrev XKY:F:=(.le Xa (.sub XS Xr))
abbrev Xem:E:=(.num 16)
abbrev Xcd:E:=(.mulL 1 Xp)
abbrev XaA:E:=(.var 29)
abbrev XgB:A:=(.leaf (.le Xa XaA))
abbrev XhJ:E:=(.neg XG)
abbrev XiE:F:=(.le Xa XhJ)
abbrev Xbn:E:=(.mulL 1 Xd)
abbrev XcL:E:=(.mulL 4 Xi)
abbrev Xfu:E:=(.mulL 1 Xt)
abbrev XcD:A:=(.leaf (.le Xa Xf))
abbrev Xhn:F:=(.le Xa (.sub XB Xr))
abbrev XGW:E:=(.add Xd Xv)
abbrev Xlv:E:=(.mulL 3 Xc)
abbrev XKU:F:=(.le Xa (.sub XG Xl))
abbrev Xln:A:=(.leaf XKU)
abbrev XLX:E:=(.sub XS Xq)
abbrev Xm7:A:=(.leaf (.le Xa XLX))
abbrev Xpe:A:=(.leaf (.le Xa Xq))
abbrev Xm0:A:=(.leaf (.le Xa (.sub XdW Xv)))
abbrev Xlk:A:=(.leaf (.le Xa (.sub (.add Xr X0) Xt)))
abbrev Xsb:E:=(.sub XF Xbv)
abbrev XpO:E:=(.sub XS Xt)
abbrev Xke:A:=(.leaf (.alt (.le Xa (.sub XA Xp)) (.le Xa Xp)))
abbrev XmV:A:=(.leaf (.le Xa (.add Xr Xt)))
abbrev Xcy:E:=(.mulL 4 Xk)
abbrev Xfb:A:=(.leaf (.le Xa (.sub Xr Xk)))
abbrev Xpt:E:=(.mulL 8 Xi)
abbrev XeT:A:=(.leaf (.le Xa (.sub Xr Xm)))
abbrev Xk9:A:=(.leaf (.alt XKU (.le Xa (.sub XG Xg))))
abbrev Xpb:A:=(.leaf (.le Xa (.sub Xr Xg)))
abbrev Xi4:E:=(.mulL 3 Xi)
abbrev Xnx:E:=(.sub XA XR)
abbrev XCT:F:=(.le Xa (.sub Xr Xe))
abbrev XeS:A:=(.leaf XCT)
abbrev XmM:A:=(.leaf (.both (.le Xa Xn) (.le Xa (.sub Xr Xn))))
abbrev XoR:A:=(.leaf (.both (.le Xa XU) (.le Xa (.sub Xr XU))))
abbrev Xux:A:=(.leaf (.le Xa (.sub Xr XE)))
abbrev XmU:A:=(.leaf (.le Xa (.add XlH Xt)))
abbrev XzM:E:=(.add (.add Xgj X2) XB)
abbrev XuB:A:=(.leaf (.le Xa Xb))
abbrev Xo0:A:=(.leaf (.le Xa (.add (.add XF XcN) Xd)))
abbrev XoV:A:=(.leaf (.le Xa (.add Xsv Xw)))
abbrev XxG:A:=(.leaf (.alt (.le Xa (.sub (.add (.add XS XcN) XN) Xw)) (.le Xa (.sub (.add (.sub XbJ XE) Xa2) Xw))))
abbrev Xqy:F:=(.le Xa (.neg Xb))
abbrev Xo2:A:=(.leaf (.le Xa (.add Xr XR)))
abbrev XnK:E:=(.sub Xal Xd)
abbrev XqY:A:=(.leaf (.alt (.le Xa (.sub Xa XnK)) (.le Xa (.sub XnK Xah))))
abbrev Xmy:A:=(.leaf (.alt (.le Xa (.sub (.add X2 Xb2) Xcu)) (.both (.le Xa (.sub (.sub (.sub (.sub (.add Xt XJ) Xv) XB) XS) Xb8)) (.le Xa (.add (.add (.add (.add (.sub Xbw XJ) Xv) XB) XS) Xb8)))))
abbrev Xth:A:=(.branch 3 (.branch 1 Xa0 (.branch 2 (.leaf (.le Xa (.add XkD XE))) Xux)) (.branch 5 (.branch 4 XC (.leaf (.le Xa (.sub Xr6 XK)))) (.branch 6 XaN Xm7)))
abbrev XKG:F:=(.le Xa (.sub Xr Xq))
abbrev XiZ:A:=(.leaf XKG)
abbrev Xur:A:=(.leaf (.le Xa (.sub (.add X2 Xb2) Xv)))
abbrev XG3:A:=(.branch 10 Xur Xm0)
abbrev Xq6:A:=(.leaf (.le Xa (.add XzM Xk)))
abbrev XHg:A:=(.branch 13 (.branch 12 XmU Xlk) (.branch 14 Xfb Xq6))
abbrev Xrb:A:=(.leaf (.le Xa (.add Xel Xc)))
abbrev Xrf:A:=(.leaf (.le Xa (.add Xp Xc)))
abbrev XoT:A:=(.leaf (.le Xa (.add (.add (.mulL (-2) XQ) XbJ) Xcu)))
abbrev Xx8:A:=(.leaf (.le Xa (.add (.add (.add Xbv Xaa) XbO) Xv)))
abbrev XtP:A:=(.leaf (.alt Xqy (.le Xa (.add (.sub (.add (.sub (.add XS X0) XB) XE) Xv) XcL))))
abbrev Xyf:A:=(.leaf (.le Xa (.add (.sub (.add (.add XaB Xbv) XbO) XaF) Xbu)))
abbrev Xpa:A:=(.leaf (.le Xa (.sub (.add (.sub Xsb XbO) XaF) Xbu)))
abbrev Xo9:A:=(.leaf (.le Xa (.sub (.add (.sub (.add (.sub Xet Xbv) Xt) XbO) XJ) XcR)))
abbrev Xo6:A:=(.leaf (.le Xa (.add (.sub (.sub (.add XpO Xb8) Xd) XJ) Xl)))
abbrev Xo4:A:=(.leaf (.le Xa (.add (.sub (.add (.sub XpO Xo) Xal) Xb) Xg)))
abbrev XtR:A:=(.leaf (.alt XcU XiE))
abbrev Xyp:A:=(.leaf (.le Xa (.add XR Xe)))
abbrev Xk3:A:=(.leaf (.alt Xqy (.le Xa (.add XA Xb))))
abbrev XxN:A:=(.leaf (.alt (.le Xa Xnx) XK2))
abbrev XyD:A:=(.leaf (.le Xa (.sub (.sub XzB Xb8) Xam)))
abbrev XoH:A:=(.leaf (.alt (.le Xa (.sub X0 Xt)) (.le Xa (.add (.sub XA X0) Xt))))
abbrev XoO:A:=(.leaf (.alt (.le Xa (.sub XkH Xv)) (.le Xa XGW)))
abbrev XGb:E:=(.sub Xc Xp)
abbrev Xq3:A:=(.leaf (.alt (.le Xa (.sub XGb XJ)) (.le Xa (.sub XGb Xar))))
abbrev XnL:E:=(.add (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub Xco Xdr) Xbv) Xcd) Xfu) XW) XlD) Xlv) Xg4) XaF) Xbn) XjL)
abbrev Xgg:E:=(.mulL 3 Xj)
abbrev Xq4:A:=(.leaf (.alt (.le Xa (.sub XI XG)) (.le Xa XI)))
abbrev XqZ:A:=(.leaf (.alt (.le Xa (.sub (.sub (.add XS XE) XB) Xv)) (.alt Xcp (.alt (.le Xa (.sub (.sub (.add (.add (.sub XdW Xv) Xq) XE) XB) Xu)) (.le Xa (.sub Xa (.sub (.add (.add (.sub XdW Xv) Xq) XE) XB)))))))
abbrev Xxx:A:=(.leaf (.alt Xev (.alt Xjk (.le Xa (.sub (.sub Xt X0) Xr)))))
abbrev Xos:F:=(.le Xa (.sub XK Xr))
abbrev XoD:A:=(.leaf (.alt Xcq XKY))
abbrev XEh:A:=(.leaf (.both (.le Xa Xj) (.le Xa (.sub Xr Xj))))
abbrev XG9:A:=(.branch 11 XmU Xlk)
abbrev XMu:A:=(.branch 17 (.branch 15 Xbj (.branch 16 Xrb Xrf)) (.branch 19 (.branch 18 Xo0 XoV) (.branch 20 XxG XoT)))
abbrev XMy:A:=(.branch 18 (.branch 17 XuB Xbj) (.branch 19 Xrb Xrf))
abbrev Xym:A:=(.leaf (.le Xa (.add (.sub (.sub (.add (.add (.sub (.add (.add Xu Xbv) Xcz) X2) Xaa) XbO) XM) Xv) Xpt)))
abbrev XjM:E:=(.mulL 3 Xn)
abbrev XNi:A:=(.branch 32 Xq4 (.branch 33 XtR Xk9))
abbrev Ya(x y:E):E:=.add x y
abbrev Yb(x y:E):E:=.sub x y
abbrev Yc(x y:E):F:=.le x y
abbrev Yd(x:F):A:=.leaf x
abbrev Ye(x y:F):F:=.alt x y
abbrev Yf(x y:A):A:=.branch 30 x y
abbrev Yg(x y:A):A:=.branch 37 x y
abbrev Yh(x y:A):A:=.branch 28 x y
abbrev Yi(x y:A):A:=.branch 24 x y
abbrev Yj(x y:A):A:=.branch 27 x y
abbrev Yk(x y:A):A:=.branch 36 x y
abbrev Yl(x y:A):A:=.branch 26 x y
abbrev Ym(x y:A):A:=.branch 31 x y
abbrev Yn(x y:A):A:=.branch 39 x y
abbrev Yo(x y:A):A:=.branch 32 x y
abbrev Yp(x y:A):A:=.branch 41 x y
abbrev Yq(x y:A):A:=.branch 42 x y
abbrev Yr(x y:A):A:=.branch 40 x y
abbrev Ys(x y:A):A:=.branch 29 x y
abbrev Yt(x y:A):A:=.branch 33 x y
abbrev Yu(x y:A):A:=.branch 43 x y
abbrev Yv(x y:A):A:=.branch 35 x y
abbrev Yw(x y:A):A:=.branch 22 x y
abbrev Yx(x y:A):A:=.branch 38 x y
abbrev Yy(x y:A):A:=.branch 21 x y
abbrev Yz(x y:A):A:=.branch 34 x y
abbrev YA(x y:A):A:=.branch 44 x y
abbrev YB(x y:A):A:=.branch 25 x y
abbrev YC(x y:A):A:=.branch 16 x y
abbrev YD(x y:A):A:=.branch 15 x y
abbrev YE(x y:A):A:=.branch 45 x y
abbrev YF(x y:A):A:=.branch 23 x y
abbrev YG(x y:A):A:=.branch 14 x y
abbrev YH(x y:A):A:=.branch 20 x y
abbrev YI(x y:A):A:=.branch 17 x y
abbrev YJ(x y:A):A:=.branch 18 x y
abbrev YK(x y:A):A:=.branch 46 x y
abbrev YL(x y:A):A:=.branch 47 x y
abbrev YM(x y:A):A:=.branch 12 x y
abbrev YN(x y:A):A:=.branch 49 x y
abbrev YO(x y:A):A:=.branch 19 x y
abbrev YP(x y:A):A:=.branch 48 x y
abbrev YQ(x y:A):A:=.branch 13 x y
abbrev YR(x y:A):A:=.branch 7 x y
abbrev YS(x y:A):A:=.branch 50 x y
abbrev YT(x y:A):A:=.branch 9 x y
abbrev YU(x y:A):A:=.branch 51 x y
abbrev YV(x y:A):A:=.branch 52 x y
abbrev YW(x y:A):A:=.branch 8 x y
abbrev YX(x y:A):A:=.branch 10 x y
abbrev YY(x y:A):A:=.branch 11 x y
abbrev YZ(x y:A):A:=.branch 53 x y
abbrev Y0(x y:A):A:=.branch 3 x y
abbrev Y1(x y:A):A:=.branch 6 x y
abbrev Y2(x y:A):A:=.branch 54 x y
abbrev Y3(x y:A):A:=.branch 55 x y
abbrev Y4(x y:A):A:=.branch 5 x y
abbrev Y5(x y:A):A:=.branch 56 x y
abbrev Y6(x y:A):A:=.branch 57 x y
abbrev Y7(x y:A):A:=.branch 4 x y
abbrev Y8(x y:A):A:=.branch 58 x y
abbrev Y9(x y:A):A:=.branch 2 x y
abbrev Yaa(x y:A):A:=.branch 59 x y
abbrev Yab(x y:A):A:=.branch 60 x y
abbrev Yac(x y:A):A:=.branch 61 x y
abbrev Yad(x y:A):A:=.branch 1 x y
abbrev Yae(x y:A):A:=.branch 62 x y
abbrev Yaf(x y:A):A:=.branch 63 x y
abbrev Yag(x y:A):A:=.branch 64 x y
abbrev Yah(x y:E):F:=.lt x y
abbrev Yai(x y:A):A:=.branch 65 x y
abbrev Yaj(x y:A):A:=.branch 66 x y
abbrev Yau(x y:F):F:=.both x y
abbrev Ycs(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27:Int):Lean.RArray Int:=(.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf a0) (.branch 2 (.leaf a1) (.leaf a2))) (.branch 5 (.branch 4 (.leaf a3) (.leaf a4)) (.branch 6 (.leaf a5) (.leaf a6)))) (.branch 10 (.branch 8 (.leaf a7) (.branch 9 (.leaf a8) (.leaf a9))) (.branch 12 (.branch 11 (.leaf a10) (.leaf a11)) (.branch 13 (.leaf a12) (.leaf a13))))) (.branch 21 (.branch 17 (.branch 15 (.leaf a14) (.branch 16 (.leaf a15) (.leaf a16))) (.branch 19 (.branch 18 (.leaf a17) (.leaf a18)) (.branch 20 (.leaf a19) (.leaf a20)))) (.branch 24 (.branch 22 (.leaf a21) (.branch 23 (.leaf a22) (.leaf a23))) (.branch 26 (.branch 25 (.leaf a24) (.leaf a25)) (.branch 27 (.leaf a26) (.leaf a27))))))
abbrev Ycv(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28:Int):Lean.RArray Int:=(.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf a0) (.branch 2 (.leaf a1) (.leaf a2))) (.branch 5 (.branch 4 (.leaf a3) (.leaf a4)) (.branch 6 (.leaf a5) (.leaf a6)))) (.branch 10 (.branch 8 (.leaf a7) (.branch 9 (.leaf a8) (.leaf a9))) (.branch 12 (.branch 11 (.leaf a10) (.leaf a11)) (.branch 13 (.leaf a12) (.leaf a13))))) (.branch 21 (.branch 17 (.branch 15 (.leaf a14) (.branch 16 (.leaf a15) (.leaf a16))) (.branch 19 (.branch 18 (.leaf a17) (.leaf a18)) (.branch 20 (.leaf a19) (.leaf a20)))) (.branch 25 (.branch 23 (.branch 22 (.leaf a21) (.leaf a22)) (.branch 24 (.leaf a23) (.leaf a24))) (.branch 27 (.branch 26 (.leaf a25) (.leaf a26)) (.branch 28 (.leaf a27) (.leaf a28))))))
abbrev Ycy(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29:Int):Lean.RArray Int:=(.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf a0) (.branch 2 (.leaf a1) (.leaf a2))) (.branch 5 (.branch 4 (.leaf a3) (.leaf a4)) (.branch 6 (.leaf a5) (.leaf a6)))) (.branch 11 (.branch 9 (.branch 8 (.leaf a7) (.leaf a8)) (.branch 10 (.leaf a9) (.leaf a10))) (.branch 13 (.branch 12 (.leaf a11) (.leaf a12)) (.branch 14 (.leaf a13) (.leaf a14))))) (.branch 22 (.branch 18 (.branch 16 (.leaf a15) (.branch 17 (.leaf a16) (.leaf a17))) (.branch 20 (.branch 19 (.leaf a18) (.leaf a19)) (.branch 21 (.leaf a20) (.leaf a21)))) (.branch 26 (.branch 24 (.branch 23 (.leaf a22) (.leaf a23)) (.branch 25 (.leaf a24) (.leaf a25))) (.branch 28 (.branch 27 (.leaf a26) (.leaf a27)) (.branch 29 (.leaf a28) (.leaf a29))))))
abbrev YcF(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26:Int):Lean.RArray Int:=(.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf a0) (.branch 2 (.leaf a1) (.leaf a2))) (.branch 4 (.leaf a3) (.branch 5 (.leaf a4) (.leaf a5)))) (.branch 9 (.branch 7 (.leaf a6) (.branch 8 (.leaf a7) (.leaf a8))) (.branch 11 (.branch 10 (.leaf a9) (.leaf a10)) (.branch 12 (.leaf a11) (.leaf a12))))) (.branch 20 (.branch 16 (.branch 14 (.leaf a13) (.branch 15 (.leaf a14) (.leaf a15))) (.branch 18 (.branch 17 (.leaf a16) (.leaf a17)) (.branch 19 (.leaf a18) (.leaf a19)))) (.branch 23 (.branch 21 (.leaf a20) (.branch 22 (.leaf a21) (.leaf a22))) (.branch 25 (.branch 24 (.leaf a23) (.leaf a24)) (.branch 26 (.leaf a25) (.leaf a26))))))
end ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69
section
open ProximityPrize.SubmissionBinaryLower.IntSum67
private def Za:Proof:=(.sum 17 18 0x280054120a3c030b88889404e0a0618130281c4406282a0414020c8346c42370d08838582452)
private def Zb:Proof:=(.sum 16 19 0x441c3040343c3420441a403e24340c786444140ca4061c38485008641c6c446e0c2214243452)
private def Zc:Proof:=(.sum 17 20 0x40200500128842412421d0d1e0185c540c320a05039880c44381a0b6118160cd80684835251b168e82c2c)
private def Zd:Proof:=(.sum 17 25 0x341c30200b00868343c0032230a0a8c8742c28123c510c06818140e4203190e0c82d046030311819180d0646c5038711cc884c6448)
private def Ze:Proof:=(.sum 17 25 0x441c30200b00888342c0032230a0a8c8742c28123c510c30094440c4203190e0882d0460a0311819200d0e06a3236281c0884c6448)
private def Zf:Proof:=(.sum 17 25 0x341c10200300868340c003223020a848740c28123c390c088188406221c0d05a08c060621033191b0a0e10473123b1109828586448)
private def Zg:Proof:=(.sum 12 2 0x84c868)
private def Zh:Proof:=(.sum 14 10 0x40e8c3050d24088129038614945a5179424)
private def Zi:Proof:=(.sum 17 16 0x321c0b04048e9004c220609049080c645a1a1a191a208dc241e1211070a0c88c4420)
private def Zj:Proof:=(.sum 17 20 0x2a0d480f8a8308440921b0d1d0585414429026190305824c4064a1a0d05240cc9468c2370d08928400c52)
private def Zk:Proof:=(.sum 16 21 0x441a703e441844000c32743614743442804c103a240c24063434805c3468406c846e141e805824201c52)
private def Zl:Proof:=(.sum 18 19 0x541a580f96438590705418111d02c2a20120840c1104904062d0d0c04e15180c468811b84422030a0c420)
private def Zm:Proof:=(.sum 18 20 0x15069603e590e1641c1506044740b0a9a04860130840c1104904062d0d0541430138c064311a2046e110880c28)
private def Zn:Proof:=(.sum 16 21 0x2c1a703e7438741c2c181c742c2c4848284c340c1c1264063c342c14484e28644c68c46e1c220c282420)
private def Zo:Proof:=(.sum 14 10 0x40f8c3250da408813103a615945e5181422)
private def Zp:Proof:=(.sum 17 21 0x903e2617250e0380424440e05250d868e9904808253101908b494345a0a1817120c89468c237021c188449446)
private def Zq:Proof:=(.sum 16 21 0x241a303e242e6438641c2418344408260c2414741c04240c440634348462306634688473341e24223446)
private def Zr:Proof:=(.sum 17 16 0x321d090d048fcc04e201e11030c8b41436120c191c208ec287812140b0b8c0906426)
private def Zs:Proof:=(.sum 17 16 0x321d090d048fcc04a201e11030c8b41436120c18198c8e10476143c090a0585c6048)
private def Zt:Proof:=(.sum 14 10 0x50f8c3450e2408813903c615945e5189428)
private def Zu:Proof:=(.sum 15 20 0x787c70ea2001434787031fb825404e407850310281c5a386d106202e1c7088ed0160c241c26)
private def Zv:Proof:=(.sum 17 22 0x1287c48324a1d07000488c94381a3f641283818104c620321169286cb418242e2419928e18476043c2b0a030b09048)
private def Zw:Proof:=(.sum 18 24 0x790f83c023d100382c39029e4380f0a8547e09081044229030a41a51018f4362b17a84640d1aa806c3d1c0e0780d1f0f424490a08452)
private def Zx:Proof:=(.sum 18 23 0xc41a2b0e04c3411070c41811100342e31028ac32071d2b044180d8340c51058604c031584c3013198c46c101b8c054121084c20)
private def Zy:Proof:=(.sum 15 20 0x787070d2200142e786431d3822404a406c50310261c563861105202c1c6688d90150c211c20)
private def Zz:Proof:=(.sum 16 21 0xac384c34441c4440342eac321c7450446036340c604c0c564c3044144c66c068c46c406ec05448424c20)
private def ZA:Proof:=(.sum 14 10 0x50e0c2e50ca4088129036614945a5179422)
private def ZB:Proof:=(.sum 16 20 0x4c384c34340044404c321c745044340c204864062c564c3044144868c46c106e3422305448424c20)
private def ZC:Proof:=(.sum 19 18 0xe0e01c1a03854070a0623d24446980a861031820307416488dd811d0983b054220c84c490b0fa121245a)
private def ZD:Proof:=(.sum 17 20 0x302111000b824643a123d090b8c88d0054220605051080c34384036191b880e504741211070b08848345a)
private def ZE:Proof:=(.sum 17 22 0x18084440206002b0a87814c43a5614091e848606446c02a1103028288406321c411ab80d8646e903b411e4c844345a)
private def ZF:Proof:=(.sum 17 17 0x6042321e190805824247a502a11030482884061a1c18158c8dd047412110909838584424)
private def ZG:Proof:=(.sum 17 16 0x321e0b04848f50054220609051080c64621a1c191ba08e824221213070b0c0984424)
private def ZH:Proof:=(.sum 18 20 0x1b07180421b0686c2a610e86c28111e8c446581398054210310406310e0f41634190c46e811d0242631090645a)
private def ZI:Proof:=(.sum 17 21 0x3c1c60210f0687854c43a1e14091e8c88cc05422061d051080c605e321c0905988cc54683237411d0c848345a)
private def ZJ:Proof:=(.sum 16 21 0x341c6042341a20401434643a147a0c2e34466054240c0c14840634381416606c346e8474142634241c5a)
private def ZK:Proof:=(.sum 17 19 0x1b07190846c1a3420330e828f43446982a09030880c3438060b341b068dc847406110309858481c5a)
private def ZL:Proof:=(.sum 19 18 0xe0e4c03203834070a80e140c47a4888c61031820307416488dd811d0983b054220c84c490b0fa121245a)
private def ZM:Proof:=(.sum 16 23 0xc1c604230320c1a64483c2a643a3c28247a3404440c4414840664381416c46a606c646e4474c4794422604c2424)
private def ZN:Proof:=(.sum 17 22 0x18085803222010300158543c0a621d2b0a048f4243032231103028288406321c411ab80d8646e903b411e4c844345a)
private def ZO:Proof:=(.sum 15 20 0x18386108e1e3420183430a8e1d0c2818f45030c291414480c70e060b0c6838dd11d0c261c24)
private def ZP:Proof:=(.sum 16 21 0x3042343c644a2c2a0c0a343a2c28147a240c305224144406343814160c66606c346e84743076304c3424)
private def ZQ:Proof:=(.step 25 ZN (.step 38 ZM (.step 41 ZO ZP)))
private def ZR:Proof:=(.sum 18 22 0x33070c042310f0c42033068c040030a86434030a0247a49118440c050520406190e0141630158646e411d0142215090945a)
private def ZS:Proof:=(.sum 19 20 0xa83888109121e224200a83414100161a0847a1c09c41030560a2a406228703d058c02b1846e808e8210981e1618424)
private def ZT:Proof:=(.sum 17 21 0xcc1cc021610f30840cc1a6020030a81850247a322330150881814144203190e0282c646e823a05088a848345a)
private def ZU:Proof:=(.sum 16 21 0x441c6042441a142a340a643a1428147a3446a04e240c44180c1444063438346e84741876306034241c5a)
private def ZV:Proof:=(.sum 17 23 0xb0712084943c42100b0690894342a4a1d0d0a068f45c0c060731018c0bc14624a1c0d05928dcc870c23a081d920989424)
private def ZW:Proof:=(.step 38 (.step 54 (.step 32 ZJ ZK) ZM) ZV)
private def ZX:Proof:=(.sum 18 22 0x10110943817050440a110f06484410c0c40831030c41a55059205c2d0e9c462c11a1206a281bb0070491d0a4800f0b9244c)
private def ZY:Proof:=(.sum 20 23 0x400448003419c023844a19c2c3840a4043c19c2a14484044482840c2841a504063c43a1ec623806c3c474a047a2207c3c424264283844c02456)
private def ZZ:Proof:=(.sum 19 25 0x340440806843009622514c2c50814d10f0a615104840889081030e20d40406608745f18882343006a580d8c11d3823d1a07c208fe790a1622602456)
private def Z0:Proof:=(.sum 17 20 0x402205001288c2414421e0d2101860540c320b05041880c443a1a0c611a160dd80704839251d169002c2e)
private def Z1:Proof:=(.sum 21 25 0x840448401a307008a38006c44a1ae161c10290887835c2a142421190c8188905040c502031e10e878831404683c0351d01b0f08e89007ca023f9290a0d889806456)
private def Z2:Proof:=(.sum 17 22 0xc088a0342200191285858643c161509210f8084410321d0906208d0a06a3036101c080e46474403b511fc8850644c)
private def Z3:Proof:=(.sum 17 23 0x181114068840032250f0b0c8783c2a12422b01108188406321d0906080c104685035181b080e04072323a201da88fe644c)
private def Z4:Proof:=(.sum 19 23 0x78110f01a084003c894230b0f21e08c2a14908110c86e020c40c10820a1018f21d12064a08d0781a870360c0703c0ed711fca2141e44c)
private def Z5:Proof:=(.sum 17 21 0x6044501a191283858643c0e150921098088406321d0906080c104685035181b080e04072323a511fd0850644c)
private def Z6:Proof:=(.sum 17 19 0x181108800644a1616190f0585424843e0211041080c643a120c28180c0d86072323a411e88850644c)
private def Z7:Proof:=(.sum 15 21 0x184448043000e251c3c190830c860b240638747060830446810dc61c8e3a187888fe3200e141c4c)
private def Z8:Proof:=(.sum 17 25 0xc1e3022140d018380c003225070b0c8781c2a1242050c838083c0c060821018c87434188234181a840dc6474823f892088850644c)
private def Z9:Proof:=(.sum 18 17 0x1243c191eac04a20140c40c19051840649178943829059206a491bb04740a1d86424130a92448)
private def Zaa:Proof:=(.sum 15 22 0x120e30424060d0f320f241a1850d0e8613147a380890318274406687091a1835346ec8e891e52123448)
private def Zab:Proof:=(.sum 17 24 0x3e0e1210898781c023e0d2111838507c0a261d0709838f5d04a1a0610139a8306406182d0317898704c6e623a081d898904c22)
private def Zac:Proof:=(.sum 17 24 0x4821120c128783c02420f291190850943a42130d1ea20941c0c082713041880c605a4a1c1d05920d4946ec23a0a1da80b89448)
private def Zad:Proof:=(.sum 16 22 0x641c7042641aa4000c34743a147a34448050103e404c241024064058343880608064346e84743420805c1c56)
private def Zae:Proof:=(.sum 16 19 0x704284000c34743a147a3444e04a8050103e240c2406343884168060346e8474805c34221c56)
private def Zaf:Proof:=(.sum 17 24 0x2e0e241089060943c120f1706a280024464a1d0d1e86094740c2a0831018e8bc943830302a19120d4946ec23a021d980b89448)
private def Zag:Proof:=(.sum 17 22 0x1208448304a1e09078380024464a1d0d1eb20941c0c62031d1792870b4162430241a928dd8474043b2b09030b89448)
private def Zah:Proof:=(.sum 17 23 0x19070e0848030320d290001868743a0a3d0d11100a0103ea02609040480c40581a1c6819060d4346e4038211d100b81c56)
private def Zai:Proof:=(.sum 16 25 0x70420830143c24461434743a147a0c042444304a203e1c0c104e0c10343834162064346e887084742876805c144834221456)
private def Zaj:Proof:=(.sum 16 20 0x48424c3c340044464c3a1c7a504a340c204e64062c5e4c3844164870c47410763424305c4c484c22)
private def Zak:Proof:=(.sum 21 27 0x4107108084640304221e04106a1088c2a434256142110e89584c2c47a0ce021500f8b08188404e042032110e01882c88468420352a01b1088dcd84742103b2211e45c84884448)
private def Zal:Proof:=(.sum 17 22 0x12084943c0e0121078380084460e14250e8384c347a320670131880c145e4a1c2105928dd8474103b25080c8489448)
private def Zam:Proof:=(.sum 15 10 0xa1a4408286c814101f1c1450b45188a330c2a)
private def Zan:Proof:=(.sum 15 22 0x120e3042406190f320f241a688c30a0613147a38089032203343848d0c1a9836346ec8e891e52123448)
end
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem aw {k l a d o z i yy R H T w g e m π₀ yr uu zz y g₁ P rA rB exc rJ fee:ℤ}
 (F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(b2:0<=a)(d9:0<=a-z)(e2:0<=m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(c0:0<=a+d-o+R-g+2*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(d2:0<=1-rA)(W:0<=1-rB)(v:0<=w+yr+rB)(x1:0<= -4-k+2*o+2*R+2*rA)(ubT:0<=1-i)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aQ:0<=(0)-(R-T)\/0<=(R-T)-(8))(aN:0<=exc)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aO:0<=rJ/\0<=1-rJ)(aP:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 exact IntSum67.sumFalse
  (ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69.YcF k l a d o z i yy R H T w g e m π₀ yr uu zz y g₁ P rA rB exc rJ fee)
  (open ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69 in (YO (YT (Y7 (Y9 (Yad (Yd (Yc Xa (Ya XkD XE))) Xux) (Y0 XC XaN)) (Y1 (Y4 Xm7 X1) (YR Xm0 (YW XmU Xlk)))) (YG (YY (YX Xpb (Yd (Yc Xa (Ya XzM Xg)))) (YM XuB (YQ Xbj (Yd (Yc Xa (Ya Xel Xi)))))) (YC (YD (Yd (Yc Xa (Ya Xp Xi))) Xo0) (YI XoV (YJ XxG (Yd (Yc Xa (Ya (Yb (Ya (Yb (Ya XS Xp) Xt) Xal) Xb) Xbd)))))))) (Yh (YF (Yy (YH (Yd (Ye Xqy (Yc Xa (Ya (Yb (Ya (Yb (Ya XS X0) XB) XE) Xv) Xcy)))) (Yd (Yc Xa (Yb (Ya (Yb (Ya (Yb Xet Xbv) Xt) XbO) XJ) Xbu)))) (Yw (Yd (Yc Xa (Ya (Yb (Yb (Ya XpO Xb8) Xd) XJ) XG))) (Yd (Yc Xa (Ya (Yb (Ya (Yb XpO Xo) Xal) Xb) Xl))))) (YB (Yi (Yd (Ye (Yc Xa (Yb XI XG)) (Yc Xa (Yb XI Xl)))) Xo2) (Yl Xao (Yj XeS (Yd (Yc Xa (Ya (Ya XR XI) Xe))))))) (Yt (Yf (Ys (Yd (Yc Xa (Ya (Ya (Ya XeL X2) Xb8) XL))) X3) (Ym (Yd (Yc Xa (Ya (Yb Xj Xk) Xf))) (Yo (Yd (Ye (Yc Xa (Yb (Yb Xi Xp) XJ)) (Yc Xa (Yb (Yb Xi Xp) Xbd)))) XqY))) (Yv (Yz Xaq XaO) (Yk Xmy (Yg (Yd (Yau (Yc Xa Xf) (Yc Xa (Yb Xr Xf)))) (Yd (Yah (Ya (Ya (Ya (Ya (Ya (Yb (Ya (Ya (Yb (Ya (Ya (Ya (Yb Xco Xdr) Xbv) Xcd) Xfu) XW) XlD) Xi4) Xg4) XaF) Xbn) XjL) Xlw) (.mulL 8 Xj)) Xa)))))))))
  (.step 23 (.step 32 (.sum 15 17 0x302e3860d0a8625341648645021205240c480870a1c201c4288883068a0e1438) (.step 17 (.sum 18 21 0xc02e310d058221b018c42a17080444a190c8840809040b40c41010c4281b0e860403110a044419068c436190703438) (.step 35 (.step 31 (.sum 19 23 0xa80b886002a4342104499019521510c201c89411090e2041a41070808a90a0ae1d0843c5407c981015221684442c08c21124e20f2a436) (.step 19 (.sum 19 23 0xa80baa01310c00548684208932032a42a218403912822121c40834820e1011521415c3a0807c981015221704442c08c99068e20f2a436) (.sum 19 24 0x6c05c98099b21a0c8226c8543308092251042433804410c92204484046c8502903a621e3603e2c080d910a22220404698892b1079b21b08438))) (.step 31 (.sum 19 24 0x3c05c1b000f21a068222080c790a836100a44a50848610c8a204284043c850270ea821e0603e2408079108d023504493083481078f21b0c438) (.sum 19 26 0x4e0a2102e11800270490a1a088221180c850a846100b44a88848390c8b2042c404428503103a321e2103e26080851089222220468c892750790a1b07438))))) (.sum 16 17 0x602e642c64183430144a343224082c0a2c0c44043428140e34428444141e341c1c38))
  (((((F&c2)&j&b2)&(d9&e2)&h&p&e7)&((I&A)&c8&G&q)&(x&r)&b8&a8&c0)&(((D&n)&b3&E)&(C&M)&d2&W&v)&((x1&ubT)&aL&ubZ&aQ)&(aN&plusnfee)&aM&aO&aP)
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem aA {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=a+d-o+R-g+2*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(c6:0<=w+rA)(W:0<=1-rB)(v:0<=w+yr+rB)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(x1:0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(j6:0<= -2-k+xr-rB\/0<=k-xr+rB)(s8:0<= -1-T-m\/0<=T+m)(ubT:0<=1-i)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aR:0<=(0)-(R-T)\/0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67)\/0<=(R-T-rem67)-(16))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aO:0<=exc)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aP:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(plusrlo:0<=rem67)(aQ:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 exact IntSum67.sumFalse
  (ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69.Ycv k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rem67 exc rJ fee)
  (open ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69 in (Yf (YD (YR Xth (YY (YT (YW XiZ X1) XG3) XHg)) (Yw (YJ (YC XuB (YI Xbj Xrb)) (YH (YO Xrf Xo0) (Yy XoV XxG))) (Yl (Yi (YF XoT Xx8) (YB (Yd (Yc Xa (Ya (Yb (Ya (Yb (Ya XS Xp) Xt) Xal) Xb) Xar))) XtP)) (Yh (Yj Xyf Xpa) (Ys Xo9 Xo6))))) (YE (Yg (Yt (Ym Xo4 (Yo XtR Xk9)) (Yv (Yz Xo2 Xyp) (Yk XeT (Yd (Yc Xa (Ya (Ya XR XG) Xm)))))) (Yp (Yn (Yx Xke Xee) (Yr Xk3 XxN)) (Yu (Yq XyD XoH) (YA Xcw (Yd (Ye (Yc Xa (Yb (Ya XcT XI) Xm)) (Yc Xa (Ya (Yb XF XI) Xm)))))))) (YZ (YN (YL (YK XoO X3) (YP XmV (Yd (Yc Xa (Ya (Yb XU Xi) Xn))))) (YU (YS Xq3 XqY) (YV (Yd (Ye (Yc Xa (Yb Xa (Yb XnK Xf))) (Yc Xa (Yb (Yb XnK Xf) Xem)))) (Yd (Ye (Yc Xa (Yb Xa (Yb Xi Xn))) (Yc Xa (Yb (Yb Xi Xn) Xu))))))) (Y6 (Y3 (Y2 (Yd (Ye (Yc Xa (Yb XD (Ya Xc Xp))) (Yc Xa (Yb (Ya Xc Xp) XbG)))) XaO) (Y5 XdC Xmy)) (Yaa (Y8 XmM (Yd (Yc Xa (Yb Xah Xf)))) (Yab XcD (Yd (Yah (Ya (Ya XnL Xgg) (.mulL 8 XU)) Xa)))))))))
  (.step 50 (.step 32 (.step 37 (.sum 17 20 0x3a0e30100e8343412621d091e0785c6444802511030182064180a0a21018c870e0643236411b8c8483452) (.step 39 (.step 40 (.step 38 (.step 42 Za (.sum 16 20 0x904034003c42943a1c781c2e1444b04a941e1c14340e640670544c3898644c6cc46e14264c240c52)) (.sum 18 20 0x34100540017108d43a0b1e02c2e09110d41e80130441415038a4061b0e0b4163e1907c6c511b87c22030b01452)) (.sum 15 16 0x20803048a1d0c78209c5030a0a240618706140c321c6c88dc30886161424)) (.sum 16 19 0x241c9040241a4c42943a1c78142e104a904e340c141464064c38241688644c6cc46e24264c24))) (.step 37 (.step 39 (.sum 14 5 0xc12812a04e3041418) (.step 31 (.step 40 Zb (.sum 17 20 0xa0e18100c87864200a0d040f8186824782025110309828a4061a1c1814068bc20643236411b838586424)) (.sum 16 20 0x741cd040d43cd420741a703e14783444204a704e240c0c100c14440634381064346c846e34241c52))) (.step 40 (.step 31 Zb (.step 39 (.step 38 (.step 42 Za (.sum 16 20 0x9040943c942034003c421c781c2e1444b04a1c14340e640670544c3808644c6cc46e14264c240c52)) (.sum 17 20 0x4820250f1284034001e21071e0385c1444a02607050681c6406261c1d05810c84c6c623713088284c0c52)) (.sum 15 19 0x11073820743ce841106a01f0c7848890138a062406387021404321c6c88dc3088a121452))) (.step 39 (.sum 17 17 0x6040321e1908058242478502711030482884061a1c18140c8d9046e12110909838584424) (.step 31 (.sum 17 20 0xa0e18100c87864200a0d040f8186824781025110309828a4061a1c0d058c0a020643236411b838586424) (.sum 16 20 0x241c7040743c7420241a203e1c78104a204e340c341464062c382416485018644c6cc46e142c4c24)))))) (.step 21 (.step 32 (.sum 16 23 0xc1c60400c1a6446282a1412643a2c2824784430440c441484066438341684602064646c846e8473142264485424) (.step 40 (.step 49 (.sum 16 19 0x6446182a14120c0a1c2814784430240c24144406343830500c5c846030625064346c84736448) (.step 37 (.sum 14 21 0xc1c306b44620a8c2831e3430412940c505240670e1850517b460618986471b146ed1cf448) (.sum 14 21 0xc1c306b44620a8c2831e3430412940c505240670e14166143460618986471b146ed1cf448))) (.step 37 (.sum 18 20 0x110712040490f1242011068102a050a04478070b8804a21030841441018943830140545e311b2046e070b0c424) (.sum 15 19 0x3071820343c684030684150c2818f04128a061414480c70e0a0b185030c871b22371c24)))) (.step 49 (.step 56 (.sum 19 22 0x1a012a44606054690281a140e4782086071030a20c384062a8705d17102302a062340c8a91b282370e870408e67109856162a448) (.step 44 (.sum 17 19 0xd0d8782424784218090b88810440c1a0a181606870845c82301818840c8646c82399109838586448) (.step 45 (.sum 18 21 0xcc0285118c82a1f0d0cc28191e184303103364063c1609438c1181206218191246c541c304731309aa85a130b12448) (.step 52 (.sum 18 20 0x330006446091e17430070302c0e2101834381f059046018188c064781a0646c3a1c2e47311098a05a070b06448) (.step 53 (.sum 13 9 0xc00609302b83186283261a90e105a) (.step 32 (.step 51 Zc (.sum 16 15 0x34420c1214784430240c4406846030621066346c40708473147624261c2c)) (.sum 16 20 0x241c9040943c9420241a4c421c78142e340c141464064c381c160c5ec4600864c068486a4c6c2426))))))) (.step 25 (.step 56 (.sum 18 22 0x800c81c0221118182a210281c28111e044442103084184101844381b1708064311b2046e181c0c42219098442c211202452) (.step 37 (.sum 14 5 0x2032304a04a3041418) (.step 32 (.step 52 Zd (.step 51 (.step 53 Ze Zc) Zf)) (.sum 15 25 0x2c1cc08190f060164205834d1084150c0a185051e2218204a48191019a1c141648c0c189832346cc8dc81c1239a426)))) (.step 32 (.step 56 (.sum 19 25 0xc1c3c080740c8060d0ac003c88c260a8f21d09c28148f0310c09e0209c0c1581ca1018f21c0f416a08c07818890321e46c060e1411cca2131e448) (.step 52 Zd (.step 51 (.step 44 (.sum 17 24 0x120e040c848343436123c190c0785c1404220411030e82860581a1c2117028bd046030310819980d0646c2239891d038586448) (.step 37 (.sum 20 27 0x4241c24040048324241a404460482a0e4343840a2443a04c280c4781b430c904a1840c6ac18684061c05824438604602406214066600682446c0d870144740a42624448) (.step 53 Ze Zc))) Zf))) (.sum 15 21 0x241cc08080cb21e64204834d1084150c2828f07011206440668709181831306468d991b9239a426))))))
  (((((L&F&c2)&(j&c3)&b2&d9)&((h3&e2)&a9&h)&(p&e7)&I&A)&((c8&G&q)&(x&r)&b8&a8)&((t&c1)&c0&D)&(b1&a7)&n&b3)&(((E&a3&C)&(M&c6)&W&v)&((c7&f5)&d0&p4)&(x1&j9)&k0&j6)&(((s8&ubT)&ucI&aL)&(ubZ&aR)&uch&ubp)&((aN&aO)&plusnfee&aM)&(aP&plusrhi)&plusrlo&aQ)
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem aB {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=a+d-o+R-g+2*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(d2:0<=1-rA)(c6:0<=w+rA)(W:0<=1-rB)(v:0<=w+yr+rB)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(x1:0<= -4-k+2*o+2*R+2*rA\/0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(j6:0<= -2-k+xr-rB\/0<=k-xr+rB)(s8:0<= -1-T-m\/0<=T+m)(ubT:0<=1-i)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aR:0<=(0)-(R-T)\/0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67)\/0<=(R-T-rem67)-(16))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aO:0<=exc)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aP:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(plusrlo:0<=rem67)(aQ:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 rcases x1 with x1|x1;exact aw F c2 j b2 d9 e2 h p e7 I A c8 G q x r b8 a8 c0 D n b3 E C M d2 W v x1 ubT aL ubZ aR aO plusnfee aM aP aQ;exact aA L F c2 j c3 b2 d9 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c1 c0 D b1 a7 n b3 E a3 C M c6 W v c7 f5 d0 p4 x1 j9 k0 j6 s8 ubT ucI aL ubZ aR uch ubp aN aO plusnfee aM aP plusrhi plusrlo aQ
set_option maxHeartbeats 14000000 in
private theorem aC {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rC exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c0:0<=a+d-o+R-g+2*g₁)(D:0<=a+2*d-i+e-m+4*g₁)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(d2:0<=1-rA)(U:0<=1-rC)(v:0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(e8:0<= -H\/0<= -1+H)(x1:0<= -4-k+2*o+2*R+2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aR:0<=(0)-(R-T)\/0<=(R-T)-(8))(aO:0<=exc)(aN:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aP:0<=rJ/\0<=1-rJ)(aQ:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 exact IntSum67.sumFalse
  (ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69.Ycs k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rC exc rJ fee)
  (open ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69 in (Ys (YG (YR Xth (YX (YW XiZ (YT X1 Xur)) (YM (YY Xm0 XmU) (YQ Xlk Xfb)))) (Yy (YI (YD Xq6 (YC Xbj Xrb)) (YO (YJ Xrf Xo0) (YH XoV XxG))) (YB (YF (Yw XoT (Yd (Yc Xa (Ya (Yb (Ya (Yb (Ya XS Xp) Xt) Xal) Xb) Xar)))) (Yi (Yd (Yc Xa (Ya (Yb (Ya (Yb (Ya XS X0) XB) XE) Xv) XcL))) Xpa)) (Yj (Yl Xo9 Xo6) (Yh Xo4 Xq4))))) (Yu (Yk (Yo (Yf Xk9 (Ym Xo2 XeS)) (Yz (Yt XeT (Yd (Yc Xa (Ya (Yb (Ya XR XG) Xg) Xm)))) (Yv Xke Xee))) (Yn (Yg (Yd (Ye (Yc Xa (Yb (Ya (Yb Xy Xo) Xb) Xm)) (Yc Xa (Ya (Yb Xo Xb) Xm)))) (Yx Xk3 Xf1)) (Yp (Yr (Yd (Yc Xa (Ya (Ya (Ya XeL X2) Xb8) Xam))) XoH) (Yq Xcw XoO)))) (YS (YK (YA (Yd (Yc Xa (Yb (Ya Xo Xb) Xm))) (YE XqZ X3)) (YP (YL Xxx XmV) (YN (Yd (Yc Xa (Ya (Yb Xn Xi) Xj))) Xq3))) (Y2 (YV (YU XqY XcD) (YZ (Yd (Ye Xev (Ye Xhn (Ye Xos (Ye Xcq (Yc Xa (Yb Xf Xr))))))) XoD)) (Y5 (Y3 Xba Xmy) (Y6 XEh (Yd (Yah (Ya (Ya XnL XcS) (.mulL 8 Xn)) Xa)))))))))
  (.step 29 (.step 37 (.sum 17 16 0x321b0b04848e5004a220609051080c64561a191919a08d824201212070a8c8844422) (.step 50 (.sum 15 17 0x303a3878d0d0639304a487c50312082414480c70c9c321c6688d83080a11144e) (.step 20 (.step 28 (.step 36 (.sum 15 20 0x183860e8e1b341e183420a0e1a0c2618e45030c241414480c70c860b0c5e38cd11b0e211c22) (.step 55 (.step 38 (.step 34 (.sum 16 22 0x341ca83a4c36341a34303028ac3434261c723044404a6038340c604c4c564c32245e4c66c46c206e4c424c22) (.step 53 (.sum 16 22 0xa83a4c36340034303028ac3434261c72d044404a6038340c604c4c564c3284164c66306ac46c206e4c424c22) (.step 52 (.step 49 (.sum 15 22 0xa0e183a386c3008a0d082838683098639204460945030a0a240638ac70c8c311c6610d021aa2361c42) (.sum 17 25 0x9c1ca81d130b9286c9c1a0a00190c0c051543432130d1c86088e04a601c150318098140e4a2b250c920c494662434611b050dc9442)) (.step 52 (.sum 16 21 0xa83a4c3634303028ac3434261c72d044404a6038604c340e4c564c3284164c663068c46c206e4c424c22) (.step 52 Zg (.step 52 (.sum 12 2 0x86886a) (.sum 17 22 0x9838f03a4a1b13068686048287a1a1309868e440442025180e0c81834144a2b250c8a82c9068c236081b928849422))))))) (.sum 16 20 0x1c1c303a34361c1a10280c0a3434142614720c08240c484c24143456343214163466846c34423422)) (.sum 20 27 0x5c03a334366644014c30420280e40a5c43442426114721842c0e4081d43e290382240c330481c41433432304609b064334665846c6806e304711d42033442164220ec4e))) (.sum 15 24 0x307450b8e1b2400286040a0e1a142618e45011204243e40705030a0a1c56386511810321c6688e27080e21144e)) (.step 55 (.step 28 (.step 38 (.step 49 (.step 41 Zh (.step 34 (.sum 17 23 0x1f07090744c360e011f06830507c0a261a0709838e5404408250d031a8306406182913158986448622633311b040dc4c42) (.sum 17 21 0x903a4a1b07008380018284a1a0709868e5c044502519031880c94564a192105920c49466c236081b8c8489442))) (.step 36 (.sum 15 22 0x120e303a485cd0db20f241a1050d0d06131472380890318244406686491818313466c8d891c52123442) (.step 41 Zh (.step 34 (.sum 17 24 0x3e0e120e8986c1c023e0d2110030507c0a261a0709838e5d0441a0610121a830640618290315898644c666236081b898844c22) (.step 42 (.sum 17 24 0x481d130b9286c3c025220200a1286884261a394411038185048260731018c0a444564a191d05920c49466c2360a1ba80a89442) (.step 46 (.step 53 (.sum 17 23 0x240e8985c943656000910128683472c822190302090c406422b250c9682c485c48312519890d5846c043719090c0a89442) (.step 44 (.step 40 (.sum 16 23 0x4c1c603a34364c1a8c001c3064341472604a3038204c240e2050345634326858685c3466846c34200c2468543442) (.sum 15 19 0x60e8e1b2400386831c9822140e480c8140e2b1c3220b04170e33446c28484150e211c22)) (.step 44 (.sum 15 22 0x120e383a386c90692001430786831ca025203828188130e2b1c3280b07199035446c18410150e211422) (.step 44 (.sum 17 24 0x2e0e240e8985c94362e0d45000488094341a390c110e81810482a073101908ac9432302c2a17120c49466c236021b980a89442) (.sum 17 24 0x2e0e240e8985c94360e0117068488094341a390c11020905c1462032115928646058483125198e0d5846c04371b090b0a89442))))) (.step 46 (.step 53 (.sum 16 24 0x383a442e1c364400143010283c3414260c723404404a2038140c204c1c561c324416f05c08621c66406a446c1c421422) (.step 52 (.step 35 (.step 40 (.sum 16 24 0x341c383a442e1c36341a540014303c340c72404a2038204ca046140e20501c561c32d05c18621c664068446c40541c42) (.sum 15 20 0x307450b8e1b2400386831c8822140e480c8140e2b1c3280b87198834446c28484150e211c22)) (.sum 16 20 0x483a4c36340044404c341c72340c2048e04664062c564c3244164c66c46c106e4c20342430544c42)) (.step 52 (.sum 16 21 0xa83a4c3644403430ac341c7250446038340c2048604c2c564c3244164c66c068c46c406ec0544c424c22) (.step 52 Zg (.step 52 (.sum 12 2 0x86886a) (.sum 16 22 0x241c483a4c36441e241a140044404c341c72340c64060c564c324868206ac46c106e1c20342430544c423422)))))) (.sum 16 24 0x303a0c2e3436241e0c002440082834340c26147250441c0c0c0e440614563432305c10623466846c086e242434422422)))))))) (.sum 17 24 0x160e240e9286c1c02420f0b069088018281605250d0384c34720a0419031a09814564a190d05928cd846c10371909128849422)) (.sum 20 28 0x8d03a2a42e8d4368d41e8d4403bc302a0283240a8d4342a4262f4721b42c324088343e770385e40c8d432de460500648d4669a46c2a06ede47166c20644248d44226c2241c4e)) (.sum 18 26 0x480e84c2e490d9241e491004828490d04c26191c8942c210f8c40c6101924322f05a4460281912466311b0d86e911c43c204109124423b088444e))))) (.sum 16 18 0x303a6436641e34401472343e240c2c102c144406343214163466846c1424344234221c4e))
  (((((L&F&c2)&(j&c3)&b2&d9)&(h3&e2&a9)&(h&p)&e7&I)&((A&G&q)&(x&r)&b8&a8)&((t&c0)&D&a7)&(n&b3)&E&d8)&(((C&M&d2)&(U&v)&c7&f5)&(e1&d0&e8)&(x1&j9)&k0&s8)&((m7&ubc&ubT)&(ubk&ucI)&aL&ubZ)&((aR&aO)&aN&plusintA)&(plusnfee&aM)&aP&aQ)
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem aD {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rC exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(h3:0<=1-z)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=a+d-o+R-g+2*g₁)(D:0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(c6:0<=w+rA)(U:0<=1-rC)(v:0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(e8:0<= -H\/0<= -1+H)(x1:0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aR:0<=(0)-(R-T)\/0<=(R-T)-(8))(aO:0<=exc)(aN:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aP:0<=rJ/\0<=1-rJ)(aQ:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 exact IntSum67.sumFalse
  (ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69.Ycs k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rC exc rJ fee)
  (open ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69 in (Ys (YG (YR Xth (YX (YW XiZ (YT Xur Xm0)) (YM XG9 (YQ Xfb Xq6)))) (Yy XMu (YB (YF (Yw Xx8 (Yd (Yc Xa (Ya (Yb (Ya (Yb (Ya XS Xp) Xt) Xal) Xb) Xar)))) (Yi (Yd (Yc Xa (Ya (Yb (Ya (Yb (Ya XS X0) XB) XE) Xv) XcL))) Xyf)) (Yj (Yl Xpa Xo9) (Yh Xo6 Xo4))))) (YA (Yk (Yo (Yf Xq4 (Ym XtR Xk9)) (Yz (Yt Xo2 Xyp) (Yv XeT (Yd (Yc Xa (Ya (Yb (Ya XR XG) Xg) Xm)))))) (Yr (Yx (Yg Xke (Yd (Ye (Yc Xa (Yb (Ya (Yb Xy Xo) Xb) Xm)) (Yc Xa (Ya (Yb Xo Xb) Xm))))) (Yn Xk3 XxN)) (Yq (Yp Xf1 XyD) (Yu XoH Xcw)))) (YU (YL (YE XoO (YK (Yd (Yc Xa (Yb (Ya Xo Xb) Xm))) XqZ)) (YN (YP X3 XmV) (YS (Yd (Yc Xa (Ya (Yb Xn Xi) Xj))) Xq3))) (Y3 (YZ (YV XqY XcD) (Y2 (Yd (Ye Xev (Ye Xhn (Ye Xos (Ye Xcq (Yc Xa (Yb Xf Xr))))))) XoD)) (Y6 (Y5 Xba Xmy) (Y8 XEh (Yd (Yah (Ya (Ya XnL XcS) (.mulL 8 Xn)) Xa)))))))))
  (.step 19 (.step 38 Zi (.step 31 (.step 51 Zj (.step 44 (.sum 17 21 0x641a601f19060d04cc4363612091d0c884c04c1e0605048181c8406321a0905178bc6468823730160c8403452) (.step 29 (.step 37 (.sum 15 20 0x183460f8e1c341c18302098e1b0c2418e85030c251412480c70d060a0c6038d111b8e231c20) (.step 56 (.step 36 (.sum 19 24 0x2e834500f8221c17418108880d0c8ba0514436068e81510a90240603a0c81810129320b00c1212868251a0c237078702e0b0111184a1002c52) (.step 54 (.sum 17 21 0x1503e3200070c8c04d543632120d1d12885a04840260c0e8c81864064a1a4105128d0606cc237101c128404c52) (.step 53 (.step 46 (.sum 16 22 0x441a703e441824000c3220267436242414743442804c103a240e24063434405c3468406a846e141e24201c52) (.step 46 Zk (.step 46 (.sum 15 21 0x141a307c70e0a0c0c00104c70d86120c74381830392031c5a38684170e34106a88dc3078e231420) (.sum 18 23 0xe41ac00f8cc023906064323609b043637090647449109404c300e89412490d06414301712468021a8c86cc11b8a070490809452)))) (.step 53 (.sum 17 22 0x2a07c443842220f0caa86c34741204151094090703a320610129286884144a34681ab08dc8070c02c1111928402c52) (.step 53 (.sum 17 21 0x441a601f11060704cc4361e12091d01810644220261103028246434120a191a110d4086c8237081c0c8403452) (.step 53 (.sum 12 2 0x86a86c) (.sum 17 21 0x641aa81f1906038646026aa1b1909068e894421024201306074640c3203250d08828906ac237101c128404c52))))))) (.sum 16 26 0xc1a503e242e34380c180c006444143240265436442414742404203a1c0c304a14120c0e34348462a066346850708473341e3446))) (.sum 18 27 0x7c1a480f8c42e490e1241c1f0605400491105c322e0984c10490d8bc24191d0c4042c0e8740c1b048540e090192434c11896066491a30473490792446)))) (.step 39 (.step 30 (.sum 18 22 0x33068c03e310e0c41c33060c03c02098643003090247449108440c0504a0406190d01414301386468411b8141e150809452) (.sum 17 23 0x33069807d8438620e33061807808260612091d0c884440c0a092101988b464340a0a30138c8d1046e0a0f31118a8403452)) (.step 36 Zl (.step 50 Zm Zn))))) (.step 38 Zi (.step 31 (.step 51 Zj (.step 56 (.step 29 (.step 50 (.step 36 (.step 43 Zo (.sum 17 23 0x1f068907c4c380e011f060304c7c0a261b0709038e9404808260d031a82c6406182b13168986848642634311b840e04c46)) (.sum 17 21 0x903e4a1c07008380018264a1b0709068e9c048502619031880c945a4a1a2105120c89468c237081c0c8449446)) (.step 37 (.sum 15 22 0x120d303e485cd0e320e2418104cd0d86121474380890318254406686891898323468c8dc91cd2113446) (.step 43 Zo (.step 36 (.sum 17 24 0x3e0d120f898701c023e0c21110304c7c0a261b0709038e9d0481a0610129a82c6406182b0316898684c686237081c0988c4c20) (.step 40 (.step 53 (.step 44 (.sum 14 5 0x24022098c2461aa058) (.step 54 (.sum 17 23 0x240f8985c9438560009111286c3474c824190302094c406422d250d1682890644a34121a890d9846e043819088c0b09446) (.step 46 (.step 42 (.sum 16 20 0x4c1a603e4c188c00643614743442604c240e440620543434685c3468686a846e341e0c2268581c52) (.sum 15 19 0x60f8e1c2400386c31d1824140e480c8150e2d1c3420b871a0835446e28444160e231c20)) (.step 46 Zk (.step 46 (.sum 17 24 0x2e0d240f8985c94382e0c45000488894361a3a0c120e818104a2a073101908b49434302e2419128d0a86ac237021c180b09446) Zp))))) (.step 53 (.sum 17 24 0x481f130b92870841c52220c099286c34241a3a0701220901c0c082513039880c60564a1a1d05120c894688435611b850e09446) (.step 53 (.sum 12 2 0x85086a) (.step 53 (.step 46 (.sum 16 22 0x703e84000c32202674362424147464043442e048804c103a240c240634348414805c3468806a846e34201c52) (.step 46 (.sum 16 21 0x703e240224000c3220267436242414743442e048804c103a240c240634348414805c3468846e34201c52) (.step 46 (.sum 17 24 0x481f130b92870ac0012220c099286c34241a3a1f0132090c40c08253101908b494345a0a1817120c894685435611b810e09446) Zp))) (.sum 16 24 0xc1a303e0c2e34380c182444082634360c2414743048240c104a4406245a343424141064306a846e0870242234462420))))) (.sum 16 24 0xc1a303e0c2e34380c182444082634360c2414743048240c104a4050245a3434241410643468846e0870242234462420)))))) (.sum 19 27 0x43069681f11c2e5a870b5070860c2d4441a864460996a1b11c241e8e8650b0d01d1e40c1080cb50d08a0a78462360ccb51a08c38784733883c450896a2311420)) (.step 50 (.sum 17 23 0x5068285c6438320e05060c88810260e080509048e8642c22062101868690462303218198c8d0607082399108838506446) (.sum 18 26 0x1b068c03e150b8c438310706c1807000c44414098c436150904474490b06c0c070390406310d0641481188c06430198c4683c1c2047321088c446)))) (.step 39 (.step 30 (.step 51 (.sum 16 19 0x441a303e3438341c4418403c24300c746442140ca4061c34484e08661c68446e0c1e14203452) Zq) (.step 51 (.sum 15 20 0x8834c0fba1c341c883100f063a24422818901a22d1c34909c2198e34446e183d1118a101452) Zq)) (.step 36 Zl (.step 50 Zm Zn))))))
  (((((L&F&c2)&(j&c3)&b2&d9)&(h3&a9&h)&(p&e7)&I&A)&((G&q&x)&(r&b8)&a8&t)&((c1&c0)&D&b1)&(a7&n)&b3&E)&(((d8&a3&C)&(M&c6)&U&v)&((c7&e1)&d0&p4)&(e8&x1)&j9&k0)&((s8&m7&ubc)&(ubT&ucI)&aL&ubZ)&((aR&aO)&aN&plusintA)&(plusnfee&aM)&aP&aQ)
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem aF {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rC exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=a+d-o+R-g+2*g₁)(D:0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(d2:0<=1-rA)(c6:0<=w+rA)(U:0<=1-rC)(v:0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(e8:0<= -H\/0<= -1+H)(x1:0<= -4-k+2*o+2*R+2*rA\/0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aR:0<=(0)-(R-T)\/0<=(R-T)-(8))(aO:0<=exc)(aN:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aP:0<=rJ/\0<=1-rJ)(aQ:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 rcases x1 with x1|x1;exact aC L F c2 j c3 b2 d9 h3 e2 a9 h p e7 I A G q x r b8 a8 t c0 D a7 n b3 E d8 C M d2 U v c7 f5 e1 d0 e8 x1 j9 k0 s8 m7 ubc ubT ubk ucI aL ubZ aR aO aN plusintA plusnfee aM aP aQ;exact aD L F c2 j c3 b2 d9 h3 a9 h p e7 I A G q x r b8 a8 t c1 c0 D b1 a7 n b3 E d8 a3 C M c6 U v c7 e1 d0 p4 e8 x1 j9 k0 s8 m7 ubc ubT ucI aL ubZ aR aO aN plusintA plusnfee aM aP aQ
set_option maxHeartbeats 14000000 in
private theorem aG {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rC exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=a+d-o+R-g+2*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(d2:0<=1-rA)(c6:0<=w+rA)(U:0<=1-rC)(v:0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(e8:0<= -H\/0<= -1+H)(x1:0<= -4-k+2*o+2*R+2*rA\/0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aR:0<=(0)-(R-T)\/0<=(R-T)-(8))(aN:0<=exc)(aO:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aP:0<=rJ/\0<=1-rJ)(aQ:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 rcases D with D|D;linarith only[D,E,a9,aQ,d9,h,j,m7,n,aN,plusnfee,q,r,t,v,x];exact aF L F c2 j c3 b2 d9 h3 e2 a9 h p e7 I A G q x r b8 a8 t c1 c0 D b1 a7 n b3 E d8 a3 C M d2 c6 U v c7 f5 e1 d0 p4 e8 x1 j9 k0 s8 m7 ubc ubT ubk ucI aL ubZ aR aN aO plusintA plusnfee aM aP aQ
set_option maxHeartbeats 14000000 in
private theorem aH {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=a+d-o+R-g+2*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(d2:0<=1-rA)(c6:0<=w+rA)(W:0<=1-rB)(U:0<=1-rC)(v:0<=w+yr+rB\/0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(e8:0<= -H\/0<= -1+H)(x1:0<= -4-k+2*o+2*R+2*rA\/0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(j6:0<= -2-k+xr-rB\/0<=k-xr+rB)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aS:0<=(0)-(R-T)\/0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67)\/0<=(R-T-rem67)-(16))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aO:0<=exc)(aQ:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aP:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(plusrlo:0<=rem67)(aR:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 rcases v with v|v;exact aB L F c2 j c3 b2 d9 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c1 c0 D b1 a7 n b3 E a3 C M d2 c6 W v c7 f5 d0 p4 x1 j9 k0 j6 s8 ubT ucI aL ubZ aS uch ubp aN aO plusnfee aM aP plusrhi plusrlo aR;exact aG L F c2 j c3 b2 d9 h3 e2 a9 h p e7 I A G q x r b8 a8 t c1 c0 D b1 a7 n b3 E d8 a3 C M d2 c6 U v c7 f5 e1 d0 p4 e8 x1 j9 k0 s8 m7 ubc ubT ubk ucI aL ubZ aS aO aQ plusintA plusnfee aM aP aR
set_option maxHeartbeats 14000000 in
private theorem aI {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(a0:0<=z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c0:0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(C:0<=yr-uu)(M:0<=1+w)(d2:0<=1-rA)(W:0<=1-rB)(U:0<=1-rC)(v:0<=w+yr+rB\/0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(e8:0<= -H\/0<= -1+H)(x1:0<= -4-k+2*o+2*R+2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aS:0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aP:0<=exc)(aO:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aQ:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(aR:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 exact IntSum67.sumFalse
  (ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69.Ycy k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC rem67 exc rJ fee)
  (open ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69 in (Yo (YC (YW (Y7 (Y9 (Yad Xa0 (Yd (Yc Xa (Ya XkD XE)))) (Y0 Xux XC)) (Y1 (Y4 (Yd (Yc Xa (Yb Xr6 XK))) XaN) (YR Xm7 Xpe))) (YM (YX (YT XiZ X1) (YY Xur Xm0)) (YG (YQ XmU Xlk) (YD Xfb Xq6)))) (Yi (YH XMy (Yw (Yy Xo0 XoV) (YF XxG XoT))) (Yh (Yl (YB Xym XtP) (Yj Xpa Xo9)) (Yf (Ys Xo6 Xo4) (Ym Xq4 Xln))))) (YP (Yr (Yk (Yz (Yt Xo2 XeS) (Yv XeT XcJ)) (Yx (Yg (Yd (Ye (Yc Xa (Ya (Ya XR XG) Xm)) (Yc Xa (Ya (Yb (Ya XR XG) Xg) Xf)))) Xke) (Yn (Yd (Ye (Yc Xa (Yb (Ya (Yb Xy Xo) Xb) Xf)) (Yc Xa (Ya (Yb Xo Xb) Xf)))) Xk3))) (YA (Yq (Yp Xf1 (Yd (Yc Xa (Ya (Ya (Ya XeL X2) Xb8) Xam)))) (Yu XoH Xcw)) (YK (YE XoO (Yd (Yc Xa (Yb (Ya Xo Xb) Xf)))) (YL XqZ X3)))) (Y5 (YV (YS (YN Xxx XmV) (YU (Yd (Yc Xa (Ya (Yb XaA Xi) XU))) Xq3)) (Y2 (YZ (Yd (Yc Xa (Yb XnK Xah))) (Yd (Yc Xa (Yb Xa (Yb XnK Xj))))) (Y3 (Yd (Ye (Yc Xa (Yb Xa (Yb Xi XU))) (Yc Xa (Yb (Yb Xi XU) Xu)))) (Yd (Ye (Yc Xa (Yb XD (Ya Xc Xp))) (Yc Xa (Yb (Ya Xc Xp) XbG))))))) (Yab (Y8 (Y6 Xba (Yd (Ye Xev (Ye Xhn (Ye Xos (Ye Xcq (Yc Xa (Yb Xn Xr)))))))) (Yaa XoD XgB)) (Yae (Yac Xmy XoR) (Yaf (Yd (Yc Xa (Yb Xah Xj))) (Yd (Yah (Ya (Ya XnL XjM) (.mulL 8 XaA)) Xa)))))))))
  (.step 60 (.step 36 (.step 22 (.sum 19 22 0xd21f024402c8882e0b056051a43817854211f842211040c2882c81018c21b0ac5e188d0611c2023b010781084858120821304452) (.step 25 (.sum 17 22 0x1087cf0321a0103100e888302c3a05210e068542c7e2a0615069480c7c36222f1b1a0f8e14476203c1f090a8507048) (.step 51 (.sum 17 21 0x843e1a0103100e888302c3a05210e068542c7e2a0615069480c7c36222f1e198d8d07c70a23b101e0a8507048) (.sum 19 25 0x4843e500643110182220e82c10815210e076151447e33808511094206504067886c2117942323c066208d0f11c3c23b06078508f6c90a180240a452)))) (.step 25 (.sum 17 17 0xc032321d0505048fc440c120b21018c8b43436120c191c208ec08781214070b8c0906426) (.step 30 (.step 22 (.step 39 Zr (.step 37 (.sum 17 23 0x25079587c4c3a4a0e0d0d06058640a561c0d0a838fc6408b82510138c078340c520d13168986c4c70623b081e090904c26) (.step 40 (.step 58 (.sum 16 22 0xac3e4c3a34003434302cac38342a1c7ed04a404e603c340c60504c5a4c3684184c703074c476207848484c26) (.step 57 (.step 51 Zs (.sum 17 25 0x9c1eaa1f120c928749c1c0a00190d0c059543832150d1f86094e04e601e1503180a014104a2d250d920cc94702439611d850f09048)) (.step 57 (.sum 16 21 0xac3e4c3a3434302cac38342a1c7ed04a404e603c605034104c5a4c3684184c703072c476207848484c26) (.step 57 (.sum 12 2 0x850872) (.step 57 (.sum 12 2 0x872874) (.sum 17 22 0x983cf43e4a1d130706868482c7a1c130a868fc404a2027180f0c81834164a2d250d8a8309072c23b081e120909426)))))) (.sum 15 19 0x3078e1f1c3a183820b0e1c0c2a18fc4128a062050282c7168e1b141838e111d8c241c26)))) (.step 51 (.step 37 (.step 43 (.step 39 (.sum 14 5 0xc14812a04e304941a) Zt) (.sum 17 23 0x1f078987c4c3a0e011f07030587c0a261c070a838fd504a1a0635068c80c3056262d130d880cc4c70623b081e090900c26)) Zs) (.step 38 (.sum 15 22 0x120f343e4064d0eb211241c1058d0e0615147e380890318264406686c91918333470c8ec91ed2143048) (.step 37 (.step 43 (.step 39 (.sum 14 5 0xc14812a04e304941a) Zt) (.sum 17 24 0x3e0f130f898741c020a111f071088c182c3e05130e038541c7ee8250d0307098d41a32030c158986c4c70623b081e090904c26)) (.step 40 (.step 42 (.step 43 (.sum 15 17 0x1c3e387470e063f304a2818901882b1c5a386c906122f1c7088ec90a0c241c26) (.step 44 (.sum 17 24 0x4a1f120c928743c024211291190058943842150d1fa20941c0c082613041880c60564a1b1d06120cc9470c23b0a1e280b09048) (.step 39 Zr (.step 48 (.step 46 (.sum 16 23 0x4c1e643e343a4c1c8c001c346438147e604e303c205024102054345a3436685c68603470847634240c2868583048) (.step 46 Zu (.step 46 (.sum 18 24 0x33079243e240c9243a330720c00111192438191f8fc0c081308c10610183054411692436301715060481992470c11d81078601612048) Zv))) (.step 48 (.step 58 (.sum 16 24 0x3c3e40321c3a44001434102c3c38142a0c7e3404404e203c140c20501c5a1c364418f06008661c704074447618481426) (.step 57 (.step 46 (.sum 16 23 0x4c1e643e343a4c1c8c001c346438147e604e303c205024102054345a3436685c34706872847634240c2868583048) (.step 46 Zu (.step 46 (.sum 15 21 0x141e387c40c8e1d141c680070e063f140c28209018e2d1c3620b84180c331c7040e511d902c1848) Zv))) (.step 57 (.sum 16 21 0xac3e4c3a44463434ac381c7e504a603c340c204c60502c5a4c3644184c70c072c4764078c05848484c26) (.step 57 (.sum 12 2 0x850872) (.step 57 (.sum 12 2 0x872874) (.sum 16 22 0x241e4c3e4c3a241c140044464c381c7e340c204c64062c5a4c3648722074c47610781c243428305848483426)))))) (.sum 12 2 0x854860)))))) (.sum 16 24 0x343e0832343a24220c002446082c34380c2a147e504a1c0c0c1044063054145a34361066347084760878242830482426)) (.sum 16 24 0xc1e343e0832343a24220c1c2446082c34380c2a147e304a240c4050145a343624181066347084760878242830482426)))))) (.sum 18 24 0x190f8c43a31088c446150d0a40a190e0447e110212442280f0840c210689436191782468311c20476061e0c424310a01c2e301209452)))) (.step 22 (.sum 16 18 0x643e3440282c0c0a64382c2a147e240c24164406343614180c5e34683470847630783426) (.step 25 (.step 54 (.sum 19 23 0x790f8f01919c02178003d1004c160e40a3c870270a82a3f0843014818510187a1b06418508c8351a0c0360f4703c0f1011ec7a120a428) Zw) (.step 51 (.step 54 (.sum 19 22 0xf21f19c02178003d1004c160e40a3c870270a82a3f0843014818510187a1b06418508c83c1986a341806c1e8e0781e2023d8a428) Zw) (.step 42 (.step 48 (.sum 21 23 0x4810f86806448402482200ce0b0908152043819e150c11f8148605c44230206301018300a8904361a430240198188d090470c023b2401e11c8502e452) (.step 48 (.sum 17 22 0x1e87c783212001f1008058f43822150b1f828601c041a0609041480c7c36260c5c180f0cc3c683e38511d8f0f05428) (.sum 12 2 0x854860))) (.step 55 (.sum 17 23 0x490f9206494402416490e09854347e260211108c818141a6203250d948c8d0662a34101b928e0e476483c291ed08502452) (.sum 20 25 0x9943e31c024cc401682c31c0a9943816c2a19c7e0dc30284423340c664060c8544cc361c4642806611c6a2486e4cc70b04764c8781c47b11c7c4742814452)))))))
  ((((((L&F)&c2&j)&(c3&b2)&d9&a0)&((h3&e2)&a9&h)&(p&e7)&I&A)&(((c8&G)&q&x)&(r&b8)&a8&t)&((c0&D)&a7&n)&(b3&E)&d8&C)&((((M&d2)&W&U)&(v&c7)&e1&d0)&((e8&x1)&j9&k0)&(s8&m7)&ubc&ubT)&(((ubk&ucI)&aL&ubZ)&(aS&uch)&ubp&aN)&((aP&aO)&plusintA&plusnfee)&(aM&aQ)&plusrhi&aR)
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem aJ {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(h3:0<=1-z)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c0:0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(C:0<=yr-uu)(M:0<=1+w)(d2:0<=1-rA)(W:0<=1-rB)(U:0<=1-rC)(v:0<=w+yr+rB\/0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(e8:0<= -H\/0<= -1+H)(x1:0<= -4-k+2*o+2*R+2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(uch:0<=(R-T-rem67)-(16))(aO:0<=exc)(aN:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aP:0<=rJ/\0<=1-rJ)(plusrlo:0<=rem67)(aQ:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 exact IntSum67.sumFalse
  (ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69.Ycy k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC rem67 exc rJ fee)
  (open ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69 in (Ys (YG (YR Xth (YX (YW XiZ (YT Xur Xm0)) (YM XG9 (YQ Xfb Xq6)))) (Yy XMu (YB (YF (Yw Xym XtP) (Yi Xpa Xo9)) (Yj (Yl Xo6 Xo4) (Yh Xq4 Xln))))) (YA (Yk (Yo (Yf Xo2 (Ym XeS XeT)) (Yz (Yt XcJ (Yd (Ye (Yc Xa (Ya (Ya XR XG) Xm)) (Yc Xa (Ya (Yb (Ya XR XG) Xg) Xf))))) (Yv Xke Xee))) (Yr (Yx (Yg (Yd (Ye (Yc Xa (Yb (Ya (Yb Xy Xo) Xb) Xf)) (Yc Xa (Ya (Yb Xo Xb) Xf)))) Xk3) (Yn Xf1 (Yd (Yc Xa (Ya (Ya (Ya XeL X2) Xb8) Xam))))) (Yq (Yp XoH Xcw) (Yu XoO (Yd (Yc Xa (Yb (Ya Xo Xb) Xf))))))) (YU (YL (YE XqZ (YK X3 Xxx)) (YN (YP XmV (Yd (Yc Xa (Ya (Yb XaA Xi) XU)))) (YS Xq3 (Yd (Yc Xa (Yb (Yb XnK Xj) Xem)))))) (Y3 (YZ (YV Xba (Yd (Ye Xev (Ye Xhn (Ye Xos (Ye Xcq (Yc Xa (Yb Xn Xr)))))))) (Y2 XoD XgB)) (Y6 (Y5 Xmy XoR) (Y8 XaO (Yd (Yah (Ya (Ya XnL XjM) (.mulL 8 XaA)) Xa)))))))))
  (.step 33 (.step 19 (.sum 18 22 0x310e0c43e160986c0a310c85c24111d0643c2103024162d0490406310c06c5a19190c466811b0647219078c04219080344e) (.step 55 (.step 22 (.sum 17 23 0x210e1e0583402061d1d0f8604c740a42190d09058e8540c2a0b29018f860445a36321f19a88d8406e36391f078a8447042) (.sum 20 25 0x484382802c0c43a3043e0e8260840a484320ec241447419c041443c2840c504063c4300845aa0460104643c4660606ea0471104723c41e32422300420a44e)) (.step 49 (.sum 18 25 0xf43837008f43e0e098e40a3d0c83c24151d0542a190f0a40c51018f4300316a84602418874643d198906ea11c4747219078d4223c108344e) (.step 22 (.sum 19 25 0x1e43878058af0087e001e43e1704c71028f2190bc24148e8410a8a206284063c8603105222301e062348c87919862361e06e888e2691c8a2111e042) (.sum 20 25 0x304382c02c084003043e0c826304320cc24104740642a13c040443c1840c0840e40406304301841480460300621446430466804711447222422300420244e))))) (.step 22 (.sum 17 16 0x8016190d058202474220609049080c64561a181919a08d8241e1211070a0c0844420) (.step 37 (.sum 17 16 0x321a0b04048e9004a220609049080c64561a181919a08d8241e1211070a0c0844420) (.step 27 (.step 19 (.step 38 (.step 42 (.sum 16 23 0x3c1a743834343c18242e40267432442414744408804a40361c0c0c0e3456343014143c5a3466846c805430423420) (.step 55 (.step 34 Zx (.step 53 (.sum 16 22 0xac384c343400342e3026ac3234241c74d044404a6036340c604c4c564c3084144c66306ac46c206e48424c20) (.step 52 (.step 44 (.sum 15 23 0x9069e1c1c3448305000a1710267864509063a404a406c8130a071c5638608160e33206888d83078c211420) (.step 44 Zy (.step 44 (.sum 15 21 0x141a387070d0a0c0c00104c70c86120c74381830392031c5638604160e33106888d83078c211420) (.sum 17 24 0x260d430e098683402260c190b8904d0c322612071d10094c03690261315898601414182c1319860d4c46c20370307890844420)))) (.step 52 Zz (.step 52 Zg (.step 52 (.sum 12 2 0x86886a) (.sum 17 22 0x9834f4384a1a13060685c48267a191309068e840442025180d8c81834124a2b250c0a8289068c236081b920849420))))))) (.sum 17 28 0x7a1c100b0c868641c0a0019100985c90267a192509048e844042a1e240d86818a04c120905038c86104609a321919980dd04719a3919078c0842c4e))) (.sum 16 20 0x1c1a343834341c1810260c0a3432142414740c08240c484c24123456343014143466846c30423420)) (.step 55 (.step 49 (.step 34 (.step 41 ZA (.sum 17 23 0x1f06898704c340e011f060304c7c0a26190709038e950441a0635058c80c3052262b130c080c44c666236081b890840c20)) (.sum 17 21 0x94384a1a07008380018264a190709068e9c044502519031880c94564a182105120c49466c236081b8c8449042)) (.step 36 (.sum 15 22 0x120d34384058d0d320e2418104cd0c86121474380890318244406686091818313466c8d891c52113042) (.step 41 ZA (.step 42 (.step 46 (.sum 14 5 0x24022098c246172054) (.step 46 (.sum 16 24 0x4c38302c4c341402444040264c3244241c742048340e640630522c564c304414b05c08624c66c46c106ea05448424420) (.sum 19 24 0x38346d0e0da1a17c0203830c1100bc1301c0a368645f0904a3a1240c30090910189029034563686024170da334846c180dce8150d8211b420))) (.step 35 (.step 38 (.step 34 Zx (.step 44 (.step 40 (.step 52 (.sum 15 23 0xd069e1c1c3468315000a173c3218e9012901b204c408c50390281c5638610160e33406888d8707a02a1842) (.step 52 Zz (.step 52 Zg (.step 52 (.sum 15 23 0xf0e0e1a4400285c4099e19142418e8d013822404a406c50310261c563861105202c1c6680d111b0c211c20) ZB)))) (.sum 16 23 0x343834340c002440082634320c24147440441c0c10480c0e440630502456343008583466846c086e242230423420)) (.step 44 Zy (.step 44 (.step 52 (.sum 17 24 0x2e0d250e0905894342e0c45000488094321a3a0c110e81810482a073101908ac9430302c2418928cca868c236021b980a89042) (.step 52 Zz (.step 52 Zg (.step 52 (.sum 17 24 0x4a1c120b12868ac0012200c099286434241a3a1f0132088c40c08243101908ac94305a0a1816120c494665434611b010dc9042) ZB)))) (.sum 17 22 0x12870482c4a1a07000488094321a3a64110381810486203211592860b414242c2418928cd846c04372b08830a89042))))) (.sum 17 22 0x583494384a1a2107058303c0042200b0292864347432063013028ac94301a0a2519b08d8206e32111815120849420)) (.sum 16 20 0x4c384c34340044404c321c74340c2048e04664062c564c3044144c66c46c106e4c1e342230544842)))))) (.sum 19 28 0x4e870500b0f21a1e41c3c880130b858130440a4e8642d090523a0940432878240d8a206164063c8601116a8230174643c8cc601ba8238974723c83c71088f0210cc4e))) (.sum 19 25 0x1402c3c8687907012001e4401285c291d0a2021943c2406c4903016090240e0880c3d0c282300b4643c8cd411c45a391e41e2a8441f0a0f0210cc4e)))))
  (((((L&F&c2)&(j&c3)&b2&d9)&(h3&a9&h)&(p&e7)&I&A)&((G&q&x)&(r&b8)&a8&t)&((c0&D)&a7&n)&(b3&E)&d8&C)&(((M&d2&W)&(U&v)&c7&f5)&((e1&d0)&e8&x1)&(j9&k0)&s8&m7)&((ubc&ubT&ubk)&(ucI&aL)&ubZ&uch)&((aO&aN)&plusintA&plusnfee)&(aM&aP)&plusrlo&aQ)
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem ab {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(a0:0<=z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c0:0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(C:0<=yr-uu)(M:0<=1+w)(d2:0<=1-rA)(W:0<=1-rB)(U:0<=1-rC)(v:0<=w+yr+rB\/0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(e8:0<= -H\/0<= -1+H)(x1:0<= -4-k+2*o+2*R+2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aS:0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67)\/0<=(R-T-rem67)-(16))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aP:0<=exc)(aO:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aQ:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(plusrlo:0<=rem67)(aR:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 rcases uch with uch|uch;exact aI L F c2 j c3 b2 d9 a0 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c0 D a7 n b3 E d8 C M d2 W U v c7 e1 d0 e8 x1 j9 k0 s8 m7 ubc ubT ubk ucI aL ubZ aS uch ubp aN aP aO plusintA plusnfee aM aQ plusrhi aR;exact aJ L F c2 j c3 b2 d9 h3 a9 h p e7 I A G q x r b8 a8 t c0 D a7 n b3 E d8 C M d2 W U v c7 f5 e1 d0 e8 x1 j9 k0 s8 m7 ubc ubT ubk ucI aL ubZ uch aP aO plusintA plusnfee aM aQ plusrlo aR
set_option maxHeartbeats 14000000 in
private theorem ai {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(a0:0<=z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c0:0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(C:0<=yr-uu)(M:0<=1+w)(d2:0<=1-rA)(W:0<=1-rB)(U:0<=1-rC)(v:0<=w+yr+rB\/0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(e8:0<= -H\/0<= -1+H)(x1:0<= -4-k+2*o+2*R+2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aS:0<=(0)-(R-T)\/0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67)\/0<=(R-T-rem67)-(16))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aO:0<=exc)(aP:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aR:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(plusrlo:0<=rem67)(aQ:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 rcases aS with aS|aS;linarith only[C,M,b3,aQ,c8,d2,d9,e2,h,j,n,aS,aO,plusnfee,q,x,x1];exact ab L F c2 j c3 b2 d9 a0 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c0 D a7 n b3 E d8 C M d2 W U v c7 f5 e1 d0 e8 x1 j9 k0 s8 m7 ubc ubT ubk ucI aL ubZ aS uch ubp aN aO aP plusintA plusnfee aM aR plusrhi plusrlo aQ
set_option maxHeartbeats 14000000 in
private theorem aj {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(a0:0<=z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c0:0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(d2:0<=1-rA)(W:0<=1-rB)(U:0<=1-rC)(v:0<=w+yr+rB\/0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(e8:0<= -H\/0<= -1+H)(x1:0<= -4-k+2*o+2*R+2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aS:0<=(0)-(R-T)\/0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67)\/0<=(R-T-rem67)-(16))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aO:0<=exc)(aP:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aR:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(plusrlo:0<=rem67)(aQ:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 rcases C with C|C;exact ai L F c2 j c3 b2 d9 a0 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c0 D a7 n b3 E d8 C M d2 W U v c7 f5 e1 d0 e8 x1 j9 k0 s8 m7 ubc ubT ubk ucI aL ubZ aS uch ubp aN aO aP plusintA plusnfee aM aR plusrhi plusrlo aQ;linarith only[C,E,G,M,aQ,d2,d9,e2,h,j,n,p,aO,plusnfee,r,x,x1]
set_option maxHeartbeats 14000000 in
private theorem ak {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(c6:0<=w+rA)(W:0<=1-rB)(U:0<=1-rC)(v:0<=w+yr+rB\/0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(e8:0<= -H\/0<= -1+H)(x1:0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(aR:0<=(0)-(R-T)\/0<=(R-T)-(8))(aO:0<=exc)(aN:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aP:0<=rJ/\0<=1-rJ)(aQ:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 exact IntSum67.sumFalse
  (ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69.Ycv k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC exc rJ fee)
  (open ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69 in (Ym (YD (YR Xth (YY (YT (YW XiZ X1) XG3) XHg)) (YF (YO (YI (YC XuB Xbj) (YJ Xrb Xrf)) (Yy (YH Xo0 XoV) (Yw (Yd (Yc Xa (Yb (Ya (Ya XS XcN) XN) Xw))) XoT))) (Yj (YB (Yi Xx8 Xym) (Yl XtP Xyf)) (Ys (Yh Xpa Xo9) (Yf Xo6 Xo4))))) (YK (Yx (Yz XNi (Yk (Yv Xo2 Xyp) (Yg XeT XcJ))) (Yq (Yr (Yn (Yd (Ye (Yc Xa (Ya (Ya XR XG) Xm)) (Yc Xa (Ya (Yb (Ya XR XG) Xg) Xf)))) Xke) (Yp Xee (Yd (Ye (Yc Xa (Yb (Ya (Yb Xy Xo) Xb) Xf)) (Yc Xa (Ya (Yb Xo Xb) Xf)))))) (YA (Yu Xk3 XxN) (YE Xf1 XyD)))) (Y2 (YS (YP (YL XoH Xcw) (YN XoO (Yd (Yc Xa (Yb (Ya Xo Xb) Xf))))) (YV (YU XqZ X3) (YZ XmV (Yd (Yc Xa (Ya (Yb XU Xi) Xn)))))) (Y8 (Y5 (Y3 XqY XaO) (Y6 (Yd (Ye Xev (Ye Xhn (Ye Xos (Ye Xcq (Yc Xa (Yb Xj Xr))))))) XoD)) (Yab (Yaa XdC Xmy) (Yac XmM (Yd (Yah (Ya (Ya XnL Xgg) (.mulL 8 XU)) Xa)))))))))
  (.step 56 (.step 39 (.sum 14 7 0xc1c3008c1a302a04e5060870) (.step 48 (.sum 16 19 0x241cdc02241a442a4428147a34463410240e4406346ed870847414220c26f8601c2c24241c5a) (.step 42 (.step 59 ZC (.step 38 (.step 33 (.step 54 (.step 57 ZD (.step 40 (.step 46 (.step 43 (.sum 17 18 0x280054120a3d030b8888d40540a0618140281c4406282e0415820d8346e423a0d0883858245a) (.sum 15 16 0x20843048a1d0c7a20a85030a0a240618706158c361c6e88e830886161424)) (.sum 15 17 0x304228007111a1d0c7aa09d5078a0a140e480cc170e1c386c38dd11d083b9c24)) (.sum 16 17 0x304214001c44343a0c7a541e80501414140e24061c383416386c1c6e447410771c22))) ZE) (.step 43 (.step 40 (.step 46 (.sum 18 19 0x1c00030a8ac12030a0247a030b88446a81502c0c381401c0e21018b05c08158646e411d064220d0b0445a) (.sum 17 22 0x18084c43c621011000a8880c2a0614091e8285c144688270d0787828440e42032a170c870646e823a061dcc8480c5a)) (.sum 17 22 0x18084c43c621011000a8880c2a0614091e8285c14461a0f741407828440e4203190e1582c646e823a061dcc8440c5a)) ZF)) ZG)) (.step 33 (.step 50 (.sum 17 22 0xe838c0423a0d0b0007854c43a1e14091e8c88cc0540e0605050581c8406321c18190c8dc6070823a090888848345a) (.step 50 ZH (.step 47 ZI (.step 54 (.step 32 ZJ ZK) (.step 59 (.step 25 ZL (.step 38 ZM (.step 50 (.sum 15 21 0x141c308470f0a0d0c00185470e86140c7a381830392031c6238704190e37107088e83088c261424) (.sum 17 21 0xc0421e010f0007854c43a1e14091e8c88d004e202a0303098288406321c2905870c8646e823a081d8c848345a)))) ZQ))))) (.step 32 (.step 43 ZR ZS) ZT))))) (.step 42 (.step 59 ZC (.step 38 (.step 33 (.step 54 (.step 56 (.sum 17 19 0x18108b824643a123d090b8c88d00540a0a11039080c34384036191b880e104741211070b08848345a) (.step 56 (.sum 17 19 0x1810888005c12321d091e8485c6446802a05050881c34384036191b900e104741211070b08848345a) (.step 57 ZD (.step 56 (.sum 12 2 0x870872) (.sum 17 19 0x1810888005c12321d091e8485c6446802a05050881c84061a1c201b0c0e104741211070b08848345a))))) ZE) (.step 56 (.step 43 (.sum 21 22 0xdc0846e43c372100110a8b1824044280f23d0710b8b888d620541e2071e10186e870020562d2370f01c1e08e81e422072130470b0788482e45a) ZF) (.step 56 (.sum 20 22 0x2c0422c43c2c42017c0001c2a2341201c280c47a0b42e244468c05400c0c17c0e164382446e30070604740c422064260742c184241245a) (.step 43 (.step 56 (.step 57 (.sum 20 22 0x2c0422c43c2c42017c0001c2a2341201c280c47a0b42e244468c0541840c30406164382446e17872604740c422064260742c184241245a) (.sum 12 2 0x870872)) (.sum 21 22 0xdc0846e43c372100f10000885458c12022140791e83885c5c446b102a0f1038f080c374380102b1681c1e08e81e422072130470b0788482e45a)) ZF)))) ZG)) (.step 33 (.step 48 (.sum 17 21 0x641c602119068d854c43a3614091e8c88cc0541e0605050181c8406321c0905978cc646e823a30180c848345a) (.step 47 ZI (.step 59 (.step 56 (.step 39 ZU (.step 50 (.step 25 ZL ZW) (.step 50 ZH (.step 25 ZL ZW)))) (.step 56 (.sum 17 21 0x441c60211106878540c0a621d0f0a048f40c0832231015088181414321c09058c8dc8870823a081d8c848345a) (.step 39 ZU (.step 56 (.sum 17 20 0x60210f0007854c43a1e14091e8c88d004e202a1103028288406321c29058c8dc3870823a081d8c848345a) (.sum 19 21 0x1bc1ca80846f068c6150340aa8874630a0723d2a446340a8710302e0a38406030bca90e0720b2a070e08e83a1d952121545a))))) (.step 54 (.step 32 ZJ ZK) ZQ)))) (.step 32 (.step 43 ZR (.step 39 (.sum 19 21 0x541c3c084790f0f2100541a06080090a80e1a02428108f440138820611c144c80c3d0e0c02b0d468308dd011d0261618424) ZS)) ZT))))
  (((((L&F&c2)&(j&c3)&b2&d9)&((h3&e2)&a9&h)&(p&e7)&I&A)&(((c8&G)&q&x)&(r&b8)&a8&t)&((c1&c0)&D&b1)&(a7&n)&b3&E)&(((d8&a3&C)&(M&c6)&W&U)&((v&c7)&f5&e1)&(d0&p4)&e8&x1)&(((j9&k0)&s8&m7)&(ubc&ubT)&ucI&aL)&((aR&aO)&aN&plusintA)&(plusnfee&aM)&aP&aQ)
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem al {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(a0:0<=z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(c6:0<=w+rA)(W:0<=1-rB)(v:0<=w+yr+rB)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(x1:0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(j6:0<= -2-k+xr-rB\/0<=k-xr+rB)(s8:0<= -1-T-m\/0<=T+m)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aS:0<=(0)-(R-T)\/0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67)\/0<=(R-T-rem67)-(16))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aP:0<=exc)(aO:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aQ:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(plusrlo:0<=rem67)(aR:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 exact IntSum67.sumFalse
  (ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69.Ycv k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rem67 exc rJ fee)
  (open ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69 in (Yt (YC (YW (Y7 (Y9 (Yad Xa0 (Yd (Yc Xa (Ya XkD XE)))) (Y0 Xux XC)) (Y1 (Y4 (Yd (Yc Xa (Yb Xr6 XK))) XaN) (YR Xm7 Xpe))) (YM (YX (YT XiZ X1) (YY Xur Xm0)) (YG (YQ XmU Xlk) (YD Xfb Xq6)))) (Yi (YH XMy (Yw (Yy Xo0 XoV) (YF (Yd (Yc Xa (Yb (Ya (Yb XbJ XE) Xa2) Xw))) XoT))) (Yh (Yl (YB Xx8 Xym) (Yj XtP Xyf)) (Yf (Ys Xpa Xo9) (Ym Xo6 (Yo Xo4 Xq4)))))) (YS (Yp (Yg (Yv (Yz XtR Xk9) (Yk Xo2 Xyp)) (Yn (Yx XeT (Yd (Yc Xa (Ya (Ya XR XG) Xm)))) (Yr Xke Xee))) (YE (Yu (Yq Xk3 XxN) (YA XyD XoH)) (YL (YK Xcw (Yd (Ye (Yc Xa (Yb (Ya XcT XI) Xm)) (Yc Xa (Ya (Yb XF XI) Xm))))) (YP XoO (YN XqZ X3))))) (Y8 (Y2 (YV (YU Xxx XmV) (YZ (Yd (Yc Xa (Ya (Yb XU Xi) Xn))) Xq3)) (Y5 (Y3 XqY (Yd (Ye (Yc Xa (Yb Xa (Yb XnK Xf))) (Yc Xa (Yb (Yb XnK Xf) Xem))))) (Y6 (Yd (Ye (Yc Xa (Yb Xa (Yb Xi Xn))) (Yc Xa (Yb (Yb Xi Xn) Xu)))) (Yd (Ye (Yc Xa (Yb XD (Ya Xc Xp))) (Yc Xa (Yb (Ya Xc Xp) XbG))))))) (Yae (Yab (Yaa XaO (Yd (Ye Xev (Ye Xhn (Ye Xos (Ye Xcq (Yc Xa (Yb Xj Xr)))))))) (Yac XoD XdC)) (Yag (Yaf Xmy XmM) (Yai (Yd (Yc Xa (Yb Xah Xf))) (Yaj XcD (Yd (Yah (Ya (Ya XnL Xgg) (.mulL 8 XU)) Xa))))))))))
  (.step 39 (.step 26 (.sum 14 5 0x2034305204e304941a) (.step 54 (.step 34 (.sum 17 20 0x3a0f30110e8383414621e09210786064488027110301824641a0a0b21018c874e06c323a411e8c84c3456) (.step 41 (.sum 14 5 0xc14813a052304941a) (.step 33 (.step 42 (.sum 16 19 0x441e3044343e3422441c404224360c846448104e140ca4061c3a4854086c1c74447a1c263456) (.sum 17 20 0xa0f18110c87c64220a0e04108186c2484202711030982ca4061a1d1815068cc206c323a411e8385c6426)) (.sum 16 20 0x741ed044d43ed422741c704214843448204e7052240c0c120c164406343a106c3474847a34261c56)))) (.step 34 (.step 56 (.sum 18 23 0x441e18110a03411070644a0b0b0643c0b0a824841f012404e11030641a21018643a411a0606c601c06474a11fc4428191306426) (.step 62 (.sum 18 24 0x48110503419118644a0f0b0140a490f03c2a112101c0448138840c41018c43a051884466811a0c070311d0307c511fc842819130c426) (.step 55 (.step 53 (.step 46 ZX (.sum 18 24 0x2d07810442d0700c4629128343631028143c07212c04e0d031941a49018605c0b0e8c468121a8286e301c04c740c1f02c80050b8444c)) (.step 46 (.sum 18 26 0x150784044240d0541c250e0443c19210cc3025010c40808138c40c11069541648170b43a6118b0468481a8a06ec01c124741c1f4a4800f0b9244c) (.sum 20 26 0x4241e24044120344241c4044a04c2c0e4363840a2443c04c2a0c4840dc04e404e1840c7841a684061c05c2443a604682406a1406e6007024474144800a4282444c))) (.step 53 (.sum 16 18 0x203434460c1414842404404e240c241a44068468306a106e3474207c847f148224281c2e) (.sum 17 25 0x341e10221c0d06838644a0616090f0185424843602381388818441a4203110ea08d0606a1037191d040fb047f1241110a0285c644c))))) (.sum 16 21 0x241e60442034643e6422241c34460c2c0c2a14841c04604e240c4406343a8468306c3474847f24283426)))) (.step 45 (.sum 16 15 0x14843448604e240c4c164406505a4418a4623474847a14281c2e34261c56) (.step 54 (.step 34 (.step 42 (.step 41 (.step 44 (.step 40 (.sum 18 20 0x30081c00030b0bc14030a82484030c08448b8148340c48140141021018d058081506474411e864240d0b84456) (.sum 18 20 0x34110540017118d43c0b2102c3009120d42080140441615040a4061b0e8b4183e1b07c74511e87c24030b81456)) (.sum 16 20 0x904434003c46943c1c841c301448b04e94201c163410640670584c3a986c4c74c47a14284c260c56)) (.sum 16 19 0x241e9044241c4c46943c1c841430104e9052340c141664064c3a2418886c4c74c47a24284c26)) (.sum 17 19 0x50790088141c120a210f069080c30320619059880c443a0a0c2415160d89474c23d09090585c7426)) (.step 42 (.step 47 (.sum 19 17 0x14023688c050b00a15094840f8600d0307a0824406240b425061c8361b474908f4d01786e171b426) (.step 41 (.step 44 (.step 40 (.sum 18 18 0xd000bc14092100c3021122e0520d0312050050408406341602054191d1047a19090205e0d0b84456) (.sum 17 20 0x4822250f9284434001e230721038601448a0280705868206406261d1d06010d84c74623d1309028500c56)) (.sum 16 20 0x9044943e942234003c461c841c301448b04e1c163410640670584c3a086c4c74c47a14284c260c56)) (.step 33 (.sum 16 19 0x441e3044343e3422441c404224360c846448140ca4061c3a4854086c1c74447a0c2414263456) (.sum 15 19 0x1107b822743ee84510720210c8448910148a062406387421504361c7488f43090a131456)))) (.step 41 (.sum 15 17 0x1044287c508860a0c8440a45030a0b2406187461504361c7488f430906171426) (.step 33 (.sum 17 20 0xa0f18110c87c64220a0e04108186c2484102711030982ca4061a1d0d060c0a8206c323a411e8385c6426) (.sum 16 20 0x241e7044743e7422241c20421c84104e2052340c341664062c3a24184854186c4c74c47a142e4c26))))) (.step 34 (.step 55 (.step 62 (.step 26 ZY (.step 56 (.step 53 ZZ (.step 50 (.sum 21 25 0x9c0444601a0e10002088c5444a186162710f061854284840a22406103070820a04063c21d0f1060b70c9404683c0351101b0f08e81207ca023f9190a0a88980a456) (.step 50 (.sum 18 23 0x10044400d08400211285c2c410f05c2a11210ac0411120841041018c43a210628064301a8806c311d2047a081f06428211302456) (.sum 18 24 0x40111003421000844a170b1043c170a844842b0104448210410406310e88064811a0c06a201b08070311d0207ca11fc6428211302456)))) (.sum 17 23 0x28110380444461225070b04814a43c0e150921088188406321d0906018c504681037401c0c8e8207c1240110a048986426))) (.step 53 (.step 56 (.sum 20 23 0x1e0442bc020fc001e44a0bc2c1c40a1e43c0bc2a0a484104321440c284061e43a0c418504681e06a1a06c300701e4741e07c8047f144281e44c) (.step 57 (.step 46 ZX (.sum 18 21 0x74020d118444a1d0b0dc14090d8f40a1d0a8148409032d41a31018405c211a2e06a6c1b08070ac1c834744c1f01c2e)) Z0)) (.step 26 Z1 (.step 56 (.step 32 (.step 57 (.step 48 (.sum 16 25 0x1c1e50441c1c2400344a14382c2c543c2c2a14840c3244042040141a2410343a7860206a506c3474847a207c14241428344c) (.step 48 (.sum 19 26 0x320f310440e06865008320e1044a17870810b15a053143c408541d2109204054482e08039030aa1d5d0601c0d5201b0aa3a3847a380f8411303a1302c56) (.step 48 (.step 47 (.sum 17 22 0xc088a0343225170b0c8785c2a12422301108208406321d0906080c104685035181b080e04072323a511fd00bc644c) (.step 59 (.sum 15 21 0x184450697000e251c3c190890412031c3a18304182234286a30d841c08391c7470ed51fdc2f1c4c) (.step 59 (.sum 15 21 0x304450687119a1e0c84780890412031c3a18304182234286a30d841c08391c74e0ec61f2a3fd05e) (.step 59 Z2 (.step 59 Z3 (.step 50 (.sum 15 21 0x184450697000e251c3c190890412031c3a18304181c32446850d461b0838107230ed51fdc2f1c4c) (.step 50 (.sum 18 24 0x40111003421000844a170b1043c170a84484090c86c0411120841041018c43a310638064301a8806c301da047a101f06428211302456) Z4))))))) Z5))) (.step 42 (.step 48 Z6 (.step 48 (.sum 19 24 0x1e08849009022508c3824858810287a1e1242a0a908390201a2411040148183d0e82a0c14054900c00d199a0360f0721e8e8a11e9022601c56) (.step 48 (.sum 15 19 0x3001a250c8418647030608240638747060c2a106088d021b8c391c7430fb11fc640344c) (.step 60 (.sum 17 15 0x140d0380424002e07030c8a8906418282a1618060d98070303c611fc68502c56) Z7)))) (.sum 16 23 0x904428341c021c00242c943c242a1c841432340c64064c3a3c184854c468286a086c107020724c74487cd47f3428))) (.step 40 (.sum 20 25 0x641e24044460340641c184002444a0243811c2c2443c11c2a0c48434c04040405c05018410284062443a604682406a2c06c7007024474d047f164282444c) (.step 57 (.step 48 (.sum 18 24 0x13078c0441307084003112844381f0b0c43c1f0a844840b0c8f40420100605021040c43a6e180a06a481b0c474811e82424110a0c44c) (.step 48 (.sum 17 23 0x1811060684c020e001912888707c2c5a05190f0f854248442042010088186050321d0906360c0606ab036191d208f4644c) (.step 48 (.step 50 (.sum 17 22 0xc088a0344200191287858643c1e150921108208406321d0906080c0a8648234281a8c0d840702039191d288fe644c) (.step 50 (.sum 18 24 0x40111003421000844a170b1043c170a84484090c86c0411120841041018c43a310638064301a8806c311d2047a101f06428211302456) (.step 59 (.sum 17 22 0xc088a0344200191287858643c1e150921080a084104203190e880c020648234301a8c0d86072323a2a1da08fe644c) (.step 59 (.sum 17 22 0xc088a03432250f0b0c8783c2a12422b01080a084104203190e880c020648234301a8c0d86072323a201da08fe644c) (.step 59 Z2 (.step 59 Z3 Z4)))))) Z5))) (.step 48 Z6 (.step 48 (.sum 17 21 0x60443e0107000c89444383e1639028c8787c2a1242210210080440c321d09063c0c1606c3039191d208f4644c) (.step 48 (.sum 17 22 0xc0881c021e00191283858643c0e15092104864640c120821018c87464182030411a040dc6072323a411fc4900644c) (.step 60 (.sum 18 23 0xc0442e0d0ac023d038c43c092101c32191208406190e8b4184c1810468161a8606c7c1c00872191d04878181f2f47f510a03456) Z7))))))) (.step 57 (.sum 18 23 0xc1e30110783403070c44a0b0b0c43c0b0a844840b0ca104e210310406310e88418811a1906a081b20070341c8c474210a0c44c) Z0))))) (.step 62 (.step 26 ZY (.step 53 ZZ Z8)) (.step 53 (.sum 15 19 0x5008623144a28143210619140c480c30ea234186a10dc71d083e447f190450a0617144c) (.step 26 Z1 Z8)))) (.sum 17 24 0x220f78113c87c4c02f211110709800f4460616030a8a9082432702729032880cf43a820c411a0e0d8f474c23d411fd4850f426)))))
  ((((((L&F)&c2&j)&(c3&b2)&d9&a0)&((h3&e2)&a9&h)&(p&e7)&I&A)&(((c8&G)&q&x)&(r&b8)&a8&t)&((c1&c0)&D&b1)&(a7&n)&b3&E&d8)&((((a3&C)&M&c6)&(W&v)&c7&f5)&((d0&p4)&x1&j9)&(k0&j6)&s8&ubc&ubT)&(((ubk&ucI)&aL&ubZ)&(aS&uch)&ubp&aN)&((aP&aO)&plusintA&plusnfee)&(aM&aQ)&plusrhi&plusrlo&aR)
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem am {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rC exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(a0:0<=z)(h3:0<=1-z)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(c4:0<=l+2*a-o+4*R-2*g+2*yr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(c6:0<=w+rA)(U:0<=1-rC)(v:0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(e8:0<= -H\/0<= -1+H)(x1:0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aR:0<=(0)-(R-T)\/0<=(R-T)-(8))(aO:0<=exc)(aN:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aP:0<=rJ/\0<=1-rJ)(aQ:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 exact IntSum67.sumFalse
  (ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69.Ycs k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rC exc rJ fee)
  (open ProximityPrize.SubmissionBinaryLower.Ctx75CompanionNqEighthRootSecond69 in (Ym (YD (YR Xth (YY (YT (YW Xpe XiZ) XG3) XHg)) (YF (YO (YI (YC Xbj Xrb) (YJ Xrf Xo0)) (Yy (YH XoV (Yd (Yc Xa (Yb (Ya (Yb XbJ XE) Xa2) Xw)))) (Yw XoT Xx8))) (Yj (YB (Yi Xym XtP) (Yl Xyf Xpa)) (Ys (Yh (Yd (Yc Xa (Ya (Yb (Ya (Yb (Ya XQ Xbv) Xt) XbO) XJ) XcR))) Xo9) (Yf Xo6 Xo4))))) (YK (Yx (Yz XNi (Yk (Yv Xyp XeT) (Yg (Yd (Yc Xa (Ya (Yb (Ya XR XG) Xg) Xm))) Xke))) (Yq (Yr (Yn Xee (Yd (Ye (Yc Xa (Yb (Ya (Yb Xy Xo) Xb) Xm)) (Yc Xa (Ya (Yb Xo Xb) Xm))))) (Yp Xk3 XxN)) (YA (Yu Xf1 XyD) (YE XoH Xcw)))) (Y2 (YS (YP (YL XoO (Yd (Yc Xa (Yb (Ya Xo Xb) Xm)))) (YN XqZ X3)) (YV (YU Xxx XmV) (YZ (Yd (Yc Xa (Ya (Yb Xn Xi) Xj))) Xq3))) (Y8 (Y5 (Y3 XqY XcD) (Y6 (Yd (Ye Xev (Ye Xhn (Ye Xos (Ye Xcq (Yc Xa (Yb Xf Xr))))))) XoD)) (Yab (Yaa Xba Xmy) (Yac XEh (Yd (Yah (Ya (Ya XnL XcS) (.mulL 8 Xn)) Xa)))))))))
  (.step 24 (.sum 17 16 0x8018190f05824247a220609051080c645e1a1c191ba08e824201212070a8c8904422) (.step 40 (.sum 17 16 0x321e0b04848f50050220609051080c645e1a1c191ba08e824201212070a8c8904422) (.step 32 (.step 33 (.step 54 (.sum 16 21 0x341c6042341a20401432643a147a0c2c34446050240c0c14840634381416606c346e8474142434221c56) (.step 59 (.step 38 (.step 53 (.step 45 (.sum 16 17 0x6042643a147a34448050240c4406685a3438d4627466106a346e8474742424221c56) (.step 46 (.sum 17 23 0x130712084943c360113068d8504c0a4a1d1b09868f4640c2a0c31018c0b4945e4a1c201a928dd8474203b3817128901422) (.step 37 (.sum 19 20 0x3083848108c20d1840a248740d1e84a224e04a0c818a506062030185a12870141a84a37184740e0ec54170221104c56) Z9))) (.step 39 Zaa (.step 37 (.step 45 (.sum 16 17 0x6042643a147a3444204a6050240c4406685a3438d4627466346e8474742434221c56) Zab) (.step 46 (.step 45 (.sum 16 17 0x6042643a147a3444c04a6050240c4406685a34387416d462346e8474742434221c56) Zac) (.step 31 (.step 50 (.step 48 (.step 44 Zad (.sum 15 19 0x6108e1e2400387431e98251410480c8160e2f1c3820c04190e37447428484170e241c22)) (.step 48 Zae (.step 48 Zaf Zag))) (.step 50 (.step 42 (.step 57 (.sum 17 23 0x1c10900608400061a090a0e87424260a3d1901068888050081f09030480c3438420b7819020d4346e4039211d048441c56) (.step 44 (.step 56 Zah (.step 56 Zai (.step 56 (.sum 12 2 0x854870) (.step 56 (.sum 12 2 0x870872) Zaj)))) (.sum 16 24 0x30420830343c0c0024460c28343a0c26147a304a1c0c104e0c1044063058245e34382064346e84740876242434483422))) (.sum 16 20 0x48424c3c441e340044464c3a1c7a504a340c60540c5e4c3844164c6ec47410763424305c4c484c22)) (.sum 16 24 0x30420830343c241e0c0024460c28343a0c26147a504a1c0c0c104406145e34383064106a346e84740876242434482422))) Zak))))) Zal) (.sum 20 27 0x1641c3c042280303c43c3c41e1641a3c4460c04011c28064323c43a11c261447a16c042840c684063c43806416a04682406c3c46e1e076a0479364202e4243c44806422))) (.step 41 (.step 54 (.sum 16 19 0x441c3042343c341e441a404024320c7a6444140ca4061c384852086c1c6e44740c2014223456) (.sum 20 25 0x1a41c420420e0308443c8441e1a41a424460c04003c280643203c261647a0ac042c40c704064243824416384682a06c4246e7847438479324244244842422)) (.step 37 (.sum 19 20 0xa83888109121e2241e0a8341410016190847a2009441030560a2a40622870601487a331846e808e8210901e1518422) (.sum 19 20 0xa83888109121e2241e0a8341410016190847a1c09441030560a2a406228703d058c0291846e808e8210901e1518422)))) (.step 54 (.step 33 (.sum 17 19 0x1b07190846c1a3420330e828f43444982809030880c3438060b341b068dc847406100309058441c56) (.sum 18 21 0x1341c8c10a343c8d079341a4c100347a251113050190301c1431018843805058306c251b98474090800c2a1d0884c56)) (.step 59 (.step 53 (.step 37 (.step 39 (.sum 18 18 0x490f2441e191e8c40c481388418190518406250e12466381a9246ec11d02876190904c2a491204422) (.step 31 (.step 45 Zam (.step 48 (.sum 18 22 0x3b070643c3b0680c28210280c26091e86404b8128440c61060840610168645e0d0e068600c1a8646e411d01c2a191203422) (.step 48 (.sum 17 22 0x11838643c06012306818508c0a0613091eac094440c620c2101880b4645e1a1c1a18060d4646e823a070a8c8903422) (.step 48 (.sum 18 21 0xc41c490f0c41a070a01c26191e8ac0430129840c39061840649178943830180e06a491bb04740a1d84c2a491204422) (.sum 19 23 0x5b070321e07c022d834311181a0700c283581403098123d5a04a0c09cc506042030b05a068701c18030350646e208e8121d80e1506448))))) (.sum 20 26 0x1b0304e43c094029c44622434244282940a244261a47a204083604a4403e3440c4e04e34418274386c4684e06a8806c4e46e644743a8766c4791242413c2a4e448))) Z9) (.step 33 (.step 39 Zaa (.step 31 (.step 45 Zam (.step 37 Zab (.step 44 (.step 42 (.step 38 (.step 46 Zac (.step 50 (.step 48 Zad (.step 48 Zae (.step 48 Zaf Zag))) (.step 50 (.step 56 Zah (.step 56 Zai (.step 56 (.sum 12 2 0x854870) (.step 56 (.sum 17 23 0x1c10900608400061a090a0e87424260a3d1901068888050081f09030480c3438420b7819020d4346e4038211d048441c56) Zaj)))) (.sum 12 2 0x858864)))) Zal) (.sum 16 24 0xc1c30420830343c0c1a24460c28343a0c26147a304a240c104e4054245e34382416106a346e84740876242434482422)) (.sum 16 24 0x30420830343c241e0c0024460c28343a0c26147a504a1c0c0c1044063058145e3438106a346e84740876242434482422)))) Zak)) Zan)) (.step 53 (.sum 17 22 0x6060643c320f19118285014120a13091e8185c1404220621018687104683035181b0c8dc4076823c9109038546448) (.step 33 (.sum 17 26 0x283860423818190f0c83c141a1a00191185850643a1613091e89808140c1a0821018c87034168234181a8c0d8646e183b411e488486448) Zan)))))))
  (((((L&F&c2)&(j&c3)&b2&d9)&((a0&h3)&a9&h)&(p&e7)&I&A)&(((G&q)&x&r)&(b8&a8)&t&c1)&((c0&D)&b1&a7)&(c4&n)&b3&E)&(((d8&a3&C)&(c6&U)&v&c7)&((f5&e1)&d0&p4)&(e8&x1)&j9&k0)&(((s8&m7)&ubc&ubT)&(ubk&ucI)&aL&ubZ)&((aR&aO)&aN&plusintA)&(plusnfee&aM)&aP&aQ)
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem ao {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(a0:0<=z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(c4:0<=l+2*a-o+4*R-2*g+2*yr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(c6:0<=w+rA)(W:0<=1-rB)(U:0<=1-rC)(v:0<=w+yr+rB\/0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(e8:0<= -H\/0<= -1+H)(x1:0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(j6:0<= -2-k+xr-rB\/0<=k-xr+rB)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aS:0<=(0)-(R-T)\/0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67)\/0<=(R-T-rem67)-(16))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aP:0<=exc)(aO:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aQ:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(plusrlo:0<=rem67)(aR:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 rcases v with v|v;exact al L F c2 j c3 b2 d9 a0 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c1 c0 D b1 a7 n b3 E d8 a3 C M c6 W v c7 f5 d0 p4 x1 j9 k0 j6 s8 ubc ubT ubk ucI aL ubZ aS uch ubp aN aP aO plusintA plusnfee aM aQ plusrhi plusrlo aR;exact am L F c2 j c3 b2 d9 a0 h3 a9 h p e7 I A G q x r b8 a8 t c1 c0 D b1 a7 c4 n b3 E d8 a3 C c6 U v c7 f5 e1 d0 p4 e8 x1 j9 k0 s8 m7 ubc ubT ubk ucI aL ubZ aS aP aO plusintA plusnfee aM aQ aR
set_option maxHeartbeats 14000000 in
private theorem ap {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(a0:0<=z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(c4:0<=l+2*a-o+4*R-2*g+2*yr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(c6:0<=w+rA)(W:0<=1-rB)(U:0<=1-rC)(v:0<=w+yr+rB\/0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(e8:0<= -H\/0<= -1+H)(x1:0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(j6:0<= -2-k+xr-rB\/0<=k-xr+rB)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aS:0<=(0)-(R-T)\/0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67)\/0<=(R-T-rem67)-(16))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aP:0<=exc)(aO:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aQ:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(plusrlo:0<=rem67)(aR:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 rcases a8 with a8|a8;exact ak L F c2 j c3 b2 d9 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c1 c0 D b1 a7 n b3 E d8 a3 C M c6 W U v c7 f5 e1 d0 p4 e8 x1 j9 k0 s8 m7 ubc ubT ucI aL aS aP aO plusintA plusnfee aM aQ aR;exact ao L F c2 j c3 b2 d9 a0 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c1 c0 D b1 a7 c4 n b3 E d8 a3 C M c6 W U v c7 f5 e1 d0 p4 e8 x1 j9 k0 j6 s8 m7 ubc ubT ubk ucI aL ubZ aS uch ubp aN aP aO plusintA plusnfee aM aQ plusrhi plusrlo aR
set_option maxHeartbeats 14000000 in
private theorem aq {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(a0:0<=z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(c4:0<=l+2*a-o+4*R-2*g+2*yr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(d2:0<=1-rA)(c6:0<=w+rA)(W:0<=1-rB)(U:0<=1-rC)(v:0<=w+yr+rB\/0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(e8:0<= -H\/0<= -1+H)(x1:0<= -4-k+2*o+2*R+2*rA\/0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(j6:0<= -2-k+xr-rB\/0<=k-xr+rB)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aS:0<=(0)-(R-T)\/0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67)\/0<=(R-T-rem67)-(16))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aP:0<=exc)(aO:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aQ:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(plusrlo:0<=rem67)(aR:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 rcases x1 with x1|x1;exact aj L F c2 j c3 b2 d9 a0 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c0 D a7 n b3 E d8 C M d2 W U v c7 f5 e1 d0 e8 x1 j9 k0 s8 m7 ubc ubT ubk ucI aL ubZ aS uch ubp aN aP aO plusintA plusnfee aM aQ plusrhi plusrlo aR;exact ap L F c2 j c3 b2 d9 a0 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c1 c0 D b1 a7 c4 n b3 E d8 a3 C M c6 W U v c7 f5 e1 d0 p4 e8 x1 j9 k0 j6 s8 m7 ubc ubT ubk ucI aL ubZ aS uch ubp aN aP aO plusintA plusnfee aM aQ plusrhi plusrlo aR
set_option maxHeartbeats 14000000 in
private theorem av {k l a d o z i yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(a0:0<=z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=a+d-o+R-g+2*g₁\/0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(c4:0<=l+2*a-o+4*R-2*g+2*yr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(d2:0<=1-rA)(c6:0<=w+rA)(W:0<=1-rB)(U:0<=1-rC)(v:0<=w+yr+rB\/0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(e8:0<= -H\/0<= -1+H)(x1:0<= -4-k+2*o+2*R+2*rA\/0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(j6:0<= -2-k+xr-rB\/0<=k-xr+rB)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aS:0<=(0)-(R-T)\/0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67)\/0<=(R-T-rem67)-(16))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aP:0<=exc)(aO:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aQ:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(plusrlo:0<=rem67)(aR:2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee<0):False:=by
 rcases c0 with c0|c0;exact aH L F c2 j c3 b2 d9 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c1 c0 D b1 a7 n b3 E d8 a3 C M d2 c6 W U v c7 f5 e1 d0 p4 e8 x1 j9 k0 j6 s8 m7 ubc ubT ubk ucI aL ubZ aS uch ubp aN aP aO plusintA plusnfee aM aQ plusrhi plusrlo aR;exact aq L F c2 j c3 b2 d9 a0 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c1 c0 D b1 a7 c4 n b3 E d8 a3 C M d2 c6 W U v c7 f5 e1 d0 p4 e8 x1 j9 k0 j6 s8 m7 ubc ubT ubk ucI aL ubZ aS uch ubp aN aP aO plusintA plusnfee aM aQ plusrhi plusrlo aR
set_option maxHeartbeats 140000000 in
private theorem aK {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE Pay rem67 exc rJ fee:ℤ}
 (L:0<=i)(F:0<= -i+e)(c2:0<=1-e)(j:0<=H)(c3:0<=1-i-H)(b2:0<=a)(d9:0<=a-z)(a0:0<=z)(h3:0<=1-z)(e2:0<=m)(a9:0<=2*o+4*g-m)(h:0<=k+2*i-m)(p:0<= -2*d+o)(e7:0<=1+2*d-o)(I:0<=1-y)(A:0<= -a+2*o+i+y)(c8:0<=g)(G:0<=yy)(q:0<= -d+P)(x:0<=d+P)(r:0<=k+3*i+T)(b8:0<=1+4*T+π₀)(a8:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)(t:0<= -2*l+4*i+3*m)(c1:0<=2*a+2*i+4*R+m)(c0:0<=a+d-o+R-g+2*g₁\/0<=2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)(D:0<= -g\/0<=a+2*d-i+e-m+4*g₁)(b1:0<= -k+2*a+4*R-4*H+2*xr)(a7:0<=k-2*a-4*R+4*H-2*xr)(c4:0<=l+2*a-o+4*R-2*g+2*yr)(n:0<= -l-2*a+o-4*R+2*g-2*yr)(b3:0<=a-o+2*R-T-2*g+uu)(E:0<=a-o-yy+R-g+zz)(d8:0<=xr-yr\/0<=xr)(a3:0<= -xr\/0<= -yr)(C:0<=yr-uu\/0<=yr-zz)(M:0<=1+w)(d2:0<=1-rA)(c6:0<=w+rA)(W:0<=1-rB)(U:0<=1-rC)(v:0<=w+yr+rB\/0<=w+yr-zz+rC)(c7:0<= -1-d\/0<=d)(f5:0<= -d\/0<= -1+d)(e1:0<= -2-yy+g-rC\/0<=yy-g+rC)(d0:0<= -g\/0<= -1+g)(p4:0<= -1-w\/0<=w)(e8:0<= -H\/0<= -1+H)(x1:0<= -4-k+2*o+2*R+2*rA\/0<=k-2*o-2*R-2*rA)(j9:0<=2*d-o\/0<= -1-2*d+o)(k0:0<= -2-k\/0<=k)(j6:0<= -2-k+xr-rB\/0<=k-xr+rB)(s8:0<= -1-T-m\/0<=T+m)(m7:0<=yy+g-rC\/0<= -2-yy-g+rC)(ubc:0<=a+e-i-m\/0<= -m\/0<=(k+2*i-m+z+e-i)-2\/0<=0-(k+2*i-m+z+e-i))(ubT:0<=1-i)(ubk:0<= -e\/0<= -g₁\/0<=o-2*d-1)(ucI:0<=1+o)(aL:0<=fee-g₁+rJ)(ubZ:0<=P-d-2*g\/0<=P-d-2*g₁)(aR:0<=(0)-(R-T)\/0<=(R-T)-(8))(uch:0<=(0)-(R-T-rem67)\/0<=(R-T-rem67)-(16))(ubp:0<=(0)-(g₁-rJ)\/0<=(g₁-rJ)-(2))(aN:0<=4-(P+d)\/0<=(P+d)-(6))(aP:0<=exc)(aO:0<= -e\/0<=i-1\/0<=H-1\/0<= -a\/0<=exc-1)(plusintA:0<= -a\/0<=a-1)(plusnfee:0<=fee)(aM:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R)(aQ:0<=rJ/\0<=1-rJ)(plusrhi:0<=8-rem67)(plusrlo:0<=rem67):
 0<=2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee:=by
 by_contra! bad62
 rcases m7 with m7|m7;exact av L F c2 j c3 b2 d9 a0 h3 e2 a9 h p e7 I A c8 G q x r b8 a8 t c1 c0 D b1 a7 c4 n b3 E d8 a3 C M d2 c6 W U v c7 f5 e1 d0 p4 e8 x1 j9 k0 j6 s8 m7 ubc ubT ubk ucI aL ubZ aR uch ubp aN aP aO plusintA plusnfee aM aQ plusrhi plusrlo bad62;linarith only[G,U,c8,m7]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem _z (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:klv .nq k l s a d o i b yy P R H T v)(exc:ℤ)(aV:0<=exc)(aS:e=1->i=0->H=0->0<a->1<=exc)(red69:g₁=0\/zd=0)(aW:g₁-(g₁)%2<=fee)(Pay:ℤ)(aL:(R-T)%8=0)(rootLoc:R-T-(R-T)%16<=Pay)(aM:d+2*min g g₁<=P)(strong67:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1)(pole66:e=1->i=0->a=1->h=0->m<=1):
 0<=2*k-3*l+2*a+1*d+1*o-2*(a%2)+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*fee:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have aT:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have aU:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have aQ:=r.par
 have r31:=r.s0
 have aN:=r.ke
 have r33:=r.boost
 have aX:=r.h0
 have r35:=r.hc
 have a_:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have b7:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have b9:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aO,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 have rGG:=r.g1
 have rZD:=r.data.denominator
 have aP:0<=fee:=by clear*-rGG aW;omega
 refine aK (Pay:=Pay) (rem67:=((R-T)%16)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) (rJ:=((g₁)%2)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aX;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aT r18;omega
 ·clear*-aT r18;omega
 ·clear*-r13;omega
 ·clear*-r6 r7;omega
 ·clear*-r27;omega
 ·clear*-b9;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-a_;omega
 ·clear*-r24;omega
 ·clear*-r23 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r18 aU r41 r8;omega
 ·clear*-r18 aU b7;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-tz;omega
 ·clear*-tw;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nd;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-eu ex na;omega
 ·clear*-;omega
 ·clear*-aN;omega
 ·clear*-aN;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r26 aN r0 r11;omega
 ·clear*-r0;omega
 ·clear*-r29 r18 r0;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-aW;omega
 ·clear*-aM;omega
 ·clear*-aL rootLoc aN aQ r18 aO na nb nc nd ne nf ng;omega
 ·clear*-aL rootLoc aN aQ r18 aO na nb nc nd ne nf ng;omega
 ·clear*-aL rootLoc aN aQ r18 aO na nb nc nd ne nf ng;omega
 ·clear*-aO;omega
 ·clear*-aV;omega
 ·clear*-aS r0 r3 aX;omega
 ·clear*-;omega
 ·clear*-aP;omega
 ·clear*-r20 r8;omega
 ·clear*-;omega
 ·clear*-rootLoc aL na;omega
 ·clear*-rootLoc;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def ufi (c:Tag) (flag flat pure fine even:Bool) (k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ):ℤ:=match c with
 | .ha => 0
 | .ea => 2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w
 | .eb => 5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v
 | .pa => if flag then 4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee else 11*k+3*s+6*a+1*o+46*i-13*b+20*H+10*v
 | .pb => 0
 | .qa => 0
 | .nr => 0
 | .nq => if flat then (if pure then (if fine then 0 else (if even then 15*k-5*l-17*s+7*a+14*d-1*o-7*z+55*i+12*P-4*R+2*T+4*w+1*Pay else 2*k-3*l+2*a+1*d+1*o-2*z+8*i+3*P-3*R+4*H+1*T+3*w+3*exc+8*sec)) else 0) else 0
 | _ => 0
theorem K7R {c:Tag} {flag active flat pure fine even:Bool} {Pay sec:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(p:klv c k l s a d o i b yy P R H T v)(aO:ulN c flag active (k+4*H) o l a g yy R T v w fee)(aL:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1)(common:c.zero=false->d+2*min g g₁<=P)(root:u2s c flat R T Pay/\((c=.nq\/c=.nr)->uwk flat pure fine R T Pay))(aP:0<=exc)(aN:e=1->i=0->H=0->0<a->1<=exc)(more:(g₁=0\/zd=0)/\(if even then (g₁-zd)%2=0/\g₁%2=0 else g₁-(g₁-zd)%2<=sec/\g₁-g₁%2<=sec)):
    0<=ufi c flag flat pure fine even k l s a d o (a%2) i b yy P R H T v w fee Pay exc sec:=by
  have aM:e=1->i=0->a=1->h=0->m<=1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (aL en iz an 0 (by clear*-hn;omega) (by omega))
  cases c with
  | nq =>
    have site:=(root.2 (Or.inl rfl))
    cases flat
    ·exact le_refl (0:ℤ)
    cases pure
    ·exact le_refl (0:ℤ)
    cases fine
    ·have e8:(R-T)%8=0:=site.1.2
     have loc:R-T-(R-T)%16<=Pay:=site.2 rfl rfl
     cases even
     ·simp only[Bool.false_eq_true,ite_false] at more
      exact _z r p exc aP aN more.1 more.2.2 Pay e8 loc (common rfl) aL aM
     ·simp only[ite_true] at more
      exact Kd6 r p exc aP aN more.1 more.2.1 Pay e8 loc (common rfl) aL aM
    ·exact le_refl (0:ℤ)
  | nr => exact le_refl (0:ℤ)
  | ea => exact K7H r p
  | eb => exact K7G r p
  | pa =>
    cases flag
    ·exact Kds r p aO
    ·exact Kdt r p aO
  | pb => exact le_refl (0:ℤ)
  | ha => exact le_refl (0:ℤ)
  | qa => exact le_refl (0:ℤ)
  | _ => exact le_refl (0:ℤ)
theorem K7S {F:Type} (c:Tag) (flag flat pure fine even:Bool)(set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay exc sec:F->ℤ):
  (∑ x∈set,ufi c flag flat pure fine even (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x) (exc x) (sec x))=
  ufi c flag flat pure fine even (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
   (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
   (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,Pay x) (∑ x∈set,exc x) (∑ x∈set,sec x):=by
 cases c
 case' four => cases flag
 case' ha => cases flag
 case' pa => cases flag
 case' qa => cases flat
 case' nr =>
  cases flat
  case' true => cases pure
 case' nq =>
  cases flat
  case' true =>
    cases pure
    case' true =>
     cases fine
     case' false => cases even
 all_goals simp only[ufi,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
theorem K7T (c:Tag) (flag flat pure fine even:Bool) (k l s a d o z i b yy P R H T v w fee Pay exc sec j V₀ W₀ F₀ E₀ X₀ S₀:ℤ)(r:0<=ufi c flag flat pure fine even k l s a d o z i b yy P R H T v w fee Pay exc sec)(ij:i<=j)(vv:v<=V₀)(ww:w<=W₀)(ff:fee<=F₀)(ef:Pay<=E₀)(ex:exc<=X₀)(se:sec<=S₀):
  0<=ufi c flag flat pure fine even k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀ X₀ S₀:=by
 cases c
 case' four => cases flag
 case' ha => cases flag
 case' pa => cases flag
 case' qa => cases flat
 case' nr =>
  cases flat
  case' true => cases pure
 case' nq =>
  cases flat
  case' true =>
   cases pure
   case' true =>
    cases fine
    case' false => cases even
 all_goals simp only[ufi,Bool.false_eq_true,ite_false,ite_true] at *<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
