import ProximityPrize.SubmissionBinaryLower.ArrayShapes78
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
open ProximityPrize.SubmissionBinaryLower.CutArray78
set_option Elab.async false
set_option linter.all false
private abbrev _2{a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q{a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _8{a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6{a b c d e f g h i j k l m n o p:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(q:i)(r:j)(s:k)(t:l)(v:m)(w:n)(x:o)(y:p):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 q r s t v w x y)
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l{α:Type}:=@RArray.leaf α
private abbrev b{α:Type}:=@RArray.branch α
namespace v0c5302831
abbrev q:=Formula.le (.num 0)
abbrev o:=Formula.alt
abbrev k:=Expr.num
abbrev a:=Expr.add
abbrev m:=Expr.mulL
abbrev v:=Expr.var
abbrev s:=Gap74.Tree.s
abbrev d:=Gap74.Tree.d
abbrev JA:=(uP 0x5548850a7)
abbrev JB:=(uB7 0x10d02840c1026)
abbrev JC:=(jU 3183117 0x75e664ca4e601d2b08)
abbrev JD:=(d 41 (jU 3185163 0xe21672d0448cc10) JC)
abbrev JE:=(jU 3183120 0x1c802232010001b1200)
abbrev JF:=(uAA 0x91296063424460)
abbrev JG:=(s 3 7 16 0x41c0a11232790a25864b8f640b7a)
abbrev JH:=(s 4 7 7 0x134c102885210)
abbrev JI:=(jU 3183116 0x1d99931f98092708)
abbrev JJ:=(s 4 7 7 0x134b902885190)
abbrev JK:=(jU 3183116 0x1d99931b98092308)
end v0c5302831
open v0c5302831
private lemma bk{c:Context}{g:Store}(i:Nat)(l:known c (follow g i false)->False)(r:known c (follow g i true)->False)(h:known c g):False :=
 (choose h i).elim l r
lemma uCkh{B e J S i h U c w x r y j g t k m n D z K f L M A p u N:ℤ}(V:bZAz n x)(r1:bZAg D n M)(r2:bZGw z n)(r3:bZEd z n c t)(r4:bZCX K c z)(r5:bZAf i r)(r6:0<=1+(-1)*h+g+(-1)*u+(-2)*e+2*y)(r7:bZAf c j)(r8:0<=c)(r9:0<=t)(aa:bZE2 c t f p)(ab:bZCB c t f p)(ac:bZAy M f g)(ad:0<=n)(ae:bZE8 x k)(af:bZAt m D)(ag:0<=p)(ah:0<=N)(ai:bZCa f w B)(aj:bZAt L K)(ak:0<=g)(al:0<=J+k)(am:bZHR L e)(an:bZES i k c e)(ao:bZDu i k c e)(ap:bZCR h f g m c e)(aq:bZBb h f g m c e)(ar:bZBn S f g J c e)(au:bZB9 U f g u c e)(av:bZBs i h)(aw:bZAE h S U)(ax:bZAt p B)(ay:bZBf u N)(az:0<=(-2)*r+h+A)(aA:0<=h+(-1)*g+u+2*e+(-2)*y+A)(aB:0<=-1+(-1)*k+m+2*w+(-1)*f+c+(-2)*j+(-1)*A)(aC:bZD2 c j)(aD:bZV e)(aE:bZF9 c j f p)(aF:bZJw h g i f m w)(aG:bZDZ f w)(aH:(0<=-1+(-1)*x+i+(-1)*r+c+(-1)*j+e\/0<=x+(-1)*i+r+(-1)*c+j+(-1)*e))(aI:bZV y)
 : False:=by
 exact Gap74.uci (jYL B e J S i h U c w x r y j g t k m n D z K f L M A p u N)
  (b 21 (b 10 (b 5 (b 2 jVZ6 (azB 2 jVhy (o jVh0 (q jVh1)) jVQk)) jVrZ) (axJ 10 (l (q jVh2)) jVQl jVQm jVB2 jVQn jVQo jVBv jVCR jVQp jVQq jVCA)) (b 32 (axJ 21 (l jViM) (l (q (a jVFG jVBY))) jVOn jVOo jVQr jVaO jVQs jVQt jVJQ (l jVQN) jVL3) (axJ 32 jVL4 jVaP jVaQ (l (q (a jVra jVp))) (l (o (q jVaM) (q jVaN))) jVL5 (l (o (q (a (a jVaM jVx) jV9)) (q (a (a jVaN jVW) jVv)))) (l jVrb) (l (o (q jVTt) (q (a jVF6 jVA)))) (l (o (q (a (a (a (a (a jVDq (v 4)) jVD) (v 7)) jVN) (v 1))) (q (a (a (a (a (a (v 9) jVY) jVB) jVF) jVI) jVe)))) jVCb)))
  (d 36 (d 29 (d 1 (d 38 JA (d 39 JB (s 4 6 9 0x20454468852b61))) (d 39 JB (d 38 JA (d 40 (uP 0x414291632) JD)))) (d 38 JA (d 40 (uP 0x414291632) (d 39 JB (d 1 (d 30 (jU 3183117 0x877c2a1698910371) (d 4 (uDa 0x40848e0c081061b26324934) (d 3 (uEs 0x61ede119caec0808c211a700518) (s 3 6 17 0x20dc949a40a2094184cd209610)))) JD))))) (d 41 (d 1 (s 3 6 15 0x24c0828e349209519213210) (jU 5280144 0x2f37c99a635e6047079f1ef02c)) (d 1 (d 37 (d 3 (d 4 JE (uIW 0x61e635a310338c65f3900718)) (d 4 JE (uDl 0x2e3cc6b47286718c9eb30c0318))) (d 42 (jU 4262290 0x1f6b443c96b631128860c2b6528) (d 30 (s 4 6 12 0x95145049049149145e) (s 3 5 15 0x5110429094bd29432e8)))) JC)))
  (_6 (_2 V r1) (_q r2 r3 r4) (_2 r5 r6) (_q r7 r8 r9) (_2 aa ab) (_q ac ad ae) (_q af ag ah) (_q ai aj ak) (_2 al am) (_q an ao ap) (_q aq ar au) (_q av aw ax) (_2 ay az) (_q aA aB aC) (_q aD aE aF) (_q aG aH aI)) (by decide +kernel)
lemma uCki{A e D N k h S c u U m w i g x j n p y B J f K L z r t M:ℤ}(V:bZAz p U)(r1:0<=y)(r2:bZAg y p L)(r3:bZBt B p c x)(r4:bZCX J c B)(r5:bZAf k m)(r6:0<=1+(-1)*h+g+(-1)*t+(-2)*e+2*w)(r7:bZAf c i)(r8:0<=c)(r9:0<=x)(aa:bZCB c x f r)(ab:bZAy L f g)(ac:0<=p)(ad:bZE8 U j)(ae:bZAt n y)(af:0<=r)(ag:0<=M)(ah:bZCa f u A)(ai:bZAt K J)(aj:0<=g)(ak:0<=D+j)(al:0<=K+4*e)(am:bZES k j c e)(an:bZDu k j c e)(ao:bZCR h f g n c e)(ap:bZBb h f g n c e)(aq:bZBn N f g D c e)(ar:bZB9 S f g t c e)(au:bZBs k h)(av:bZAE h N S)(aw:bZAt r A)(ax:bZBf t M)(ay:0<=(-2)*m+h+z)(az:0<=h+(-1)*g+t+2*e+(-2)*w+z)(aA:0<=-1+(-1)*j+n+2*u+(-1)*f+c+(-2)*i+(-1)*z)(aB:bZV i)(aC:bZV m)(aD:bZHS w i r)(aE:bZV u)(aF:(0<=-1+c+(-2)*i+(-1)*f\/0<=(-1)*c+2*i+f))(aG:bZJw h g k f n u)(aH:bZIb k m j e)(aI:bZHS m i e)
 : False:=by
 exact Gap74.uci (jYL A e D N k h S c u U m w i g x j n p y B J f K L z r t M)
  (b 21 (b 10 (b 5 (efF jVQi jVBo (l jVhx) (l jVZ7) (l jVQk)) jVrZ) (axJ 10 jVQl jVQm jVB2 jVQn jVQo jVBv jVCR jVQp jVQq jVCA (l jViM))) (b 32 (axJ 21 jVTl jVOn jVOo jVQr jVaO jVQs jVQt jVJQ (l jVQN) jVL3 jVL4) (b 37 (axD 32 jVaP jVaQ (l (q (a jVra jVp))) jVDM jVFT) (azE 37 (o (q (a (a jVDn jVN) jV9)) (q (a (a jVG jVI) jVv))) (o (q jVCp) (q (v 8))) (o (q (a jVaJ jVx)) (q (a jVaI jVW))) jVrb (o (q (a (a (a jVIq jVD) jVo) (v 1))) (q (a (a (a jVY jVB) jVM) jVe))) (o (q (a (a jVEX jVN) jVe)) (q (a (a jVB jVI) (v 1))))))))
  (d 35 (uD 0x169027) (d 2 (d 36 (d 28 (d 38 (jU 3150351 0x388850cc4842401223d28) (d 39 (s 4 6 8 0xc2291c590467) (d 41 JF (d 40 (s 4 6 8 0x9514d341f455) JG)))) (uD 0x11db25)) (d 37 (s 3 7 12 0x824d31740e09881261192) (d 40 (s 4 6 7 0x2541841f416) (d 41 JF (d 29 (s 3 8 18 0x1094100909504a487251484151402b10162a) (d 39 (s 3 5 15 0x42746298a421284b128) (d 4 (d 28 (uNl 0x22f1e21e632f3133214b15907cd213f16b0) (s 3 8 20 0x528130585a804050416b3a388240585d19394158)) (d 28 JG (d 3 (jU 4264339 0x7cfb1a799cbec080fb0f37c00cbc) (jU 4264341 0x1f3ec69e61197d0521f61a494d08cb4)))))))))) (d 42 (d 38 (jU 4264338 0x7d85ab54e526a84484109cae8c4) (s 3 8 16 0xc312140f32310b311808095962181830)) (uFI 0x8e850a42e8501042608a0))))
  (_6 (_2 V r1) (_q r2 r3 r4) (_2 r5 r6) (_q r7 r8 r9) (_2 aa ab) (_q ac ad ae) (_q af ag ah) (_q ai aj ak) (_2 al am) (_q an ao ap) (_q aq ar au) (_q av aw ax) (_2 ay az) (_q aA aB aC) (_q aD aE aF) (_q aG aH aI)) (by decide +kernel)
lemma uCkj{B c J S g i U b n V u w j f p h x r D z t K e L M A m y N:ℤ}(r0:bZAz r V)(r1:bZAg D r M)(r2:bZGG z r b p)(r3:bZBt z r b p)(r4:bZBf t b)(r5:bZCX t b z)(r6:bZDS f K)(r7:bZAf g u)(r8:0<=1+(-1)*i+f+(-1)*y+(-2)*c+2*w)(r9:bZAf b j)(aa:0<=p)(ab:bZE2 b p e m)(ac:bZCB b p e m)(ad:bZAy M e f)(ae:0<=r)(af:bZE8 V h)(ag:bZAt x D)(ah:0<=m)(ai:0<=N)(aj:bZCa e n B)(ak:bZAt L t)(al:0<=f)(am:bZBf m K)(an:0<=J+h)(ao:0<=L+4*c)(ap:bZJv g h b c)(aq:bZKA g h b c)(ar:bZCR i e f x b c)(au:bZBb i e f x b c)(av:bZBn S e f J b c)(aw:bZB9 U e f y b c)(ax:bZBs g i)(ay:bZAE i S U)(az:bZAt m B)(aA:bZBf y N)(aB:0<=(-2)*u+i+A)(aC:0<=i+(-1)*f+y+2*c+(-2)*w+A)(aD:0<=-1+(-1)*h+x+2*n+(-1)*e+b+(-2)*j+(-1)*A)(aE:(0<=1+(-1)*c+(-1)*w+(-1)*g+(-1)*b\/0<=-2+c+w+g+b))(aF:bZAN j)(aG:bZV g)(aH:bZF9 b j e m)(aI:(0<=-1+(-1)*t+b+(-1)*j+(-2)*c\/0<=t+(-1)*b+j+2*c))(aJ:(0<=1+i+(-1)*f+(-1)*g+h+(-1)*n\/0<=-2+(-1)*i+f+g+(-1)*h+n))(aK:(0<=-2+g+(-1)*u+(-1)*h+(-1)*e+n+b+(-1)*j\/0<=1+(-1)*g+u+h+e+(-1)*n+(-1)*b+j))
 : False:=by
 exact Gap74.uci (jYJ B c J S g i U b n V u w j f p h x r D z t K e L M A m y N)
  (eft jVQi jVh4 (l jVhz) (l jVZ7) (l (q (a jVS jVF))) (l jVQk) (l (o jVJx jVLd)) jVTs (l (q (a (a (a (a jVG4 jVL) jVm) jVBs) jVAH))) jVOm jVCJ (l (q jVh5)) (l (q jVh6)) (l jVh7) jVB2 jVQn jVQo jVCT jVC4 (l (q jVh8)) jVOp jVCA (l (q (a jVV jVx))) (l jViM) (l jViA) (l (q (a jVrM jVBY))) (l (q (a jVrN jVCO))) (l (q jViB)) (l (q (a (a (a (a (a jVAv jVO) jVAT) jVr) jVAh) jVCO))) (l jViC) (l jVrP) jVJQ (l jVQN) jVTo jVQS (l (q (a (a jVAA (v 5)) jVv))) (l (q (a (a (a (a (a (v 5) jVk) jVX) jVBR) jVAD) jVv))) (l (q (a (a (a (a (a (a jVFp jVc) jVAE) jVb) (v 7)) jVAP) jV9))) (l (o (q (a (a (a jVZ0 jVJ) jVY) jVF)) (q (a (a (a (a jVAc (v 1)) jVG) (v 4)) (v 7))))) jVIa jVL9 (l (o (q (a (a jVaM jVb) jVs)) (q (a (a jVaN jVO) jVV)))) (l (o (q (a (a (a jVGU (v 7)) jVN) jVBs)) (q (a (a (a jVS jVF) jVI) jVBR)))) (l (o (q (a (a (a (a (a (k 1) (v 5)) jVk) jVY) jVM) jVA)) (q (a (a (a (a (a jVAc jVE) jVL) (v 4)) jVo) (v 8))))) (l (o (q (a (a (a (a (a (a jVaR jVD) jVo) jVb) (v 8)) (v 7)) jVN)) (q (a (a (a (a (a (a jVJa jVB) jVM) jVO) jVA) jVF) jVI)))))
  (d 32 (s 3 5 15 0x4630942499c628646c8) (d 6 (d 1 (d 38 (d 39 (jU 4196758 0x18ca6a528ccccd52d4a50a952e1296454) (d 3 (jU 4262294 0x63d10ee879bcd2eb8b98340e28366201a) (d 40 (d 41 (uP 0x574885029) (d 5 (d 42 (uP 0x5146a9224) (d 43 (s 4 6 7 0x2541749f418) (d 44 (s 3 6 11 0x2141758e4d8791518) (d 31 (jU 3181071 0x3a5c38e0e8e3221c0e83) (uO 0xa3f))))) (d 42 (uP 0x5146a9224) (d 44 (s 3 7 15 0x1048274c4458846d0c094264d30) (d 31 (uIA 0xa44883820a3410c0c30aa36248692c20f11) (uO 0xa3f)))))) (jU 4262293 0x924c0c12168e5824e331830690098c)))) (d 5 (s 3 6 22 0x8204104208618494d0810858721410518) (d 3 (s 3 6 21 0x2182082186240b220821c148608092b0) (s 2 6 24 0x82041181145924f3219086c422141034d218)))) (s 3 5 15 0x4634536304610b8d518)) (d 1 (d 43 (s 4 6 7 0x2541749f418) (s 4 6 12 0xa554134924105d4410)) (s 3 5 16 0x8c68a54a48c217185118))))
  (_6 (_2 r0 r1) (_q r2 r3 r4) (_q r5 r6 r7) (_q r8 r9 aa) (_2 ab ac) (_q ad ae af) (_q ag ah ai) (_q aj ak al) (_2 am an) (_q ao ap aq) (_q ar au av) (_q aw ax ay) (_q az aA aB) (_q aC aD aE) (_q aF aG aH) (_q aI aJ aK)) (by decide +kernel)
lemma uCkk{y e A L t h M c N S m u i f n j p k z v B g D J w x r K:ℤ}(U:bZAz k S)(V:bZAg z k J)(r2:bZGF v k c n)(r3:bZBa v k c n)(r4:bZDH B c v)(r5:bZAf t m)(r6:0<=1+(-1)*h+f+(-1)*r+(-2)*e+2*u)(r7:bZAf c i)(r8:0<=c)(r9:0<=1+n)(aa:bZCB c n g x)(ab:bZAy J g f)(ac:0<=k)(ad:bZIQ S j)(ae:bZIx p z)(af:0<=x)(ag:0<=K)(ah:bZCa g N y)(ai:bZAt D B)(aj:0<=f)(ak:0<=3+A+j)(al:0<=D+4*e)(am:bZES t j c e)(an:bZDu t j c e)(ao:bZCR h g f p c e)(ap:bZBb h g f p c e)(aq:bZBn L g f A c e)(ar:bZB9 M g f r c e)(au:bZBs t h)(av:bZAE h L M)(aw:bZAt x y)(ax:bZBf r K)(ay:0<=(-2)*m+h+w)(az:0<=h+(-1)*f+r+2*e+(-2)*u+w)(aA:0<=-6+(-1)*j+p+2*N+(-1)*g+c+(-2)*i+(-1)*w)(aB:bZV i)(aC:(0<=1+e+m+i\/0<=-2+(-1)*e+(-1)*m+(-1)*i))(aD:bZDy u)
 : False:=by
 exact Gap74.uci (jYL y e A L t h M c N S m u i f n j p k z v B g D J w x r K)
  (b 19 (b 9 (axF 1 jVZ6 (l (q jVrY)) jViG jViH jVTs jViL (b 8 jVOm jVLh)) (axI 9 (l (q jVL8)) jVQl jVQm jVB2 (l jViI) (l jViJ) jVBv jVCR jVQp jVQq)) (b 28 (axH 19 jVCA (l (q (a jVZJ jVM))) jVTl jVOn jVOo jVQr jVaO jVQs jVQt) (axI 28 jVJQ (l jVQN) jVL3 jVL4 jVaP jVaQ (l (q (a jVrc jVp))) jVDM (l (o jVrd jVre)) (l jViN))))
  (d 29 (d 36 (s 4 6 10 0x85145049051245f) JH) (d 35 (uD 0x169027) (d 4 (d 36 (d 37 (d 28 (jU 3182997 0x7661c8721d9120870404098f0) (s 2 7 22 0x1110230083030c488d346084208148112084d84)) (jU 4264337 0x1eacc6b19ce78819ce34c41f8)) JH) (d 36 (d 37 (d 28 (d 1 (s 3 6 18 0x431658219cd06d960842b20a329) JI) (d 1 (d 3 (s 2 6 23 0x2271d41d2c814611c41891a19cb44204918) (s 2 6 23 0x229254256c834e324420b1a11193530db18)) JI)) (d 3 (jU 4264464 0x7af31ac6738f10339d18058) (s 2 6 19 0x216104904514c6111450285184190))) JH))))
  (_6 (_2 U V) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 aa) (_q ab ac ad) (_2 ae af) (_q ag ah ai) (_2 aj ak) (_2 al am) (_2 an ao) (_q ap aq ar) (_2 au av) (_q aw ax ay) (_2 az aA) (_q aB aC aD)) (by decide +kernel)
lemma uCkl{x e A L r h M c N S k t i g u j m n y z B f D J v w p K:ℤ}(U:bZAz n S)(V:bZAg y n J)(r2:bZBa z n c u)(r3:bZDH B c z)(r4:bZAf r k)(r5:0<=1+(-1)*h+g+(-1)*p+(-2)*e+2*t)(r6:bZAf c i)(r7:0<=c)(r8:0<=1+u)(r9:bZCB c u f w)(aa:bZAy J f g)(ab:0<=n)(ac:bZIQ S j)(ad:bZIx m y)(ae:0<=w)(af:0<=K)(ag:bZCa f N x)(ah:bZAt D B)(ai:0<=3+A+j)(aj:0<=D+4*e)(ak:bZES r j c e)(al:bZDu r j c e)(am:bZCR h f g m c e)(an:bZBb h f g m c e)(ao:bZBn L f g A c e)(ap:bZB9 M f g p c e)(aq:bZBs r h)(ar:bZAE h L M)(au:bZAt w x)(av:bZBf p K)(aw:0<=(-2)*k+h+v)(ax:0<=h+(-1)*g+p+2*e+(-2)*t+v)(ay:0<=-6+(-1)*j+m+2*N+(-1)*f+c+(-2)*i+(-1)*v)(az:bZV i)(aA:(0<=1+e+k+i\/0<=-2+(-1)*e+(-1)*k+(-1)*i))(aB:bZDy t)
 : False:=by
 exact Gap74.uci (jYL x e A L r h M c N S k t i g u j m n y z B f D J v w p K)
  (b 18 (b 9 (axF 1 jVZ6 jViG jViH jVTs jViL jVOm (b 8 jVLh (l (q jVL8)))) (axH 9 jVQl jVQm jVB2 (l jViI) (l jViJ) jVBv jVCR jVQp jVQq)) (b 27 (axH 18 (l (q (a jVZJ jVM))) jVTl jVOn jVOo jVQr jVaO jVQs jVQt jVJQ) (axH 27 (l jVQN) jVL3 jVL4 jVaP jVaQ (l (q (a jVrc jVp))) jVDM (l (o jVrd jVre)) (l jViN))))
  (d 27 (d 34 (s 4 6 10 0x85145049051145e) JJ) (d 33 (uD 0x165026) (d 34 (d 26 (d 1 (jU 3183117 0x1d999931398802780) JK) (d 1 (d 35 (d 3 (s 2 6 20 0x88c35035b20d34c31021710531d355) (d 2 (s 2 7 23 0x109e3d40f4d901a3463c40d26321025e5d1832630) (s 2 6 23 0x229254256c834d324420b1a11193530cb18))) (d 3 (jU 4264337 0x3d598d6339cf08339c698858) (d 2 (jU 4264464 0x7af31ac6738f08339d18038) (s 2 6 19 0x216104904514c5111450285184150)))) JK)) JJ)))
  (_6 (_2 U V) (_2 r2 r3) (_2 r4 r5) (_q r6 r7 r8) (_2 r9 aa) (_2 ab ac) (_2 ad ae) (_q af ag ah) (_2 ai aj) (_2 ak al) (_2 am an) (_q ao ap aq) (_2 ar au) (_2 av aw) (_2 ax ay) (_q az aA aB)) (by decide +kernel)
lemma uBcL{zF zH zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zth zv zy zyy zzd:ℤ}(st:uev ze zi zb zH)(x:(za>=0))(q:(zh>=(-zi)))(c:bZMf za zh zo zy)(u:bZLj zth zo zg)(v:(zm>=0))(d:bZGL zm zi zk)(e:bZGV zl zm zth zi)(f:(zy>=0))(g:(zzd>=0))(h:bZPj zo zd zF)(i:bZCT zpi za zi zm ze zh)(w:(zg>=0))(y:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))(j:bZMG zT zk zi)(k:bZLd zpi ze zR)(a:bZGH zX zk zH za zR)(b:bZGE zY zo zg zl za zR)(l:bZHl zU zo zg zT za zR)(m:bZNm zZz zo zg zyy za zR)(n:bZBu zX zY)(o:bZBh zU zZz zY)(p:(zy=zF))(r:(zyy=zzd))(s:(((((zX+(2*zR))-(zX%2))-zY)-(2*zR))<=zv))(t:((-(((zY-(zg-zyy))+(2*zR))%2))<=zv))
 :0<=(((((((0+(1*zk))+((-1)*zl))+((-2)*zd))+(1*zo))+((-1)*(za%2)))+(5*zi))+(1*zv)):=by
 by_contra! no
 unfold uev at st;rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let aa:ℤ:=((1+zm)/2)
  let ae:ℤ:=(max (0) (2*zm-zth));let z:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh));let af:ℤ:=(max (za+3*0) (z));let ab:ℤ:=((zX)/2);let ac:ℤ:=((zY-zg+zyy+2*zR)/2);let ad:ℤ:=((za)/2);exact @uCkh zF zR zT zU zX zY zZz za zd aa ab ac ad zg zh zk zl zm ae z af zo zpi zth zv zy zyy zzd om5 om22 om137 om138 om139 om0 om459 om0 x (om27 q) (om32 c) (om7 c) (om4 u) v (om34 d) (om49 e) f g (om9 h) (om141 i) w (om61 j) (om220 k) (by clear*-a;omega) (by clear*-a;omega) (om25 b) (om26 b) (om21 l) (om19 m) (om53 n) (om29 o) (om13 p) (om11 r) (om460 s) (om461 t) (by clear*-no;omega) om338 om8 om458 (by clear*-;omega) om384 (by clear*-;omega) (by clear*-;omega)
 .let aa:ℤ:=((1+zm)/2)
  let ae:ℤ:=(max (0) (2*zm-zth));let z:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh));let af:ℤ:=(max (za+3*0) (z));let ab:ℤ:=((zX)/2);let ac:ℤ:=((zY-zg+zyy+2*zR)/2);let ad:ℤ:=((za)/2);exact @uCki zF zR zT zU zX zY zZz za zd aa ab ac ad zg zh zk zl zm ae z af zo zpi zth zv zy zyy zzd om5 om41 om22 om75 om76 om0 om459 om0 x (om27 q) (om7 c) (om4 u) v (om34 d) (om49 e) f g (om9 h) (om78 i) w (om61 j) (om64 k) (by clear*-a;omega) (by clear*-a;omega) (om25 b) (om26 b) (om21 l) (om19 m) (om53 n) (om29 o) (om13 p) (om11 r) (om460 s) (om461 t) (by clear*-no;omega) om6 om6 (by clear*-;omega) om8 (by clear*-;omega) (by clear*-;omega) om689 (by clear*-;omega)
 .let aa:ℤ:=((1+zm)/2)
  let ae:ℤ:=(max (0) (2*zm-zth));let z:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh));let af:ℤ:=(max (za+3*0) (z));let ag:ℤ:=(if 0<zg then 1 else 0);let ab:ℤ:=((zX)/2);let ac:ℤ:=((zY-zg+zyy+2*zR)/2);let ad:ℤ:=((za)/2);exact @uCkj zF zR zT zU zX zY zZz za zd aa ab ac ad zg zh zk zl zm ae z af ag zo zpi zth zv zy zyy zzd om5 om22 om88 om75 om103 om76 om45 om0 om459 om0 (om27 q) (om32 c) (om7 c) (om4 u) v (om34 d) (om49 e) f g (om9 h) (om78 i) w (om118 y) (om61 j) (om64 k) (by clear*-a;omega) (by clear*-a;omega) (om25 b) (om26 b) (om21 l) (om19 m) (om53 n) (om29 o) (om13 p) (om11 r) (om460 s) (om461 t) (by clear*-no;omega) (by clear*-;omega) om148 om8 om458 (by clear*-;omega) (by clear*-;omega) (by clear*-;omega)
 .let aa:ℤ:=((1+zm)/2)
  let ae:ℤ:=(max (0) (2*zm-zth));let z:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh));let af:ℤ:=(max (za+3*1) (z));let ab:ℤ:=((zX)/2);let ac:ℤ:=((zY-zg+zyy+2*zR)/2);let ad:ℤ:=((za)/2);exact @uCkk zF zR zT zU zX zY zZz za zd aa ab ac ad zg zh zk zl zm ae z af zo zpi zth zv zy zyy zzd om5 om22 om80 om62 om63 om0 om459 om0 x (om50 q) (om7 c) (om4 u) v (om59 d) (om90 e) f g (om9 h) (om65 i) w (om112 j) (om64 k) (by clear*-a;omega) (by clear*-a;omega) (om25 b) (om26 b) (om21 l) (om19 m) (om53 n) (om29 o) (om13 p) (om11 r) (om460 s) (om461 t) (by clear*-no;omega) om6 (by clear*-;omega) (by clear*-;omega)
 .let aa:ℤ:=((1+zm)/2)
  let ae:ℤ:=(max (0) (2*zm-zth));let z:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh));let af:ℤ:=(max (za+3*1) (z));let ab:ℤ:=((zX)/2);let ac:ℤ:=((zY-zg+zyy+2*zR)/2);let ad:ℤ:=((za)/2);exact @uCkl zF zR zT zU zX zY zZz za zd aa ab ac ad zg zh zk zl zm ae z af zo zpi zth zv zy zyy zzd om5 om22 om62 om63 om0 om459 om0 x (om50 q) (om7 c) (om4 u) v (om59 d) (om90 e) f g (om9 h) (om65 i) (om112 j) (om64 k) (by clear*-a;omega) (by clear*-a;omega) (om25 b) (om26 b) (om21 l) (om19 m) (om53 n) (om29 o) (om13 p) (om11 r) (om460 s) (om461 t) (by clear*-no;omega) om6 (by clear*-;omega) (by clear*-;omega)
end ProximityPrize.SubmissionBinaryLower.uhf
