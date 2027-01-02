import ProximityPrize.SubmissionBinaryLower.LightIdentity54
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _4 {a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a b d1 c d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 b)) (Nat.shiftLeft d2 c)
private def sD(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def BH(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
namespace fNp
def Wp:=0x12350b2f022e26271e25161f131c06190b180610060f060a3c01
def WK:=0x1237263626340b2f022e262a1e25161f131c06190b180610060f060a26023c01
def WL:=0x123626340b2f022e262a1e25161f131c06190b182c150610060f060b52023c01
def WY:=0x8350a3109300a2f022e092b09281425141f131c141b0a1801160215021409130b10060f060a14083c01
def WM:=0x2437263626341330292f042e262d13283c25521f1f1929180c100c0f0c0a130726027801
def WN:=0x243626341330292f042e262d13283c25521f1f19291832150c100c0f0c0b130758027801
def Wq:=0x2435162f042e4c273c252c1f151e011d261c1618011617100c0f0c0a7801
def WZ:=0x48352c2f082e98277825581f2a1e4c1c011a2c182d10180f180af001
def WA:=0x168ddd0d8e8c10cbc28b928b424a4e8945c8d708a187d0c613041303e283448307828e81c04502865c0301027401
def W0:=0x34366e35ac3358311f2f062e6e2d392858253e1f041b1f18581604153e10120f120a0408b401
def W8:=0x1b0df90da60d098c1a0bc30b898b260aad097407c9874dc65a06098484440903c9029301f900805a0281
def W9:=0x1b0da60d098c1a0bc30b898b260aad097407c9874dc65a060042029526121110240f240b4c0701ec0a0805a0281
def _hc:=0x2437162f042e4c273c252c1f161e261c0119161817100c0f0c0a7801
def Wt:=0x4837016c0adb50d407102b4f0332c30082e712c01c40aa9a8a5e0941c79c475c4481c44603c6029141c05b0282f001
def We:=0x123602353c340233022e0b2c3e2a01291e250b1e0a1d091c15162e150b120b10060f060b56023c01
def Wu:=0x6d3a01680ae005a02b70c3201680ab6d0a004950082d0788070043029820122010240c4107040301f40a0805a0281
def WT:=0x273b2c3a2c381634263304322c31162b3c2803254c21161b261a0c0b13080c032c027801
def WU:=0x273a2c381634263304322c31162b3c2803254c21161b261a38180c0c13080c0364027801
def Wo:=0x273b583a5838583710330432582d3c28032520212c1e101a0c0b03070c0358027801
def Wf:=0x273a5838583710330432582d3c28032520212c1e101a64180c0c03070c03bc027801
def WV:=0x240013d0134012c012901120108
def WW:=0x240013b012b0128012001110107
def _hm:=0x1d4e6a8e0bcd17ccc30caa8c498bd54aed0a02496f884987d3079086d7c69785c98544c48902c900c05a0281
def WH:=0x1d4e480e0c0cc30c880c440afa0aad0a0249580850081d078c0688048902c241c900c05a0281
def _ho:=0x273a1039783810370432882d082c3c28082703251020441e74180c0c13070c03dc027801
def _hp:=0x123b283a02393e383c3702323e2d012c1e280b201f1e051c06120610060b0b0728023c01
def _hq:=0x743e043d023921330632012c742a202842212020211a22121210020d120bb401
def _hr:=0x273ba43a4c3978384c37103404323130c42d262c3c2803250b20311f31140b130c0b1e080c03a4027801
def Wg:=0x103f043e123b143a02380a340d3302321231012b0e28042610241a21041f081e0d1a04150e10180e060b0608300610031c01
def Wh:=0x24391633043213304c2a3c282c210c1b161a131813130c110c0f0c0a13077801
def _hu:=0x6d3be83a01680ae005a02b70c325a3001680ab6d0a00495008080716861684c8044803c9028641c100fa00805a0281
def WX:=0x120ef70e910e7c0e110dc20c934c004d02ad222c78280a272c204d184d131811180f180a2107dc02f001
def WI:=0x483a4439f038443708324d3001340ab488b1e0a0289cb0813463d05d344c6044603c602c841c0740282f001
def _hx:=0x273a4c38103304324c310330262b0c2a3c28032520210520311f101a34180c1703131b110c0b0c030c027801
def _hy:=0x5040283b103a103908340233142e0e2c1c2803260c240421141f021a14130410060f120d1c0c1c0724060c0301021800
def _hz:=0x4410e3b143a0a340d3302320a31032c0a28042610241a210d1a1011100f1a0d060c060a0a07340610031401
def W1:=0x4c415e3b543a2a382a34153302326a31152b2a28102640242a21151a3a0d060a2a077406400304025401
def W2:=0x29ce540dee0d6b0d210cc90c940c780ac05902a81b2501080a8405c029d841ab81818175c116c0a01700a22441db00c10e0281
def W3:=0x683adc3901220ade78d424d0b0cc30cb70c5ecae9ca0249560846874b06a7860205d3c4490286820900c05a0281
def WO:=0x2735102f042e162c58283c260323201f1019161716130c0b13080c037801
def WP:=0x240dc04c02b601840ad0a8c0b8bc40b984b006102abf0265c1f2e1d2e198f1761135c113010300b370801300a080780281
def WB:=0x120d910d404d02b4f033082e4d2c01340aac88a9e0982894b079345fd059344c60446040603084200740282f001
def Wa:=0x3636023574347233212f062e1d2c742b012a5a26421f201e21191d1786161d1322111210120c1d08fa02b401
def WC:=0x4837dc36443501340ad3c0cc20b934b004d02ab222a78260a252c1e4d174d1318111810180b2108dc02f001
def WQ:=0x27375834102f042e582d2c293c260323201f2c1d161a10192c1716110c0b03070c037801
def W4:=0x27357834042e782d3c293c260323101e4c1d161a4c17201626110c0b13070c037801
def WR:=0x2737a4364c3578344c331030042e312cc42b262a3c2603230b1e311d31130b120c0b1e080c03a4027801
def W5:=0x9cd930d5e0d130cc40c010b8c4b310ac98a8f0980c8c2c78c4769058c44c2c48302c7820300c05202827801
def W6:=0x243678341630042e1e2c782b3c26171a1e1758161e1317110c100c0c0808a4027801
def Wb:=0x120db50d7c0d350ccb0c020b9c4b007102ab6a2a7826071e711d01840a59c44c1c486040603114200bc0282f001
def Wr:=0x6372c330430042e162b1e28041f2c1d0d1c171b2c1704130a110c100c0b3c09040810037801
def WD:=0x6371c330430082e0e2b1e2808201c1d0b1c0f1b08182c1708130c110c100c0b3c0920037801
def Wl:=0x243926382636133229310430262f132b3c2852211f1b291a0c110c100c0b130826027801
def Wm:=0x24382636133229310430262f132b3c2852211f1b291a32170c110c100c0c130858027801
def Ws:=0x24384c36163104304c2f262b3c282c21131c1f1b161a0c170c110c100c0c0c027801
def WS:=0x63716330430162b1e28081e2c1d171b16182c1717110c100c0b3c0910037801
def Wn:=0x34386e3602331f3106306e2f392b58283e21561f041d1f1a58180e173e111210120c04090a02b401
def WE:=0x80dc70c430c098b9a0a0e08498804c70446c70689861305c984c90449040902e6026600c05a0281
def WF:=0x273958387836103204301e2e782d3c280325081b1e181e1308110c0b0b080c0458027801
def WG:=0x27387836103204301e2e782d3c280325081b1e1864171e1308110c0c0b080c04bc027801
def W7:=0x1239263826360b310230262d1e281621131e061b0b1a06110610060b26023c01
def Wd:=0x2438783616320430162e782d3c28101e171b16185817161317110c100c0ca4027801
def Wc:=0x168e407e82b8013c0adc04b02b6013c0ad428c268b809a02ad9e2c9628332737209a1f9a132f121e101e0b630801fa0a0804b0281
def Wv:=0xd8e7f0e228de98da28d468c81cc418c130b804c02ad452c5a280e210e204c1f071a4c131210120b3208fc02b401
def Ww:=0xd8e228de98da28d468c81cc418c130b804c02ad452c5a280e210e204c1f071a010e0a5d304c48404830c8200828282b401
def Wi:=0x1c3962363433193106303e2f4b2b6428092624233221341d321c191a2217360f120c34096c0624050202fc01
def Wj:=0x243950380437783604350430162e7c2d022c3c281620161f121e151c161301110c100c0b50027801
def Wx:=0x48399838ec36023108303b2eec2d782804212a202c1f021a67183b132e111810180b11089802f001
def Wy:=0x120e3b0d808c420c0ecbbb0b5e0a01084a880b07c08699c62c05cec4cb8446040603044200520282f001
def Wk:=0x243804377836043504301f2e7c2d022c3c281620141f33185c171f1316110c100c0c0908ac027801
def WJ:=0x123826350b30022f262e132a1e2716201e1f1d1a0b1915110610060b3c01
def Wz:=0x1238283702363c350234022f0b2d3e2c012b1e270b1f091d051b0b170b1306110610060b28023c01
end fNp
open fNp
namespace ProximityPrize.SubmissionBinaryLower.csI
open Int.Internal.Linear
open Lean (RArray)
abbrev Vec:=ℕ->ℤ
abbrev axx:=Vec->ℤ
def b5c(x:Vec):Vec:=fun i=>x (i+1)
inductive SL (base:ℤ):ℤ->ℤ->axx->Prop
 | done {r:ℤ}(h:0<=r):SL base 0 r (fun _=>0)
 | put {p r:ℤ}{f:axx}(a:ℤ)(ha: |a| <= r)(h:SL base p r f):
  SL base (a+base*p) r (fun x=>a*x 0+f (b5c x))
lemma SL.nonnegative{base p r f}(u:SL base p r f):0<=r:=by
 cases u with
 | done h=>exact h
 | put a ha=>exact(abs_nonneg _).trans ha
lemma SL.weaken{base p r s f}(u:SL base p r f)(h:r<=s):SL base p s f:=by
 induction u with
 | done hn=>exact .done (hn.trans h)
 | put a ha _ ih=>exact .put a (ha.trans h) (ih h)
lemma SL.total{base p q r t f g}(u:SL base p r f)(v:SL base q t g):
  SL base (p+q) (r+t) (fun x=>f x+g x):=by
 induction u generalizing q g t with
 | done h=>
  simp only[zero_add]
  exact v.weaken (le_add_of_nonneg_left h)
 | @put p r f a ha u ih=>
  cases v with
  | done ht=>
   simp only[add_zero]
   exact(SL.put a ha u).weaken (le_add_of_nonneg_right ht)
  | @put q t g b hb v=>
   have h:=SL.put (a+b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
   rw[show a+base*p+(b+base*q)=a+b+base*(p+q) by ring]
   convert h using 1
   funext x
   ring
lemma SL.scale{base p r f}(k:ℤ)(u:SL base p r f):
  SL base (k*p) (|k| * r) (fun x=>k*f x):=by
 induction u with
 | done h=>
  simp only[mul_zero]
  exact .done (mul_nonneg (abs_nonneg _) h)
 | @put p r f a ha _ ih=>
  have h:=SL.put (k*a) (by rw[abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
  rw[show k*(a+base*p)=k*a+base*(k*p) by ring]
  convert h using 1
  funext x
  ring
lemma SL.zero{base p r f}(j:0 < base)(u:SL base p r f)
    (bound:r < base)(b:p=0)(x:Vec):f x=0:=by
  induction u generalizing x with
  | done=>rfl
  | @put p r f a ha _ ih=>
    have t:=abs_lt.mp (lt_of_le_of_lt ha bound)
    have e:p=0:=by
      by_contra d
      rcases lt_or_gt_of_ne d with h | g
      · have:p <=-1:=by omega
        nlinarith
      · have:1<=p:=by omega
        nlinarith
    have c:a=0:=by rw[e,mul_zero,add_zero] at b;exact b
    simp only[c,zero_mul,zero_add]
    exact ih bound e _
structure Code where
 val:ℤ
 rad:ℤ
def coeff(base:ℤ)(i:ℕ):Code:=⟨base^i,1⟩
def inc(u v:Code):Code:=⟨u.val+v.val,u.rad+v.rad⟩
def mul(a:ℤ)(u:Code):Code:=⟨a*u.val, |a| * u.rad⟩
def atom(n:ℤ):Code:=⟨n, |n|⟩
def diff(u v:Code):Code:=⟨u.val-v.val,u.rad+v.rad⟩
abbrev aew(base:ℤ)(q:Code)(f:axx):=SL base q.val q.rad f
lemma bzh(base:ℤ)(i:ℕ):aew base (coeff base i) (fun x=>x i):=by
 induction i with
 | zero=>
  have a:=SL.put (base:=base) 1 (show |(1:ℤ)| <= 1 by decide) (.done (by decide))
  simpa [aew,coeff] using a
 | succ i ih=>
  have a:=SL.put (base:=base) 0 (show |(0:ℤ)| <= (coeff base i).rad by simp[coeff]) ih
  simpa [aew,coeff,b5c,pow_succ'] using a
lemma aDN(base:ℤ)(n:ℤ):aew base (atom n) (fun x=>n*x 0):=by
 have a:=SL.put (base:=base) n (le_refl |n|) (.done (abs_nonneg n))
 simpa [aew,atom] using a
lemma b1W{base u v f g}(a:aew base u f)(b:aew base v g):
 aew base (inc u v) (fun x=>f x+g x):=a.total b
lemma bny{base u f}(k:ℤ)(a:aew base u f):
 aew base (mul k u) (fun x=>k*f x):=a.scale k
lemma azg{base u v f g}(a:aew base u f)(b:aew base v g):
  aew base (diff u v) (fun x=>f x-g x):=by
 have c:=a.total (b.scale (-1))
 simpa [aew,diff,sub_eq_add_neg] using c
def form(e:Expr):axx
 | x=>match e with
  | .num k=>k*x 0
  | .var i=>x (i+1)
  | .add a b=>form a x+form b x
  | .sub a b=>form a x-form b x
  | .neg a=>-form a x
  | .mulL k a=>k*form a x
  | .mulR a k=>k*form a x
def encode(base:ℤ):Expr->Code
 | .num k=>atom k
 | .var i=>coeff base (i+1)
 | .add a b=>inc (encode base a) (encode base b)
 | .sub a b=>diff (encode base a) (encode base b)
 | .neg a=>mul (-1) (encode base a)
 | .mulL k a=>mul k (encode base a)
 | .mulR a k=>mul k (encode base a)
lemma aLs(base:ℤ)(e:Expr):aew base (encode base e) (form e):=by
 induction e with
 | num k=>exact aDN base k
 | var i=>exact bzh base (i+1)
 | add a b p q=>exact b1W p q
 | sub a b p q=>exact azg p q
 | neg a p=>simpa [encode,form] using bny (-1) p
 | mulL k a p=>exact bny k p
 | mulR a k p=>exact bny k p
def DJ(c:Context):Vec
 | 0=>1
 | i+1=>c.get i
lemma denote_eq(c:Context)(e:Expr):form e (DJ c)=e.denote c:=by
 induction e with
 | num k=>simp[form,DJ,Expr.denote]
 | var i=>rfl
 | add a b p q=>simp[form,Expr.denote,p,q]
 | sub a b p q=>simp[form,Expr.denote,p,q]
 | neg a p=>simp[form,Expr.denote,p]
 | mulL k a p=>simp[form,Expr.denote,p]
 | mulR a k p=>simp[form,Expr.denote,p,mul_comm]
inductive jE where
 | le:Expr->Expr->jE
 | lt:Expr->Expr->jE
 | alt:jE->jE->jE
 | both:jE->jE->jE
def seen(c:Context):jE->Prop
 | .le a b=>a.denote c<=b.denote c
 | .lt a b=>a.denote c < b.denote c
 | .alt a b=>seen c a\/seen c b
 | .both a b=>seen c a/\seen c b
def present(c:Context):RArray jE->Prop
 | .leaf f=>seen c f
 | .branch _ a b=>present c a/\present c b
structure bPb where
 e:Expr
 m:Expr
def fS3(c:Context)(d:bPb):Prop:=
 0 < d.m.denote c/\d.m.denote c∣d.e.denote c
def dzH(c:Context):RArray bPb->Prop
 | .leaf d=>fS3 c d
 | .branch _ a b=>dzH c a/\dzH c b
def Can(base:ℤ)(c:Context)(q:Code):Prop:=
 ∃ f:axx,aew base q f/\f (DJ c)<=0
lemma aqO(base:ℤ)(c:Context):Can base c ⟨0,0⟩ :=
 ⟨fun _=>0, .done (le_refl 0),le_refl 0⟩
lemma combine{base:ℤ}{c:Context}{u v:Code}(m:ℕ)(p:Can base c u)(q:Can base c v):
  Can base c (inc (mul (m:ℤ) u) v):=by
 obtain⟨f,a,s⟩ := p
 obtain⟨g,b,t⟩ := q
 exact⟨_,(a.scale (m:ℤ)).total b,
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) s) t⟩
lemma SK{base:ℤ}{c:Context}{x:Code}(g:0 < base)(p:Can base c x)
  (h1:0 < x.val)(h2:x.rad+x.val < base):False:=by
 obtain⟨f,a,u⟩ := p
 have d:=azg a (aDN base x.val)
 have b:(diff x (atom x.val)).rad < base:=by
  simpa [diff,atom,abs_of_pos h1] using h2
 have e:(diff x (atom x.val)).val=0:=by simp[diff,atom]
 have z:=d.zero g b e (DJ c)
 have m:f (DJ c)=x.val:=by
  have:f (DJ c)-x.val*1=0:=by simpa [DJ] using z
  omega
 omega
structure N3 where
 p:Nat
 n:Nat
 r:Nat
structure OB where
 neg:Bool
 mag:Nat
 rad:Nat
inductive Ck where
 | atom:OB->Ck
 | alt:Ck->Ck->Ck
 | both:Ck->Ck->Ck
structure bid where
 e:N3
 m:N3
inductive Proof where
 | sum:Nat->Nat->Nat->Proof
 | step:Nat->Proof->Proof->Proof
 | unp:Nat->Nat->Proof->Proof
 | cutV:Nat->Nat->Int->Proof->Proof->Proof
 | jS:Nat->Expr->Int->Proof->Proof->Proof
 | div:Nat->Nat->Int->Proof->Proof->Proof
noncomputable def aaq (f:Nat)(e:Expr):N3:=
  @Expr.rec (fun _=>N3)
    (fun k=> @Int.casesOn (fun _=>N3) k
      (fun m=>⟨m,0,m⟩)
      (fun m=>let d:=Nat.succ m;⟨0,d,d⟩))
    (fun i=>⟨Nat.shiftLeft 1 (Nat.mul f (Nat.succ i)),0,1⟩)
    (fun _ _ x y=> @N3.casesOn (fun _=>N3) x fun b a c=>
      @N3.casesOn (fun _=>N3) y fun h g j=>
        ⟨Nat.add b h,Nat.add a g,Nat.add c j⟩)
    (fun _ _ x y=> @N3.casesOn (fun _=>N3) x fun b a c=>
      @N3.casesOn (fun _=>N3) y fun h g j=>
        ⟨Nat.add b g,Nat.add a h,Nat.add c j⟩)
    (fun _ x=> @N3.casesOn (fun _=>N3) x fun b a c=>⟨a,b,c⟩)
    (fun k _ x=> @Int.casesOn (fun _=>N3) k
      (fun m=> @N3.casesOn (fun _=>N3) x fun b a c=>
        ⟨Nat.mul m b,Nat.mul m a,Nat.mul m c⟩)
      (fun m=>let d:=Nat.succ m; @N3.casesOn (fun _=>N3) x fun b a c=>
        ⟨Nat.mul d a,Nat.mul d b,Nat.mul d c⟩))
    (fun _ k x=> @Int.casesOn (fun _=>N3) k
      (fun m=> @N3.casesOn (fun _=>N3) x fun b a c=>
        ⟨Nat.mul m b,Nat.mul m a,Nat.mul m c⟩)
      (fun m=>let d:=Nat.succ m; @N3.casesOn (fun _=>N3) x fun b a c=>
        ⟨Nat.mul d a,Nat.mul d b,Nat.mul d c⟩))
    e
noncomputable def asx (p n r:Nat):OB:=
 @Bool.casesOn (fun _=>OB) (Nat.ble n p)
  ⟨true,Nat.sub n p,r⟩
  ⟨false,Nat.sub p n,r⟩
noncomputable def aRc (k:Int)(x:N3):N3:=
  @Int.casesOn (fun _=>N3) k
    (fun m=> @N3.casesOn (fun _=>N3) x fun c b d=>
      ⟨Nat.mul m c,Nat.mul m b,Nat.mul m d⟩)
    (fun m=>let a:=Nat.succ m; @N3.casesOn (fun _=>N3) x fun c b d=>
      ⟨Nat.mul a b,Nat.mul a c,Nat.mul a d⟩)
noncomputable def anq (a b:N3):OB:=
 @N3.casesOn (fun _=>OB) a fun d c e=>
  @N3.casesOn (fun _=>OB) b fun g f h=>
   asx (Nat.add d f) (Nat.add c g) (Nat.add e h)
noncomputable def apo (k:Int):N3:=
 @Int.casesOn (fun _=>N3) k
  (fun m=>⟨m,0,m⟩)
  (fun m=>let a:=Nat.succ m;⟨0,a,a⟩)
noncomputable def aWP (c:Nat)(f:jE):Ck:=
  @jE.rec (fun _=>Ck)
    (fun a b=> .atom (anq (aaq c a) (aaq c b)))
    (fun a b=> @N3.casesOn (fun _=>Ck) (aaq c a) fun h g j=>
      @N3.casesOn (fun _=>Ck) (aaq c b) fun l k m=>
        .atom (asx (Nat.succ (Nat.add h k)) (Nat.add g l) (Nat.succ (Nat.add j m))))
    (fun _ _ d e=> .alt d e)
    (fun _ _ d e=> .both d e)
    f
noncomputable def awZ (a:Nat)(t:RArray jE):RArray Ck:=
 @RArray.rec jE (fun _=>RArray Ck)
  (fun f=> .leaf (aWP a f))
  (fun k _ _ b c=> .branch k b c)
  t
noncomputable def f9k (a:Nat)(d:bPb):bid:=
 @bPb.casesOn (fun _=>bid) d fun e m=>⟨aaq a e,aaq a m⟩
noncomputable def epe (a:Nat)(ds:RArray bPb):RArray bid:=
 @RArray.rec bPb (fun _=>RArray bid)
  (fun d=> .leaf (f9k a d))
  (fun k _ _ b c=> .branch k b c)
  ds
noncomputable def anp {α:Type}(t:RArray α)(i:Nat):α:=
 @RArray.rec α (fun _=>α)
  (fun x=>x)
  (fun k _ _ a b=> @Bool.casesOn (fun _=>α) (Nat.blt i k) b a)
  t
noncomputable def Sy {α:Type}(t:RArray α)(i:Nat):α:=
 @Nat.casesOn (fun _=>α) i (anp t 0) (fun j=>anp t (Nat.succ j))
noncomputable def aaB {α:Type}(t:RArray α)(i:Nat)(v:α):RArray α:=
 @RArray.rec α (fun _=>RArray α)
  (fun _=> .leaf v)
  (fun k a b c d=> @Bool.casesOn (fun _=>RArray α) (Nat.blt i k) (.branch k a d) (.branch k c b))
  t
noncomputable def aa9 (s:Bool)(a:Ck):Ck:=
 @Ck.casesOn (fun _=>Ck) a
  (fun v=> .atom v)
  (fun l r=> @Bool.casesOn (fun _=>Ck) s l r)
  (fun l r=> .both l r)
noncomputable def ayh (a:Ck):OB:=
 @Ck.casesOn (fun _=>OB) a
  (fun v=>v)
  (fun _ _=>⟨false,0,0⟩)
  (fun _ _=>⟨false,0,0⟩)
noncomputable def aui (a p b r:Nat):Bool:=
 Nat.ble (Nat.succ b) p && Nat.ble (Nat.succ (Nat.add r p)) (Nat.add b a)
def akt(v:OB):Code:=
 ⟨if v.neg then -(v.mag:Int) else (v.mag:Int),(v.rad:Int)⟩
def aiM(x:N3):Code:=
 ⟨(x.p:Int)-(x.n:Int),(x.r:Int)⟩
def abL(base:ℤ)(c:Context):Ck->Prop
 | .atom v=>Can base c (akt v)
 | .alt l r=>abL base c l\/abL base c r
 | .both l r=>abL base c l/\abL base c r
def abX(base:ℤ)(c:Context):RArray Ck->Prop
 | .leaf v=>abL base c v
 | .branch _ a b=>abX base c a/\abX base c b
def ctd(base:ℤ)(c:Context)(a:bid):Prop:=
 ∃ (fe fm:axx),
  aew base (aiM a.e) fe/\aew base (aiM a.m) fm /\
  0 < fm (DJ c)/\fm (DJ c)∣fe (DJ c)
def cte(base:ℤ)(c:Context):RArray bid->Prop
 | .leaf ed=>ctd base c ed
 | .branch _ a b=>cte base c a/\cte base c b
lemma bhA(p n r:Nat):akt (asx p n r)=⟨(p:Int)-(n:Int),(r:Int)⟩ := by
  unfold asx akt
  by_cases h:n<=p
  · have a:Nat.ble n p=true:=Nat.ble_eq.mpr h
    rw[a];simp;omega
  · have a:Nat.ble n p=false:=by
      cases hc:Nat.ble n p with
      | false=>rfl
      | true=>exact absurd (Nat.ble_eq.mp hc) h
    rw[a];simp;omega
lemma blZ(a b:N3):
  akt (anq a b)=diff (aiM a) (aiM b):=by
 cases a with
 | mk ap an ar=>
  cases b with
  | mk bp bn br=>
   change akt (asx (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br))=_
   rw[bhA]
   simp only[diff,aiM,Nat.add_eq,Nat.cast_add]
   congr 1<;>ring
lemma byC(k:Int):aiM (apo k)=atom k:=by
 cases k with
 | ofNat m=>simp[apo,aiM,atom]
 | negSucc m=>
  simp only[apo,aiM,atom,Nat.cast_zero,zero_sub]
  rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
  congr 1<;>(push_cast;ring)
lemma bFG(k:Int)(x:N3):aiM (aRc k x)=mul k (aiM x):=by
 cases x with
 | mk xp xn xr=>
  cases k with
  | ofNat m=>
   simp only[aRc,aiM,mul,Nat.mul_eq,Nat.cast_mul,Int.ofNat_eq_coe,
    abs_of_nonneg (Int.natCast_nonneg m)]
   congr 1<;>ring
  | negSucc m=>
   simp only[aRc,aiM,mul,Nat.mul_eq,Nat.cast_mul]
   rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
   congr 1<;>(push_cast;ring)
lemma cPD(a i:Nat):aaq a (.var i)=⟨Nat.shiftLeft 1 (Nat.mul a (Nat.succ i)),0,1⟩ := rfl
lemma cPA(c:Nat)(a b:Expr):aaq c (.add a b)=
    @N3.casesOn (fun _=>N3) (aaq c a) (fun e d f=>
      @N3.casesOn (fun _=>N3) (aaq c b) fun h g j=>
        ⟨Nat.add e h,Nat.add d g,Nat.add f j⟩):=rfl
lemma cPC(c:Nat)(a b:Expr):aaq c (.sub a b)=
    @N3.casesOn (fun _=>N3) (aaq c a) (fun e d f=>
      @N3.casesOn (fun _=>N3) (aaq c b) fun h g j=>
        ⟨Nat.add e g,Nat.add d h,Nat.add f j⟩):=rfl
lemma cPB(b:Nat)(a:Expr):aaq b (.neg a)=
 @N3.casesOn (fun _=>N3) (aaq b a) (fun d c e=>⟨c,d,e⟩):=rfl
lemma cPi(b:Nat)(k:Int)(a:Expr):aaq b (.mulL k a)=aRc k (aaq b a):=rfl
lemma cPj(b:Nat)(a:Expr)(k:Int):aaq b (.mulR a k)=aRc k (aaq b a):=rfl
lemma bW5(k:Nat):((Nat.shiftLeft 1 k:Nat):Int)=(2:Int)^k:=by
 change (((1 <<< k:Nat):Int))=(2:Int)^k
 rw[Nat.shiftLeft_eq,one_mul,Nat.cast_pow];rfl
lemma alv(c:Nat): ∀ (e:Expr),aiM (aaq c e)=encode ((2:Int)^c) e
 | .num k=>byC k
 | .var i=>by
  rw[cPD]
  simp only[aiM,encode,coeff,Nat.cast_zero,sub_zero]
  congr 1
  rw[bW5, <- pow_mul];rfl
 | .add a b=>by
  have d:=alv c a;have f:=alv c b
  rw[cPA]
  cases h1:aaq c a;cases h2:aaq c b
  rw[h1] at d;rw[h2] at f
  simp only[encode,inc,aiM,Nat.add_eq,Nat.cast_add] at d f ⊢
  rw[<- d, <- f];congr 1<;>ring
 | .sub a b=>by
  have d:=alv c a;have f:=alv c b
  rw[cPC]
  cases h1:aaq c a;cases h2:aaq c b
  rw[h1] at d;rw[h2] at f
  simp only[encode,diff,aiM,Nat.add_eq,Nat.cast_add] at d f ⊢
  rw[<- d, <- f];congr 1<;>ring
 | .neg a=>by
  have d:=alv c a
  rw[cPB]
  cases h1:aaq c a;rw[h1] at d
  simp only[encode,mul,aiM,abs_neg,abs_one,one_mul,neg_one_mul] at d ⊢
  rw[<- d];congr 1<;>ring
 | .mulL k a=>by
  rw[cPi,bFG,alv c a];rfl
 | .mulR a k=>by
  rw[cPj,bFG,alv c a];rfl
lemma aEN(d:Nat){c:Context}:
    ∀ {f:jE},seen c f->abL ((2:Int)^d) c (aWP d f)
  | .le a b,h=>by
    change Can ((2:Int)^d) c (akt (anq (aaq d a) (aaq d b)))
    rw[blZ,alv,alv]
    refine⟨_,azg (aLs _ a) (aLs _ b), ?_⟩
    rw[denote_eq,denote_eq];exact sub_nonpos.mpr h
  | .lt a b,h=>by
    have p:=alv d a;have q:=alv d b
    show abL ((2:Int)^d) c (@N3.casesOn (fun _=>Ck) (aaq d a) fun g e j=>
      @N3.casesOn (fun _=>Ck) (aaq d b) fun m k n=>
        .atom (asx (Nat.succ (Nat.add g k)) (Nat.add e m) (Nat.succ (Nat.add j n))))
    cases h1:aaq d a with
    | mk g e j=>
      cases h2:aaq d b with
      | mk m k n=>
        rw[h1] at p;rw[h2] at q
        change Can ((2:Int)^d) c (akt (asx (Nat.succ (Nat.add g k)) (Nat.add e m) (Nat.succ (Nat.add j n))))
        rw[bhA]
        have s:aew ((2:Int)^d) (inc (diff (encode ((2:Int)^d) a) (encode ((2:Int)^d) b)) (atom 1))
            (fun x=>(form a x-form b x)+1*x 0):=
          b1W (azg (aLs _ a) (aLs _ b)) (aDN _ 1)
        refine⟨fun x=>(form a x-form b x)+1*x 0, ?_, ?_⟩
        · convert s using 1
          rw[<- p, <- q]
          simp only[inc,diff,atom,aiM,Nat.add_eq,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
          have o: |(1:Int)| = 1:=by decide
          congr 1<;>linarith[o]
        · simp only[DJ,mul_one,denote_eq]
          have:a.denote c < b.denote c:=h
          omega
  | .alt l r,h=>h.imp (aEN d) (aEN d)
  | .both l r,h=>⟨aEN d h.1,aEN d h.2⟩
lemma aF1(d:Nat){c:Context}:
  ∀ {t:RArray jE},present c t->abX ((2:Int)^d) c (awZ d t)
 | .leaf f,h=>aEN d h
 | .branch _ a b,h=>⟨aF1 d h.1,aF1 d h.2⟩
lemma iov(a:Nat){c:Context}{d:bPb}(h:fS3 c d):
    ctd ((2:Int)^a) c (f9k a d):=by
  refine⟨form d.e,form d.m, ?_, ?_, ?_, ?_⟩
  · change aew ((2:Int)^a) (aiM (aaq a d.e)) (form d.e)
    rw[alv];exact aLs _ d.e
  · change aew ((2:Int)^a) (aiM (aaq a d.m)) (form d.m)
    rw[alv];exact aLs _ d.m
  ·rw[denote_eq];exact h.1
  ·rw[denote_eq,denote_eq];exact h.2
lemma elA(e:Nat){c:Context}:
  ∀ {ds:RArray bPb},dzH c ds->cte ((2:Int)^e) c (epe e ds)
 | .leaf d,h=>iov e h
 | .branch _ a b,h=>⟨elA e h.1,elA e h.2⟩
lemma aOL{base:ℤ}{c:Context}: ∀ {t:RArray Ck},abX base c t -> ∀ i,abL base c (anp t i)
 | .leaf _,h,_=>h
 | .branch _ _ _,h,i=>by
  show abL base c (@Bool.casesOn (fun _=>Ck) (Nat.blt i _) (anp _ i) (anp _ i))
  cases Nat.blt i _
  ·exact aOL h.2 i
  ·exact aOL h.1 i
lemma cRQ{α:Type}(t:RArray α)(i:Nat):Sy t i=anp t i:=by
 cases i<;>rfl
lemma axt{base:ℤ}{c:Context}{t:RArray Ck}(h:abX base c t)(i:Nat):
  abL base c (Sy t i):=by
 rw[cRQ];exact aOL h i
lemma erh{base:ℤ}{c:Context}: ∀ {ds:RArray bid},cte base c ds -> ∀ i,ctd base c (anp ds i)
 | .leaf _,h,_=>h
 | .branch _ _ _,h,i=>by
  show ctd base c (@Bool.casesOn (fun _=>bid) (Nat.blt i _) (anp _ i) (anp _ i))
  cases Nat.blt i _
  ·exact erh h.2 i
  ·exact erh h.1 i
lemma iBg{base:ℤ}{c:Context}{ds:RArray bid}(h:cte base c ds)(i:Nat):
  ctd base c (Sy ds i):=by
 rw[cRQ];exact erh h i
lemma apF{base:ℤ}{c:Context}: ∀ {t:RArray Ck},abX base c t ->
  ∀ (i:Nat){v:Ck},abL base c v->abX base c (aaB t i v)
 | .leaf _,_,_,_,hv=>hv
 | .branch k a b,h,i,v,hv=>by
  show abX base c (@Bool.casesOn (fun _=>RArray Ck) (Nat.blt i k) (.branch k a (aaB b i v)) (.branch k (aaB a i v) b))
  cases Nat.blt i k
  ·exact⟨h.1,apF h.2 i hv⟩
  ·exact⟨apF h.1 i hv,h.2⟩
lemma aZh{base:ℤ}{c:Context}{a:Ck}(h:abL base c a):
  abL base c (aa9 false a)\/abL base c (aa9 true a):=by
 cases a with
 | atom _=>exact Or.inl h
 | alt _ _=>exact h
 | both _ _=>exact Or.inl h
lemma byr{base:ℤ}{c:Context}{a:Ck}(h:abL base c a):
  Can base c (akt (ayh a)):=by
 cases a with
 | atom _=>exact h
 | alt _ _=>exact aqO base c
 | both _ _=>exact aqO base c
lemma bss{base:ℤ}(c:Context)(b:N3)(d:axx)(a:aew base (aiM b) d)(k:Int):
    Can base c (akt (anq b (apo k))) \/
    Can base c (akt (anq (apo (Int.add k 1)) b)):=by
  rw[blZ,blZ,byC,byC]
  rcases le_or_gt (d (DJ c)) k with h | h
  · left
    refine⟨_,azg a (aDN base k), ?_⟩
    simp only[DJ,mul_one];omega
  · right
    refine⟨_,azg (aDN base (Int.add k 1)) a, ?_⟩
    simp only[DJ,mul_one];change (k+1)-d (DJ c)<=0;omega
lemma iFD{base:ℤ}{c:Context}{a:bid}(f:ctd base c a)(k:Int):
    Can base c (akt (anq a.e (aRc k a.m))) \/
    Can base c (akt (anq (aRc (Int.add k 1) a.m) a.e)):=by
  obtain⟨fe,fm,hfe,hfm,hpos,q,hq⟩ := f
  rw[blZ,blZ,bFG,bFG]
  rcases le_or_gt q k with d | g
  · left
    refine⟨_,azg hfe (bny k hfm), ?_⟩
    have h:fm (DJ c)*q<=fm (DJ c)*k:=mul_le_mul_of_nonneg_left d hpos.le
    rw[hq];linarith
  · right
    refine⟨_,azg (bny (Int.add k 1) hfm) hfe, ?_⟩
    have b:Int.add k 1<=q:=by change k+1<=q;omega
    have h:fm (DJ c)*Int.add k 1<=fm (DJ c)*q:=mul_le_mul_of_nonneg_left b hpos.le
    rw[hq];linarith
lemma aIr{a:Nat}{c:Context}{p b r:Nat}
  (e:0 < (a:ℤ))(f:Can (a:ℤ) c ⟨(p:Int)-b,r⟩)
  (d:aui a p b r=true):False:=by
 unfold aui at d
 simp only[Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at d
 apply SK e f
 ·dsimp only;omega
 ·dsimp only;omega
lemma aMW{base:ℤ}{c:Context}{p neg r a:Nat}{v:OB}
    (d:Can base c ⟨(p:Int)-neg,r⟩)(g:Can base c (akt v)):
    (v.neg=false->Can base c ⟨((Nat.add p (Nat.mul a v.mag):Nat):Int)-neg,(Nat.add r (Nat.mul a v.rad):Nat)⟩) /\
    (v.neg=true->Can base c ⟨(p:Int)-(Nat.add neg (Nat.mul a v.mag):Nat),(Nat.add r (Nat.mul a v.rad):Nat)⟩):=by
  have b:=combine a g d
  constructor
  · intro e
    convert b using 1
    simp only[inc,mul,akt,e,Bool.false_eq_true, ↓reduceIte,Nat.add_eq,Nat.mul_eq,
      Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1<;>ring
  · intro f
    convert b using 1
    simp only[inc,mul,akt,f, ↓reduceIte,Nat.add_eq,Nat.mul_eq,
      Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1<;>ring
inductive aiP where
 | vsum:Nat->Nat->aiP
 | sum2:Nat->Nat->aiP
 | stepU:Nat->aiP->aiP->aiP
 | unpU:Nat->aiP->aiP
 | cutVU:Nat->Int->aiP->aiP->aiP
 | cutEU:Expr->Int->aiP->aiP->aiP
 | divU:Nat->Int->aiP->aiP->aiP
noncomputable def aoL (h:Ck):RArray Ck->Nat->Nat->RArray Ck×Nat:=
  @Ck.rec (fun _=>RArray Ck->Nat->Nat->RArray Ck×Nat)
    (fun v b a c=>(aaB b a (.atom v),c))
    (fun l r _ _ b a c=>(aaB b a (.alt l r),c))
    (fun _ _ e f b a c=>
      @Prod.casesOn (RArray Ck) Nat (fun _=>RArray Ck×Nat)
        (e b a (Nat.add c 1)) fun d g=>
        f d c g)
    h
noncomputable def aW7 (a:Nat)(b:RArray Ck)(i j:Nat):Bool:=
  @OB.casesOn (fun _=>Bool) (ayh (Sy b i)) fun h c e=>
    @OB.casesOn (fun _=>Bool) (ayh (Sy b j)) fun g d f=>
      @Bool.casesOn (fun _=>Bool) h
        (@Bool.casesOn (fun _=>Bool) g
          (aui a (Nat.add c d) 0 (Nat.add e f))
          (aui a c d (Nat.add e f)))
        (@Bool.casesOn (fun _=>Bool) g
          (aui a d c (Nat.add e f))
          false)
noncomputable def aDK (e:Nat)(f:RArray Ck)(n:Nat):
    Nat->Nat->Nat->Nat->Bool:=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Bool)
    (fun _ p c r=>aui e p c r)
    (fun _ k d p c r=>
      let g:=Nat.land d 127
      @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land d 128) 0)
        (let q:=Nat.land (Nat.shiftRight d 8) 63
         let o:=Nat.mul q 8
         let m:=Nat.shiftRight d 14
         let a:=Nat.land m (Nat.sub (Nat.shiftLeft 1 o) 1)
         let b:=Nat.shiftRight m o
         @OB.casesOn (fun _=>Bool) (ayh (Sy f g)) fun l h j=>
           @Bool.casesOn (fun _=>Bool) l
             (k b (Nat.add p (Nat.mul a h)) c (Nat.add r (Nat.mul a j)))
             (k b p (Nat.add c (Nat.mul a h)) (Nat.add r (Nat.mul a j))))
        (let a:=Nat.land (Nat.shiftRight d 8) 255
         let b:=Nat.shiftRight d 16
         @OB.casesOn (fun _=>Bool) (ayh (Sy f g)) fun l h j=>
           @Bool.casesOn (fun _=>Bool) l
             (k b (Nat.add p (Nat.mul a h)) c (Nat.add r (Nat.mul a j)))
             (k b p (Nat.add c (Nat.mul a h)) (Nat.add r (Nat.mul a j)))))
    n
noncomputable def aDW (l h:Nat)(o:RArray bid)(p:aiP):
    RArray Ck->Nat->Bool:=
  @aiP.rec (fun _=>RArray Ck->Nat->Bool)
    (fun n k a _=>aDK h a n k 0 0 0)
    (fun i j a _=>aW7 h a i j)
    (fun i _ _ f g a c=>
      let m:=Sy a i
      (@Prod.casesOn (RArray Ck) Nat (fun _=>Bool)
        (aoL (aa9 false m) a i c) fun u z=>f u z) &&
      (@Prod.casesOn (RArray Ck) Nat (fun _=>Bool)
        (aoL (aa9 true m) a i c) fun w A=>g w A))
    (fun i _ x a c=>
      let m:=Sy a i
      @Prod.casesOn (RArray Ck) Nat (fun _=>Bool)
        (aoL m a i c) fun t y=>x t y)
    (fun v k _ _ f g a c=>
      let q:N3:=⟨Nat.shiftLeft 1 (Nat.mul l (Nat.succ v)),0,1⟩
      let b:=Nat.add c 1
      f (aaB a c (.atom (anq q (apo k)))) b &&
      g (aaB a c (.atom (anq (apo (Int.add k 1)) q))) b)
    (fun e k _ _ f g a c=>
      let q:=aaq l e
      let b:=Nat.add c 1
      f (aaB a c (.atom (anq q (apo k)))) b &&
      g (aaB a c (.atom (anq (apo (Int.add k 1)) q))) b)
    (fun d k _ _ f g a c=>
      let b:=Nat.add c 1
      @bid.casesOn (fun _=>Bool) (Sy o d) fun r s=>
        f (aaB a c (.atom (anq r (aRc k s)))) b &&
        g (aaB a c (.atom (anq (aRc (Int.add k 1) s) r))) b)
    p
lemma aSA{base:ℤ}{c:Context}:
    ∀ (ef:Ck)(cur:RArray Ck)(agh nf:Nat),
      abX base c cur->abL base c ef->abX base c (aoL ef cur agh nf).1
  | .atom _,cur,agh,_,h1,h=>apF h1 agh h
  | .alt _ _,cur,agh,_,h1,h=>apF h1 agh h
  | .both a b,cur,agh,nf,h1,h=>by
    change abX base c
      (@Prod.casesOn (RArray Ck) Nat (fun _=>RArray Ck×Nat)
        (aoL a cur agh (Nat.add nf 1)) fun d e=>
        aoL b d nf e).1
    have f:=aSA a cur agh (Nat.add nf 1) h1 h.1
    cases heq:aoL a cur agh (Nat.add nf 1) with
    | mk d e=>
      rw[heq] at f
      exact aSA b d nf e f h.2
lemma cbs{a:Nat}{c:Context}{d:RArray Ck}
  (f:0 < (a:ℤ))(h1:abX (a:ℤ) c d)(i j:Nat)
  (h:aW7 a d i j=true):False:=by
 have g:=byr (axt h1 i)
 have k:=byr (axt h1 j)
 unfold aW7 at h
 cases hvi:ayh (Sy d i) with
 | mk n1 m1 r1=>
  cases hvj:ayh (Sy d j) with
  | mk n2 m2 r2=>
   rw[hvi] at g h
   rw[hvj] at k h
   have b:=combine 1 k (combine 1 g (aqO (a:ℤ) c))
   cases n1 with
   | false=>
    cases n2 with
    | false=>
     have e:Can (a:ℤ) c ⟨((Nat.add m1 m2:Nat):Int)-(0:Nat),(Nat.add r1 r2:Nat)⟩ := by
      convert b using 1
      simp only[inc,mul,akt,Bool.false_eq_true, ↓reduceIte,Nat.add_eq,
       Nat.cast_add,Nat.cast_zero,abs_of_nonneg (Int.natCast_nonneg 1)]
      congr 1<;>ring
     exact aIr f e h
    | true=>
     have e:Can (a:ℤ) c ⟨(m1:Int)-(m2:Nat),(Nat.add r1 r2:Nat)⟩ := by
      convert b using 1
      simp only[inc,mul,akt,Bool.false_eq_true, ↓reduceIte,Nat.add_eq,
       Nat.cast_add,abs_of_nonneg (Int.natCast_nonneg 1)]
      congr 1<;>ring
     exact aIr f e h
   | true=>
    cases n2 with
    | false=>
     have e:Can (a:ℤ) c ⟨(m2:Int)-(m1:Nat),(Nat.add r1 r2:Nat)⟩ := by
      convert b using 1
      simp only[inc,mul,akt,Bool.false_eq_true, ↓reduceIte,Nat.add_eq,
       Nat.cast_add,abs_of_nonneg (Int.natCast_nonneg 1)]
      congr 1<;>ring
     exact aIr f e h
    | true=>cases h
lemma bYb{b:Nat}{c:Context}{g:RArray Ck}
    (n f p e r a:Nat)(j:Ck)
    (k:abL (b:ℤ) c j)(s:Can (b:ℤ) c ⟨(p:Int)-e,r⟩)
    (q: ∀ (rem0 p0 neg0 r0:Nat),Can (b:ℤ) c ⟨(p0:Int)-neg0,r0⟩ ->
      aDK b g n rem0 p0 neg0 r0=true->False)
    (h:(@OB.casesOn (fun _=>Bool) (ayh j) fun m l o=>
      @Bool.casesOn (fun _=>Bool) m
        (aDK b g n f (Nat.add p (Nat.mul a l)) e (Nat.add r (Nat.mul a o)))
        (aDK b g n f p (Nat.add e (Nat.mul a l)) (Nat.add r (Nat.mul a o))))=true):
    False:=by
  have t:=byr k
  have d:= @aMW (b:ℤ) c p e r a (ayh j) s t
  cases hv:ayh j with
  | mk m l o=>
    rw[hv] at h d
    cases m with
    | false=>exact q _ _ _ _ (d.1 rfl) h
    | true=>exact q _ _ _ _ (d.2 rfl) h
lemma cO9(b:Nat)(d:RArray Ck)(n e p f r:Nat):
    aDK b d (n+1) e p f r=
      let g:=Nat.land e 127
      @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land e 128) 0)
        (let o:=Nat.land (Nat.shiftRight e 8) 63
         let m:=Nat.mul o 8
         let l:=Nat.shiftRight e 14
         let a:=Nat.land l (Nat.sub (Nat.shiftLeft 1 m) 1)
         let c:=Nat.shiftRight l m
         @OB.casesOn (fun _=>Bool) (ayh (Sy d g)) fun k h j=>
           @Bool.casesOn (fun _=>Bool) k
             (aDK b d n c (Nat.add p (Nat.mul a h)) f (Nat.add r (Nat.mul a j)))
             (aDK b d n c p (Nat.add f (Nat.mul a h)) (Nat.add r (Nat.mul a j))))
        (let a:=Nat.land (Nat.shiftRight e 8) 255
         let c:=Nat.shiftRight e 16
         @OB.casesOn (fun _=>Bool) (ayh (Sy d g)) fun k h j=>
           @Bool.casesOn (fun _=>Bool) k
             (aDK b d n c (Nat.add p (Nat.mul a h)) f (Nat.add r (Nat.mul a j)))
             (aDK b d n c p (Nat.add f (Nat.mul a h)) (Nat.add r (Nat.mul a j)))):=rfl
lemma byj{a:Nat}{c:Context}{b:RArray Ck}
  (d:0 < (a:ℤ))(h1:abX (a:ℤ) c b):
  ∀ (n rem p neg r:Nat),Can (a:ℤ) c ⟨(p:Int)-neg,r⟩ ->
   aDK a b n rem p neg r=true->False
 | 0,_,p,neg,r,hc,h=>aIr d hc h
 | n+1,rem,p,neg,r,hc,h=>by
  rw[cO9] at h
  cases hflg:Nat.beq (Nat.land rem 128) 0 with
  | false=>
   rw[hflg] at h
   exact bYb n _ p neg r _ (Sy b (Nat.land rem 127))
    (axt h1 _) hc (byj d h1 n) h
  | true=>
   rw[hflg] at h
   exact bYb n _ p neg r _ (Sy b (Nat.land rem 127))
    (axt h1 _) hc (byj d h1 n) h
lemma aIv(a b:Nat)(g:(b:ℤ)=(2:Int)^a)
    {c:Context}{f:RArray bid}(m:cte (b:ℤ) c f):
    ∀ (p:aiP)(cur:RArray Ck)(nf:Nat),
      abX (b:ℤ) c cur->aDW a b f p cur nf=true->False
  | .vsum n k,cur,_,h1,h=>by
    have C:0 < (b:ℤ):=by rw[g];positivity
    exact byj C h1 n k 0 0 0 (aqO _ c) h
  | .sum2 i j,cur,_,h1,h=>by
    have C:0 < (b:ℤ):=by rw[g];positivity
    exact cbs C h1 i j h
  | .stepU i l r,cur,nf,h1,h=>by
    change ((@Prod.casesOn (RArray Ck) Nat (fun _=>Bool)
        (aoL (aa9 false (Sy cur i)) cur i nf) fun y E=>aDW a b f l y E) &&
      (@Prod.casesOn (RArray Ck) Nat (fun _=>Bool)
        (aoL (aa9 true (Sy cur i)) cur i nf) fun z G=>aDW a b f r z G))=true at h
    rw[Bool.and_eq_true] at h
    rcases aZh (axt h1 i) with s | t
    · have o:=aSA (aa9 false (Sy cur i)) cur i nf h1 s
      cases hq:aoL (aa9 false (Sy cur i)) cur i nf with
      | mk y E=>
        rw[hq] at o h
        exact aIv a b g m l y E o h.1
    · have o:=aSA (aa9 true (Sy cur i)) cur i nf h1 t
      cases hq:aoL (aa9 true (Sy cur i)) cur i nf with
      | mk z G=>
        rw[hq] at o h
        exact aIv a b g m r z G o h.2
  | .unpU i p,cur,nf,h1,h=>by
    change (@Prod.casesOn (RArray Ck) Nat (fun _=>Bool)
        (aoL (Sy cur i) cur i nf) fun x D=>aDW a b f p x D)=true at h
    have o:=aSA (Sy cur i) cur i nf h1 (axt h1 i)
    cases hq:aoL (Sy cur i) cur i nf with
    | mk x D=>
      rw[hq] at o h
      exact aIv a b g m p x D o h
  | .cutVU v k l r,cur,nf,h1,h=>by
    let w:N3:=⟨Nat.shiftLeft 1 (Nat.mul a (Nat.succ v)),0,1⟩
    have q:aew (b:ℤ) (aiM w) (form (.var v)):=by
      rw[g]
      change aew ((2:Int)^a) (aiM (aaq a (.var v))) (form (.var v))
      rw[alv];exact aLs _ (.var v)
    change (aDW a b f l (aaB cur nf (.atom (anq w (apo k)))) (Nat.add nf 1) &&
      aDW a b f r (aaB cur nf (.atom (anq (apo (Int.add k 1)) w))) (Nat.add nf 1))=true at h
    rw[Bool.and_eq_true] at h
    rcases bss c w (form (.var v)) q k with s | t
    ·exact aIv a b g m l _ _ (apF h1 nf (v:= .atom _) s) h.1
    ·exact aIv a b g m r _ _ (apF h1 nf (v:= .atom _) t) h.2
  | .cutEU e k l r,cur,nf,h1,h=>by
    have q:aew (b:ℤ) (aiM (aaq a e)) (form e):=by
      rw[g,alv];exact aLs _ e
    change (aDW a b f l (aaB cur nf (.atom (anq (aaq a e) (apo k)))) (Nat.add nf 1) &&
      aDW a b f r (aaB cur nf (.atom (anq (apo (Int.add k 1)) (aaq a e)))) (Nat.add nf 1))=true at h
    rw[Bool.and_eq_true] at h
    rcases bss c (aaq a e) (form e) q k with s | t
    ·exact aIv a b g m l _ _ (apF h1 nf (v:= .atom _) s) h.1
    ·exact aIv a b g m r _ _ (apF h1 nf (v:= .atom _) t) h.2
  | .divU d k l r,cur,nf,h1,h=>by
    have u:=iBg m d
    change (@bid.casesOn (fun _=>Bool) (Sy f d) fun A B=>
      aDW a b f l (aaB cur nf (.atom (anq A (aRc k B)))) (Nat.add nf 1) &&
      aDW a b f r (aaB cur nf (.atom (anq (aRc (Int.add k 1) B) A))) (Nat.add nf 1))=true at h
    cases heqd:Sy f d with
    | mk A B=>
      rw[heqd] at h u
      rw[Bool.and_eq_true] at h
      rcases iFD u k with s | t
      ·exact aIv a b g m l _ _ (apF h1 nf (v:= .atom _) s) h.1
      ·exact aIv a b g m r _ _ (apF h1 nf (v:= .atom _) t) h.2
lemma iIm(a:Nat)(c:Context)(t:RArray jE)(ds:RArray bPb)
    (p:aiP)(e:Nat)(h:present c t)(f:dzH c ds)
    (d:aDW a (Nat.shiftLeft 1 a) (epe a ds) p (awZ a t) e=true):False:=by
  have b:((Nat.shiftLeft 1 a:Nat):ℤ)=(2:Int)^a:=bW5 a
  exact aIv a (Nat.shiftLeft 1 a) b (by rw[b];exact elA a f) p
    (awZ a t) e (by rw[b];exact aF1 a h) d
lemma iB4(a:Nat)(c:Context)(t:RArray jE)
  (p:aiP)(d:Nat)(h:present c t)
  (b:aDW a (Nat.shiftLeft 1 a) (epe a (.leaf ⟨.num 0, .num 1⟩)) p (awZ a t) d=true):False:=
 iIm a c t (.leaf ⟨.num 0, .num 1⟩) p d h ⟨Int.zero_lt_one,Int.one_dvd _⟩ b
end ProximityPrize.SubmissionBinaryLower.csI
namespace ProximityPrize.SubmissionBinaryLower.csI.F
open ProximityPrize.SubmissionBinaryLower.csI
open Int.Internal.Linear
open Lean (RArray)
noncomputable section
abbrev _L{α:Type}:= @RArray.leaf α
abbrev _B{α:Type}:= @RArray.branch α
abbrev _n:=Expr.num
abbrev _v:=Expr.var
abbrev _a:=Expr.add
abbrev _s:=Expr.sub
abbrev _m:=Expr.mulL
abbrev _g:=Expr.neg
abbrev jJ:=jE.le
abbrev _lt:=jE.lt
abbrev _p(e:Expr):jE:= .le (.num 0) e
abbrev jQ:=jE.alt
abbrev Bp:=jE.both
abbrev _V:=aiP.vsum
abbrev _J:=aiP.stepU
abbrev _C:=aiP.cutVU
abbrev _E:=aiP.cutEU
abbrev Hc:=csI.iB4
end
end ProximityPrize.SubmissionBinaryLower.csI.F
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open ProximityPrize.SubmissionBinaryLower.csI.F
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
def oY.u4o:oY->ℤ
 | .three=> -13
 | .one=>28
 | .zero=>30
 | _=>0
private lemma l1N
  (a h o g b yd zd P t m yy zz N e k kr Di R Q x O sc d L:ℤ)
  (ha:0<=a)(hh:0<=h)(ho:0<=o)(hg:0<=g)(U:0<=b)
  (wc:0<=yd)(wd:0<=zd)(hP:0<=P)(wb:0<=t)(hm:0<=m)(v:m<=2*e)
  (I:yy=0\/yy=1)(C:a+h=2*o+yy)(E:o=2*N+zz)(G:e=o+2*g)
  (z:2*d-m=0\/2*d-m=1)(T:2*d<=k)
  (wa:(2*m<=e/\Di<=0)\/(e<=2*m/\Di<=2*m-e))
  (i:(d<=e-m/\d<=a+2*R)\/e-m-a=2*R)
  (V:g-R-L<=P)
  (W:(e-d-h<=0/\L=0)\/(0<=e-d-h/\2*L-(e-d-h)=0)\/(0<=e-d-h/\2*L-(e-d-h)=1))
  (w:P=N+2*t)
  (S:(t=g+zd/\g+zd<=b+yd)\/(t=b+yd/\b+yd<=g+zd)\/(g+zd=b+yd/\g+zd<=t))
  (s:Q=t+(R-b))(r:k=2*kr)
  (j:Di=-(o+2*Q))(n:x=N+t)(q:O=kr-2*x)
  (p:sc=k+R-b)
  (f H M:ℤ)(hH:16<=H)(y:0<=f)(l:b-H<=f)
  (c:4*M=zd+4*x+3*O-sc-zz)
  (D:(b=0/\zz=0)\/(b=0/\zz=1)\/(b=H/\zd=0/\zz=0)\/(2*H<=b/\zd=0/\zz=0))
  (F:16*M<=5*H\/6*H<=16*M):
  11*(b-R)<=3*k+30*x+6*zz+3*f+(0):=by
 suffices u:11*(b-R)-(3*k+30*x+6*zz+3*f)<=0 by linarith only[u]
 have J:0<=yy:=by rcases I with h | h<;>omega
 have K:yy<=1:=by rcases I with h | h<;>omega
 have A:0<=2*d-m:=by rcases z with h | h<;>omega
 have B:2*d-m<=1:=by rcases z with h | h<;>omega
 by_contra! _bad
 let _l0:=_V 13 Wp
 let UO:=_V 4 0x23801350125011c
 let _l2:=_V 14 0x133806370b31012e08270b1b03190b150b140310030f030a0b081e01
 let _l3:=_V 16 WK
 let _l4:=_V 16 WL
 let _l5:=_V 16 0x203802371631042e1628202716252c1b171916162c1517100c0f0c0a2c087801
 let _l6:=_V 16 0x2c380f371631022e0329102703260324161b16151c140610060f060a16083c01
 let _l7:=_V 21 WY
 let _l8:=_V 19 0x133546311630142f062e02283725281f211c461b14181a1542141210120f120a46081607b401
 let _l9:=_V 18 WM
 let _l10:=_V 18 WN
 let _l11:=_V 17 (iY WK 208 0x1237340100020007)
 let _l12:=_V 17 (iY WL 224 0x123634020007)
 let _l13:=_V 17 0x6e381b372c31082e1528402715251724581b2c1658152e142e10180f180a5808f001
 let _l14:=_V 16 0x2436162f042e4c273c252c1f161e261c011916180c1517100c0f0c0b0c027801
 let _l15:=_V 15 (iY Wp 66 0x98e004dcd0180000000000285400000054143404b43)
 let _l16:=_V 15 Wq
 let _l17:=_V 15 0x74380437212f062e012972272025421f201e211802142210120f120ab401
 let _l18:=_V 14 WZ
 let _l19:=_V 13 (iY Wp 193 0x1)
 let _l20:=_V 13 (iY Wp 96 0x340d0a180901240938021d3a0503)
 let _l21:=_V 22 0x168d8b8d404b02b4fe332030172f0a2e202c012c0aa85ca65894b87d58705c608058042829520122e101e0f1e0b01f60a0804b0281
 let _l22:=_V 22 WA
 let _l23:=_V 20 0x58381b37263426332631032f042e262a062903260324061f261b031832140c100c0f0c0a26087801
 let _l24:=_V 19 0x663827373c311030082e102b292809252324781b2c165815261410133610180f180a7808f001
 let _l25:=_V 19 W0
 let _l26:=_V 19 (iY W0 272 0x1)
 let _l27:=_V 18 (iY WM 240 0x7)
 let _l28:=_V 18 (iY WN 256 0x7)
 let _l29:=_V 18 0x24374c364c34162f042e4c2a3c252c1f151e011d261c1618011617100c0f0c0a4c027801
 let _l30:=_V 18 0x24364c34162f042e4c2a3c252c1f151e011d261c16180116581517100c0f0c0ba4027801
 let _l31:=_V 18 0x48379836983498332c2f082e982a7825581f2a1e4c1c011a2c182d10180f180a9802f001
 let _l32:=_V 17 0x24364c34162f042e4c2d26283c252c1f131a1f1916180c150c100c0f0c0b0c027801
 let _l33:=_V 15 (iY Wp 66 0x98e004dcd0040000000000285400000054143404b43)
 exact Hc 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L H) (_B 2 (_L P) (_L R))) (_B 4 (_L O) (_B 5 (_L a) (_L M)))) (_B 9 (_B 7 (_L f) (_B 8 (_L N) (_L d))) (_B 11 (_B 10 (_L Q) (_L g)) (_B 12 (_L b) (_L h))))) (_B 20 (_B 16 (_B 14 (_L k) (_B 15 (_L kr) (_L Di))) (_B 18 (_B 17 (_L m) (_L o)) (_B 19 (_L L) (_L sc)))) (_B 23 (_B 21 (_L e) (_B 22 (_L t) (_L x))) (_B 25 (_B 24 (_L yd) (_L yy)) (_B 26 (_L zd) (_L zz))))))
   (_B 29 (_B 14 (_B 7 (_B 3 (_B 1 (_L (jJ (_v 22) (_a (_v 7) (_v 21)))) (_B 2 (_L (jJ (_a (_v 7) (_v 21)) (_v 22))) (_L (jJ (_n 16) (_v 0))))) (_B 5 (_B 4 (_L (jJ (_v 19) (_s (_a (_v 13) (_v 2)) (_v 11)))) (_L (jJ (_s (_a (_v 13) (_v 2)) (_v 11)) (_v 19)))) (_B 6 (_L (jJ (_v 3) (_s (_v 14) (_m 2 (_v 22))))) (_L (jJ (_s (_v 14) (_m 2 (_v 22))) (_v 3)))))) (_B 10 (_B 8 (_L (_p (_v 4))) (_B 9 (_L (jJ (_v 1) (_a (_v 7) (_m 2 (_v 21))))) (_L (jJ (_a (_v 7) (_m 2 (_v 21))) (_v 1))))) (_B 12 (_B 11 (_L (_p (_v 6))) (_L (jJ (_s (_v 11) (_v 0)) (_v 6)))) (_B 13 (_L (jQ (Bp (Bp (jJ (_v 21) (_a (_v 10) (_v 25))) (jJ (_a (_v 10) (_v 25)) (_v 21))) (jJ (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23)))) (jQ (Bp (Bp (jJ (_v 21) (_a (_v 11) (_v 23))) (jJ (_a (_v 11) (_v 23)) (_v 21))) (jJ (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (Bp (Bp (jJ (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23))) (jJ (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (jJ (_a (_v 10) (_v 25)) (_v 21)))))) (_L (jJ (_v 13) (_m 2 (_v 14)))))))) (_B 21 (_B 17 (_B 15 (_L (jJ (_m 2 (_v 14)) (_v 13))) (_B 16 (_L (jJ (_m 2 (_v 8)) (_v 13))) (_L (_p (_s (_m 2 (_v 8)) (_v 16)))))) (_B 19 (_B 18 (_L (jJ (_s (_m 2 (_v 8)) (_v 16)) (_n 1))) (_L (jJ (_a (_v 4) (_v 12)) (_a (_m 2 (_v 17)) (_v 24))))) (_B 20 (_L (jJ (_a (_m 2 (_v 17)) (_v 24)) (_a (_v 4) (_v 12)))) (_L (_p (_v 10)))))) (_B 25 (_B 23 (_B 22 (_L (jQ (Bp (Bp (jJ (_v 11) (_n 0)) (jJ (_n 0) (_v 11))) (Bp (jJ (_v 26) (_n 0)) (jJ (_n 0) (_v 26)))) (jQ (Bp (Bp (jJ (_v 11) (_n 0)) (jJ (_n 0) (_v 11))) (Bp (jJ (_v 26) (_n 1)) (jJ (_n 1) (_v 26)))) (jQ (Bp (Bp (jJ (_v 11) (_v 0)) (jJ (_v 0) (_v 11))) (Bp (Bp (jJ (_v 25) (_n 0)) (jJ (_n 0) (_v 25))) (Bp (jJ (_v 26) (_n 0)) (jJ (_n 0) (_v 26))))) (Bp (jJ (_m 2 (_v 0)) (_v 11)) (Bp (Bp (jJ (_v 25) (_n 0)) (jJ (_n 0) (_v 25))) (Bp (jJ (_v 26) (_n 0)) (jJ (_n 0) (_v 26))))))))) (_L (_p (_v 12)))) (_B 24 (_L (jJ (_v 15) (_g (_a (_v 17) (_m 2 (_v 9)))))) (_L (jJ (_g (_a (_v 17) (_m 2 (_v 9)))) (_v 15))))) (_B 27 (_B 26 (_L (_p (_v 16))) (_L (jJ (_v 16) (_m 2 (_v 20))))) (_B 28 (_L (jJ (_s (_s (_v 10) (_v 2)) (_v 18)) (_v 1))) (_L (_p (_v 17)))))))) (_B 44 (_B 36 (_B 32 (_B 30 (_L (jQ (Bp (jJ (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 0)) (Bp (jJ (_v 18) (_n 0)) (jJ (_n 0) (_v 18)))) (jQ (Bp (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (Bp (jJ (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 0)) (jJ (_n 0) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12)))))) (Bp (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (Bp (jJ (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 1)) (jJ (_n 1) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))))))))) (_B 31 (_L (jQ (Bp (jJ (_v 8) (_s (_v 20) (_v 16))) (jJ (_v 8) (_a (_v 4) (_m 2 (_v 2))))) (Bp (jJ (_s (_s (_v 20) (_v 16)) (_v 4)) (_m 2 (_v 2))) (jJ (_m 2 (_v 2)) (_s (_s (_v 20) (_v 16)) (_v 4)))))) (_L (jJ (_v 9) (_a (_v 21) (_s (_v 2) (_v 11))))))) (_B 34 (_B 33 (_L (jJ (_a (_v 21) (_s (_v 2) (_v 11))) (_v 9))) (_L (jJ (_m 4 (_v 5)) (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26))))) (_B 35 (_L (jJ (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)) (_m 4 (_v 5)))) (_L (jQ (jJ (_m 16 (_v 5)) (_m 5 (_v 0))) (jJ (_m 6 (_v 0)) (_m 16 (_v 5)))))))) (_B 40 (_B 38 (_B 37 (_L (jQ (Bp (jJ (_m 2 (_v 16)) (_v 20)) (jJ (_v 15) (_n 0))) (Bp (jJ (_v 20) (_m 2 (_v 16))) (jJ (_v 15) (_s (_m 2 (_v 16)) (_v 20)))))) (_L (jJ (_v 17) (_a (_m 2 (_v 7)) (_v 26))))) (_B 39 (_L (jJ (_a (_m 2 (_v 7)) (_v 26)) (_v 17))) (_L (_p (_v 21))))) (_B 42 (_B 41 (_L (jJ (_v 20) (_a (_v 17) (_m 2 (_v 10))))) (_L (jJ (_a (_v 17) (_m 2 (_v 10))) (_v 20)))) (_B 43 (_L (_p (_v 23))) (_L (_p (_v 24))))))) (_B 51 (_B 47 (_B 45 (_L (jJ (_v 24) (_n 1))) (_B 46 (_L (_p (_v 25))) (_L (_lt (_n 0) (_s (_m 11 (_s (_v 11) (_v 2))) (_a (_a (_a (_m 3 (_v 13)) (_m 30 (_v 22))) (_m 6 (_v 26))) (_m 3 (_v 6)))))))) (_B 49 (_B 48 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 50 (_L (_p (_n 0))) (_L (_p (_n 0)))))) (_B 55 (_B 53 (_B 52 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 54 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 57 (_B 56 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 58 (_L (_p (_n 0))) (_L (_p (_n 0)))))))))
   (_J 36 (_J 30 (_J 29 (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l2) (_J 21 _l19 (_V 17 0x24364c34162f042e4c2d26283c252c1f261e451916180c151f100c0f0c0b0c027801)))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l2) (_J 21 _l3 _l4))) (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l2) (_J 21 _l11 _l12))))) (_J 29 (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l20) (_J 21 _l19 _l32))) (_J 12 (_J 21 (_V 19 0x22354c342631062f082e4c2a262852250c1f261c4c1b2b19061826162b10180f180a4c08f001) (_J 21 (_C 7 (-1) UO _l5) (_J 21 _l3 _l4))) (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l15) (_J 21 _l11 _l12))))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l33) (_J 21 _l19 _l32))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l20) (_J 21 _l3 _l4))) (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l15) (_J 21 _l11 _l12))))))) (_J 29 (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l2) (_J 21 _l9 _l10))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l2) (_J 21 (_V 20 W8) (_V 20 W9)))) (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l2) (_J 21 (_V 21 (iY W8 286 0x6c3788017c020007)) (_V 21 (iY W9 330 0x6c36f4020007))))))) (_J 29 (_J 12 (_J 21 (_V 16 (iY Wq 59 0x486ad002000000000014341a207472024e00720a00004e001)) (_J 21 (_C 7 (-1) UO _l5) (_J 21 _l9 _l10))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l5) (_J 21 _l3 _l4))) (_J 21 (_V 16 (iY Wq 59 0x486ad00c000000000014341a207472024e00720a00004e001)) (_J 21 (_C 7 (-1) UO _l5) (_J 21 _l27 _l28))))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l33) (_J 21 _l9 _l10))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l20) (_J 21 _l3 _l4))) (_J 21 _l0 (_J 21 (_C 7 (-1) UO _l15) (_J 21 _l27 _l28)))))))) (_J 30 (_J 29 (_J 12 (_J 21 _l18 (_J 21 (_C 7 (-1) UO _l6) (_J 21 (_V 14 _hc) _l14))) (_J 12 (_J 21 (_V 19 0x22354c344c31062f082e4c2a52250c1f4c1c4c1b031a0f1906184c141810180f180a4c08f001) (_J 21 (_C 7 (-1) UO _l6) (_J 21 (_V 17 0x24374c364c34162f042e4c2a3c252c1f161e261c0119161817100c0f0c0a4c027801) (_V 17 0x24364c34162f042e4c2a3c252c1f161e261c01191618581517100c0f0c0ba4027801)))) (_J 21 _l18 (_J 21 (_C 7 (-1) UO _l23) (_J 21 (_V 20 Wt) (_V 20 (kS Wt 129 0xeaac858fad03e3ee4dc791c583d842fb9c335f6b94657ddc8c48efee71 32 0x400000e7))))))) (_J 29 (_J 12 (_J 21 _l18 (_J 21 (_C 7 (-1) UO _l13) (_J 21 (_V 15 (iY Wq 225 0x1)) _l14))) (_J 12 (_J 21 (_V 16 (iY WZ 160 0x98364835d00100000000000d)) (_J 21 (_C 7 (-1) UO _l13) (_J 21 _l29 _l30))) (_J 21 (_V 14 (iY _hc 209 0x1)) (_J 21 (_C 7 (-1) UO _l13) (_J 21 _l31 _l21))))) (_J 12 (_J 21 _l16 (_J 21 (_C 7 (-1) UO _l17) (_J 21 (_V 16 (kS Wq 224 0x24372803 16 0x1)) _l14))) (_J 12 (_J 21 _l16 (_J 21 (_C 7 (-1) UO _l17) (_J 21 _l29 _l30))) (_J 21 _l16 (_J 21 (_C 7 (-1) UO _l17) (_J 21 _l31 _l21))))))) (_J 29 (_J 12 (_J 21 _l8 (_J 21 (_C 7 (-1) UO _l6) (_J 21 (_J 35 _l22 (_V 23 0x1cdd20d728c4c4c0c8bc30b994a25c94488d2085907f286ccc68c8611055b038902f2820c41f60152010100807e0281)) (_V 19 0xc4d9d8c4dcc0f8bc30b8eca1e495f07dd86c8468f86070549040903c902dd820dc1c500805a0281)))) (_J 12 (_J 21 _l8 (_J 21 (_C 7 (-1) UO _l6) (_J 21 (_V 20 0x3370a36203520331e310430022e202a01290f250524101c1e1b0610060f060a1e0804070a023c01) (_V 20 0x336203520331e310430022e202a01290f250524101c1e1b0a150610060f060a1e08040714023c01)))) (_J 21 _l8 (_J 21 (_C 7 (-1) UO _l23) (_J 21 (_V 20 0x2437503604357c347833042e1f2c7c2a02293c25161e181d161a07161f120c0f0c0a090750027801) (_V 20 0x243604357c347833042e1f2c7c2a02293c25161e181d161a07165c151f120c0f0c0b0907ac027801)))))) (_J 29 (_J 12 (_J 21 _l7 (_J 21 (_C 7 (-1) UO _l24) (_J 21 (_J 35 _l22 (_V 25 0xa376e3598314a304b2f122e9728e2251b236c21961f01300a6d2c6260599855304288380830d82c04c02884a0701440a15b01018080bd0281)) (_V 20 0xc4d8ecc4dcc0f8bc30b8eca1e495f07c1c75d86cf861085870551440903c902dd820dc1c500805a0281)))) (_J 12 (_J 21 _l7 (_J 21 (_C 7 (-1) UO _l24) (_J 21 (_V 22 0x2c3778362e358c342e330a31062e172cba2a0d295025171e2f1c141b211617121710120f120a14087802b401) (_V 20 We)))) (_J 21 _l7 (_J 21 (_C 7 (-1) UO (_V 21 (iY WY 176 0x2e0d01060301031f08010b0500031d0d153a0703))) (_J 21 (_V 20 (kS WK 81 0x91b941b011a9f1a1702120c168c1a8281839c078a9d8f818b0306878005 25 0x7)) (_V 20 (kS We 265 0x1001f 72 0x3010c061e00000000000d))))))) (_C 18 0 (_V 3 0x2330132011d) (_J 12 (_J 21 _l25 (_J 21 _l25 (_J 21 (_J 35 (_V 24 0x123814370235083304310a300d2f022e122d01280e25042310221a1f0d18041610100e0f180d060a0a07300610031c01) (_V 24 0x1c38623594336431192f062e3e2d4b28642509232421321f341b1918641622153210360e120b34086c0524040202fc01)) (_V 20 0x34376e3502311f2f062e6e2d392858253e1f561d041b1f1858160e153e10120f120b04080a02b401)))) (_J 12 (_J 21 (_V 19 0x33362e332c31172f082e15286e2763252e1f371c2a1b17182c162a152e10180f180a2a08f001) (_J 21 (_C 7 (-1) (_V 4 0x23901360125011c) (_V 19 0x6e3904382e332c31172f082e15286e272c252e1f2a1b17182c162a152e10180f180a2a08f001)) (_J 21 (_V 20 (kS We 96 0xe2a023e023e06001a090235063f031f0c153b010303011c0a3b03 25 0xbf)) (_V 20 (kS We 256 0x1000300010007 72 0x3010c061e00000000000d))))) (_J 21 _l26 (_J 21 _l26 (_J 21 (_V 20 (kS We 96 0xe2a023e023c063e1a090235063f031f0c153b010303011c0a3b03 25 0xbf)) (_V 20 (kS We 256 0x1000302013e07 72 0x3010c061e00000000000d))))))))))))
   47
   ⟨⟨⟨(_4 ((n).le) (_2 ((n).ge) hH) (_2 ((p).le) ((p).ge)) (_2 ((q).le) ((q).ge))),⟨⟨ha,⟨(w).le,(w).ge⟩⟩,⟨⟨y,l⟩,⟨(S).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩)),(r).le⟩⟩⟩⟩,⟨(_4 ((r).ge) (_2 T A) (_2 B ((C).le)) (_2 ((C).ge) hg)),⟨⟨⟨(D).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (((_x).2).le) (((_x).2).ge))) (fun _x=>(_x).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (((_x).2).le) (((_x).2).ge))) (fun _x=>(_x).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (_2 ((((_x).2).1).le) ((((_x).2).1).ge)) (_2 ((((_x).2).2).le) ((((_x).2).2).ge)))) (fun _x=>⟨(_x).1,(_4 ((((_x).2).1).le) ((((_x).2).1).ge) ((((_x).2).2).le) ((((_x).2).2).ge))⟩))),hh⟩,⟨(j).le,(j).ge⟩⟩,(_4 hm v V ho)⟩⟩⟩,⟨⟨⟨⟨(W).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩)),⟨(i).imp (fun _x=>_x) (fun _x=>⟨(_x).le,(_x).ge⟩),(s).le⟩⟩,(_4 ((s).ge) ((c).le) ((c).ge) F)⟩,(_8 wa ((E).le) ((E).ge) wb ((G).le) ((G).ge) wc J)⟩,(_8 K (_2 wd _bad) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))))⟩⟩
   (by decide+kernel)
private lemma l1O
  (a h o g b yd zd P t m yy zz Q e k kr Di R U x T S d N:ℤ)
  (ha:a=0)(hh:0<=h)(ho:0<=o)(hg:0<=g)(v:0<=b)
  (we:0<=yd)(wf:0<=zd)(hP:0<=P)(wd:0<=t)(hm:0<=m)(y:m<=2*e)
  (z:yy=0\/yy=1)(E:a+h=2*o+yy)(J:o=2*Q+zz)(K:e=o+2*g)
  (u:2*d-m=0\/2*d-m=1)(W:2*d<=k)
  (wc:(2*m<=e/\Di<=0)\/(e<=2*m/\Di<=2*m-e))
  (wa:(d<=e-m/\d<=a+2*R)\/e-m-a=2*R)
  (i:g-R-N<=P)
  (F:(e-d-h<=0/\N=0)\/(0<=e-d-h/\2*N-(e-d-h)=0)\/(0<=e-d-h/\2*N-(e-d-h)=1))
  (A:P=Q+2*t)
  (V:(t=g+zd/\g+zd<=b+yd)\/(t=b+yd/\b+yd<=g+zd)\/(g+zd=b+yd/\g+zd<=t))
  (s:U=t+(R-b))(r:k=2*kr)
  (j:Di=-(o+2*U))(n:x=Q+t)(q:T=kr-2*x)
  (p:S=k+R-b)
  (I:0<=a+zz+4*S)
  (f H O:ℤ)(hH:16<=H)(B:0<=f)(l:b-H<=f)
  (c:4*O=zd+4*x+3*T-S-zz)
  (G:(b=0/\zz=0)\/(b=H/\zd=0/\zz=1)\/(2*H<=b/\zd=0/\zz=1))
  (wb:16*O<=5*H\/6*H<=16*O):
  11*(b-R)<=3*k+30*x+6*zz+3*f+(0):=by
 suffices w:11*(b-R)-(3*k+30*x+6*zz+3*f)<=0 by linarith only[w]
 have L:0<=yy:=by rcases z with h | h<;>omega
 have M:yy<=1:=by rcases z with h | h<;>omega
 have C:0<=2*d-m:=by rcases u with h | h<;>omega
 have D:2*d-m<=1:=by rcases u with h | h<;>omega
 by_contra! _bad
 let _l0:=_V 15 0x6d390c3201680aaad0a004950082d0788072006080488040902d041c100c05a0281
 let UO:=_V 13 0x273910330432582a3c28032520212c1e101a0c0b03070c037801
 let _l2:=_V 18 Wu
 let _l3:=_V 22 (iY WA 78 0x16082e0d4e0a791b491d401f431833092d0b4b04da3bc5390f0a001f000300010001000f)
 let _l4:=_V 18 WT
 let _l5:=_V 18 WU
 let _l6:=_V 18 0x273b683a1039783810370432882d082c3c28082703251020441e0c0b13070c0368027801
 let _l7:=_V 17 Wo
 let _l8:=_V 17 Wf
 let _l9:=_V 17 0x9393c350e3404320e2b1e280325101e3c1d0e1b201820160c0b3c090b080c037801
 let _l10:=_V 16 (iY Wo 208 0x273b7f010002000f)
 let _l11:=_V 16 (iY Wf 224 0x273a7f02000f)
 let _l12:=_V 4 0x23e013b0128011e
 let _l13:=_V 14 0x273910340432782a3c2803253c1e081b201808120c0b13070c037801
 let _l14:=_V 24 0xa73a5038b835ac34843324325031b82fe02b01640aa06c9404202a101700a7805c029d841a5418b8155c126c0c01700a249c1db00cf00810e0281
 let _l15:=_V 21 0xc33b01d80ae880e409602b802380add00d040cc50c809602ad102c012c0aa03c94808404b029e101a20123c0b4f073c0301d80a080960281
 let _l16:=_V 21 0xc33a203902580ae008e02b740341033143202580ab440b004b02a80f252021012c0a784068076029820123c0b4f073c0303b00a080960281
 let _l17:=_V 20 0x753b01080ae805a02b801680adc30c880bc05a02adb428102709253020201ff41e20151012240b5907240301080a0805a0281
 let _l18:=_V 7 WV
 let _l19:=_V 7 WW
 let _l20:=_V 21 _hm
 let _l21:=_V 20 0xb03e313d58381033043258312c2f2c2b1c29032520212c1f161b101a2c1516120c0b2f070c037801
 let _l22:=_V 20 0xe83e4d3d58381033043258313a2f2c2b38290325202102203a1f101a3a151e120c0b3d070c037801
 let _l23:=_V 18 WH
 let _l24:=_V 19 0x1b391835043304320c2b402a302803250821201e181d081c041a18180c0b180903070c037801
 let _l25:=_V 18 _ho
 let _l26:=_V 18 (iY _ho 235 0x1e000d)
 let _l27:=_V 18 _hp
 let _l28:=_V 15 0x273a10330432582a3c28032520212c1e101a0c180c0c03070c030c027801
 exact Hc 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L H) (_B 2 (_L P) (_L R))) (_B 4 (_L T) (_B 5 (_L a) (_L O)))) (_B 9 (_B 7 (_L f) (_B 8 (_L Q) (_L d))) (_B 11 (_B 10 (_L U) (_L g)) (_B 12 (_L b) (_L h))))) (_B 20 (_B 16 (_B 14 (_L k) (_B 15 (_L kr) (_L Di))) (_B 18 (_B 17 (_L m) (_L o)) (_B 19 (_L N) (_L S)))) (_B 23 (_B 21 (_L e) (_B 22 (_L t) (_L x))) (_B 25 (_B 24 (_L yd) (_L yy)) (_B 26 (_L zd) (_L zz))))))
   (_B 33 (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (jJ (_v 22) (_a (_v 7) (_v 21)))) (_L (jJ (_a (_v 7) (_v 21)) (_v 22)))) (_B 3 (_L (jJ (_n 16) (_v 0))) (_L (jJ (_v 19) (_s (_a (_v 13) (_v 2)) (_v 11)))))) (_B 6 (_B 5 (_L (jJ (_s (_a (_v 13) (_v 2)) (_v 11)) (_v 19))) (_L (jJ (_v 3) (_s (_v 14) (_m 2 (_v 22)))))) (_B 7 (_L (jJ (_s (_v 14) (_m 2 (_v 22))) (_v 3))) (_L (jJ (_v 4) (_n 0)))))) (_B 12 (_B 10 (_B 9 (_L (_p (_v 4))) (_L (jJ (_v 1) (_a (_v 7) (_m 2 (_v 21)))))) (_B 11 (_L (jJ (_a (_v 7) (_m 2 (_v 21))) (_v 1))) (_L (_p (_v 6))))) (_B 14 (_B 13 (_L (jJ (_s (_v 11) (_v 0)) (_v 6))) (_L (jQ (Bp (Bp (jJ (_v 21) (_a (_v 10) (_v 25))) (jJ (_a (_v 10) (_v 25)) (_v 21))) (jJ (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23)))) (jQ (Bp (Bp (jJ (_v 21) (_a (_v 11) (_v 23))) (jJ (_a (_v 11) (_v 23)) (_v 21))) (jJ (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (Bp (Bp (jJ (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23))) (jJ (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (jJ (_a (_v 10) (_v 25)) (_v 21))))))) (_B 15 (_L (jJ (_v 13) (_m 2 (_v 14)))) (_L (jJ (_m 2 (_v 14)) (_v 13))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (jJ (_m 2 (_v 8)) (_v 13))) (_L (jQ (Bp (jJ (_s (_m 2 (_v 8)) (_v 16)) (_n 0)) (jJ (_n 0) (_s (_m 2 (_v 8)) (_v 16)))) (Bp (jJ (_s (_m 2 (_v 8)) (_v 16)) (_n 1)) (jJ (_n 1) (_s (_m 2 (_v 8)) (_v 16))))))) (_B 19 (_L (_p (_s (_m 2 (_v 8)) (_v 16)))) (_L (jJ (_s (_m 2 (_v 8)) (_v 16)) (_n 1))))) (_B 22 (_B 21 (_L (jJ (_a (_v 4) (_v 12)) (_a (_m 2 (_v 17)) (_v 24)))) (_L (jJ (_a (_m 2 (_v 17)) (_v 24)) (_a (_v 4) (_v 12))))) (_B 23 (_L (_p (_v 10))) (_L (_p (_v 11)))))) (_B 28 (_B 26 (_B 25 (_L (jQ (Bp (Bp (jJ (_v 11) (_n 0)) (jJ (_n 0) (_v 11))) (Bp (jJ (_v 26) (_n 0)) (jJ (_n 0) (_v 26)))) (jQ (Bp (Bp (jJ (_v 11) (_v 0)) (jJ (_v 0) (_v 11))) (Bp (Bp (jJ (_v 25) (_n 0)) (jJ (_n 0) (_v 25))) (Bp (jJ (_v 26) (_n 1)) (jJ (_n 1) (_v 26))))) (Bp (jJ (_m 2 (_v 0)) (_v 11)) (Bp (Bp (jJ (_v 25) (_n 0)) (jJ (_n 0) (_v 25))) (Bp (jJ (_v 26) (_n 1)) (jJ (_n 1) (_v 26)))))))) (_L (jJ (_v 15) (_g (_a (_v 17) (_m 2 (_v 9))))))) (_B 27 (_L (jJ (_g (_a (_v 17) (_m 2 (_v 9)))) (_v 15))) (_L (_p (_v 16))))) (_B 30 (_B 29 (_L (jJ (_v 16) (_m 2 (_v 20)))) (_L (jJ (_s (_s (_v 10) (_v 2)) (_v 18)) (_v 1)))) (_B 31 (_L (_p (_v 17))) (_B 32 (_L (jQ (Bp (jJ (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 0)) (Bp (jJ (_v 18) (_n 0)) (jJ (_n 0) (_v 18)))) (jQ (Bp (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (Bp (jJ (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 0)) (jJ (_n 0) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12)))))) (Bp (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (Bp (jJ (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 1)) (jJ (_n 1) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))))))))) (_L (jQ (Bp (jJ (_v 8) (_s (_v 20) (_v 16))) (jJ (_v 8) (_a (_v 4) (_m 2 (_v 2))))) (Bp (jJ (_s (_s (_v 20) (_v 16)) (_v 4)) (_m 2 (_v 2))) (jJ (_m 2 (_v 2)) (_s (_s (_v 20) (_v 16)) (_v 4)))))))))))) (_B 49 (_B 41 (_B 37 (_B 35 (_B 34 (_L (jJ (_v 9) (_a (_v 21) (_s (_v 2) (_v 11))))) (_L (jJ (_a (_v 21) (_s (_v 2) (_v 11))) (_v 9)))) (_B 36 (_L (jJ (_m 4 (_v 5)) (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)))) (_L (jJ (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)) (_m 4 (_v 5)))))) (_B 39 (_B 38 (_L (_p (_a (_a (_v 4) (_v 26)) (_m 4 (_v 19))))) (_L (jQ (jJ (_m 16 (_v 5)) (_m 5 (_v 0))) (jJ (_m 6 (_v 0)) (_m 16 (_v 5)))))) (_B 40 (_L (jQ (Bp (jJ (_m 2 (_v 16)) (_v 20)) (jJ (_v 15) (_n 0))) (Bp (jJ (_v 20) (_m 2 (_v 16))) (jJ (_v 15) (_s (_m 2 (_v 16)) (_v 20)))))) (_L (jJ (_v 17) (_a (_m 2 (_v 7)) (_v 26))))))) (_B 45 (_B 43 (_B 42 (_L (jJ (_a (_m 2 (_v 7)) (_v 26)) (_v 17))) (_L (_p (_v 21)))) (_B 44 (_L (jJ (_v 20) (_a (_v 17) (_m 2 (_v 10))))) (_L (jJ (_a (_v 17) (_m 2 (_v 10))) (_v 20))))) (_B 47 (_B 46 (_L (_p (_v 23))) (_L (jQ (Bp (jJ (_v 24) (_n 0)) (jJ (_n 0) (_v 24))) (Bp (jJ (_v 24) (_n 1)) (jJ (_n 1) (_v 24)))))) (_B 48 (_L (_p (_v 24))) (_L (jJ (_v 24) (_n 1))))))) (_B 57 (_B 53 (_B 51 (_B 50 (_L (_p (_v 25))) (_L (_lt (_n 0) (_s (_m 11 (_s (_v 11) (_v 2))) (_a (_a (_a (_m 3 (_v 13)) (_m 30 (_v 22))) (_m 6 (_v 26))) (_m 3 (_v 6))))))) (_B 52 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 55 (_B 54 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 56 (_L (_p (_n 0))) (_L (_p (_n 0)))))) (_B 61 (_B 59 (_B 58 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 60 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 63 (_B 62 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 64 (_L (_p (_n 0))) (_B 65 (_L (_p (_n 0))) (_L (_p (_n 0))))))))))
   (_J 39 (_J 32 (_J 31 (_J 13 (_J 24 UO (_J 24 (_C 7 (-1) _l12 (_V 13 0x583e053d10330432582a102803252021101a0c0b03070c037801)) (_V 20 0x5242babc332432b03002c00aa808702a8052501780a86c07d6071606ef069b062c0516041b032ac20500db00810e0281))) (_J 13 (_J 24 UO (_J 24 _l10 _l11)) (_J 24 (_V 16 0x27397838783710340432782d3c2803253c1e081b581708120c0b13070c037801) (_J 24 _l7 _l8)))) (_J 31 (_J 13 (_J 24 _l13 (_J 24 (_C 7 (-1) _l12 _l21) _l28)) (_J 13 (_J 24 _l13 (_J 24 _l10 _l11)) (_J 24 _l13 (_J 24 _l7 _l8)))) (_J 13 (_J 24 UO (_J 24 (_C 7 (-1) _l12 _l21) _l28)) (_J 13 (_J 24 UO (_J 24 _l10 _l11)) (_J 24 UO (_J 24 _l7 _l8)))))) (_J 31 (_J 13 (_J 24 _l9 (_J 24 _l4 _l5)) (_J 13 (_J 24 _l9 (_J 24 _l6 (_V 22 0x5a3aa239be38a23737330a32583001600ab544b258a01c9db885607cdc6805f829858140e131e101e0c580802de0a0804b0281))) (_J 24 _l9 (_J 24 (_V 22 0x168ec05802baa23901600ae2f8dcdccc28c960c005802ad512c962807276e21581f371a58140e131e101e0b580801600a0804b0281) (_V 21 (sD Wf 64 0 0x4e1d64053f0d23040c3f06056f041c16671f1a17b711740d13080c03bc027801)))))) (_J 31 (_J 13 (_J 24 _l20 (_J 24 _l4 _l5)) (_J 13 (_J 24 (_V 14 0x75390c3201680aaad0a0409c2494c082d07840718060902ce41c900c05a0281) (_J 24 _l6 _l25)) (_J 24 (_V 21 (iY _hm 318 0xf)) (_J 24 _l17 _l26)))) (_J 13 (_J 24 _l20 (_J 24 _l4 _l5)) (_J 13 (_J 24 UO (_J 24 _l6 _l25)) (_J 24 (_V 19 0x27397837043278314c2f3c2b3c28032510204c1f981e161b20184c1526120c0b5f070c037801) (_J 24 _l17 _l26))))))) (_J 32 (_J 31 (_J 13 (_J 24 _l23 (_J 24 (_C 7 (-1) _l12 (_V 16 _hq)) (_V 19 0x273a58381033043258312c2b3c28032520213c203a1b101a0c181e120c0c03070c030c027801))) (_J 13 (_J 24 (_V 20 0x233908350c330432042b502a3828032518211020281e081d0c1a081808120c0b080903070c037801) (_J 24 (_V 21 _hr) (_V 21 0x9ce930e5e0e130dc40d010c8c4c310b498b0f0a00c942c80c47ec060c4502c4c30307820300c05502827801))) (_J 24 (_V 17 0x27390c3404330432702a3c2803250821381e021c041a181806120c0b0f070c037801) (_J 24 (_V 21 (iY _hr 266 0x2f000d)) (_V 21 (iY Wu 73 0x3a9d7775d08f4539604b193fc67ad0ee250c000010004003e87ca804622c16d91450001000024001)))))) (_J 31 (_J 13 (_J 24 _l23 (_J 24 (_C 7 (-1) _l12 _l22) (_V 22 0x273a58381033043258313a2f2c2b3c280325202102203a1f741e101a0c183a151e120c0c3d070c030c027801))) (_J 13 (_J 24 (_V 22 0x1f39083508330432082f082b482a3428032510210820341e101d081a1018081508120c0b10090b070c037801) (_J 24 (_V 19 (iY Wo 59 0x4e76b0749e06a01ca016b80af03c7034b6105812160a287e4808301000001)) (_V 21 0x30ce880e408e02b8203740341033143202580ab440b004b02a80f252021012c0a784068085029820123c0c4f073c0303ec0a080960281))) (_J 24 (_V 18 (iY WH 270 0xf)) (_J 24 _l15 _l16)))) (_J 13 (_J 24 (_V 18 0xc33901c00ae010d130cc50c807002b1e02b012c0aa03c9660865871306820600848f02c4c1cf00c0960281) (_J 24 (_C 7 (-1) _l12 _l22) (_V 20 (iY (sD WH 32 318 0x3) 0 0x10281064b42cb41095acb81805a0281)))) (_J 13 (_J 24 (_V 14 0x2439163304324c2a3c282c211620261e011b161a17120c100c0b7801) (_J 24 (_V 19 0x273b603a08397838083710340432802d042c3c2804270325401e08120c0b13070c0360027801) (_V 19 0x273a08397838083710340432802d042c3c2804270325401e6c1808120c0c13070c03cc027801))) (_J 24 (_V 17 0x273958371033043258312c2b3c28032520213c203a1b101a1e120c0b03070c037801) (_J 24 _l15 _l16)))))) (_J 31 (_J 13 (_J 24 _l24 (_J 24 (_J 38 (_J 46 (_J 17 (_E (_a (_s (_s (_a (_s (_g (_v 2)) (_v 7)) (_v 8)) (_v 10)) (_v 16)) (_v 20)) 0 _l18 _l19) _l3) (_J 17 (_E (_a (_s (_s (_a (_s (_g (_v 2)) (_v 7)) (_v 8)) (_v 10)) (_v 16)) (_v 20)) 0 _l18 _l19) _l3)) (_V 23 0x163d8a399835323419330632192b3228092624233221981d191a2218360f660d120c980932086c0524040202fc01)) (_V 19 0xc4ea20d500d0b0cc30c910adc0a02495608620746070b068706090322024dc20900c500805a0281))) (_J 13 (_J 24 _l24 (_J 24 (_V 16 0x243b4c3a78380432782d3c2816203c1e0b1c011b0c120c100c0b16074c027801) (_V 18 0x123a02393c38023702323e2d012c1e280b201f1e051c2e1806120610060c0b0756023c01))) (_J 24 (_V 17 (iY WH 56 0x1d4f94a08257ecff3cfa81d44a69800400000000e0011000a0087000a02800001)) (_J 24 (_V 18 0x6d3be83a01680ae005a02b70c3201680ab6d0a004950082d078807080488040902d041c100fa00805a0281) _l2)))) (_J 31 (_J 13 (_J 24 _l0 (_J 24 (_J 38 (_J 46 (_J 17 (_E (_a (_s (_s (_a (_s (_g (_v 2)) (_v 7)) (_v 8)) (_v 10)) (_v 16)) (_v 20)) 0 _l18 _l19) _l3) (_J 17 (_E (_a (_s (_s (_a (_s (_g (_v 2)) (_v 7)) (_v 8)) (_v 10)) (_v 16)) (_v 20)) 0 _l18 _l19) (_V 25 Wg))) (_V 27 0x28edb8e660d528d12ccc48ca60be5caf88a06c99b08e588404c029e01300a752c6998626055304a883c0834d83004c02894e0701440a15b01018080bd0281)) _l14)) (_J 13 (_J 24 _l0 (_J 24 (_V 22 0x2c3b783a2e398c382e370a3506320a2fba2d0d2c50281720711e141d0a1517121210120b140921077802b401) (_V 22 0xb0e8b8e630e0b8dc28d418c828bee8b434b140a05c81c4785076286028545c48484048305024841c0408282b401))) (_J 24 _l0 (_J 24 _l27 _l2)))) (_J 13 (_J 24 _l0 (_J 24 (_C 7 (-1) _l12 (_J 38 (_J 46 (_J 17 (_E (_a (_s (_s (_a (_s (_g (_v 2)) (_v 7)) (_v 8)) (_v 10)) (_v 16)) (_v 20)) 0 (_V 7 (iY WV 96 0x1)) (_V 7 (iY WW 96 0x1))) (_V 25 (kS Wg 363 0xfe28003 144 0x5040f03020e14020a051e3e0c01))) (_J 17 (_E (_a (_s (_s (_a (_s (_g (_v 2)) (_v 7)) (_v 8)) (_v 10)) (_v 16)) (_v 20)) 0 (_V 7 (iY WV 96 0x1)) (_V 7 (iY WW 96 0x1))) (_V 25 (iY Wg 144 0x7f000102051e011602080c07070f011003131a0f03020e14020a051e3e0c01)))) (_V 25 0x6602bea83d8838103304327031662f442b78290626182320211220661f011b101a181866153312240f0c0c780748051804a801))) _l14)) (_J 13 (_J 24 _l0 (_J 24 (_V 18 (iY _hp 217 0x1001f)) (_V 20 0x123a02393c38023702320a2f3e2d012c1e280b200a1f331e2e180a150b120610060c150756023c01))) (_J 24 _l0 (_J 24 _l27 _l2))))))))
   51
   ⟨⟨⟨(_8 ((n).le) ((n).ge) hH ((p).le) ((p).ge) ((q).le) ((q).ge) ((ha).le)),⟨(_4 ((ha).ge) ((A).le) ((A).ge) B),⟨⟨l,(V).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩))⟩,⟨(r).le,(r).ge⟩⟩⟩⟩,⟨⟨⟨⟨W,(u).imp (fun _x=>⟨(_x).le,(_x).ge⟩) (fun _x=>⟨(_x).le,(_x).ge⟩)⟩,⟨C,D⟩⟩,(_4 ((E).le) ((E).ge) hg v)⟩,⟨⟨⟨(G).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (((_x).2).le) (((_x).2).ge))) (fun _x=>(_x).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (_2 ((((_x).2).1).le) ((((_x).2).1).ge)) (_2 ((((_x).2).2).le) ((((_x).2).2).ge)))) (fun _x=>⟨(_x).1,(_4 ((((_x).2).1).le) ((((_x).2).1).ge) ((((_x).2).2).le) ((((_x).2).2).ge))⟩)),(j).le⟩,⟨(j).ge,hm⟩⟩,⟨⟨y,i⟩,⟨ho,⟨(F).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩)),(wa).imp (fun _x=>_x) (fun _x=>⟨(_x).le,(_x).ge⟩)⟩⟩⟩⟩⟩⟩,⟨⟨(_8 ((s).le) ((s).ge) ((c).le) ((c).ge) I wb wc ((J).le)),⟨(_4 ((J).ge) wd ((K).le) ((K).ge)),⟨⟨we,(z).imp (fun _x=>⟨(_x).le,(_x).ge⟩) (fun _x=>⟨(_x).le,(_x).ge⟩)⟩,⟨L,M⟩⟩⟩⟩,(_6 wf _bad (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))))⟩⟩
   (by decide+kernel)
private lemma l1M
  (a h o g b yd zd P t m yy zz Q e k kr Di R U x T S d N:ℤ)
  (ha:1<=a)(hh:0<=h)(ho:0<=o)(hg:0<=g)(v:0<=b)
  (we:0<=yd)(wf:0<=zd)(hP:0<=P)(wd:0<=t)(hm:0<=m)(y:m<=2*e)
  (z:yy=0\/yy=1)(E:a+h=2*o+yy)(J:o=2*Q+zz)(K:e=o+2*g)
  (u:2*d-m=0\/2*d-m=1)(W:2*d<=k)
  (wc:(2*m<=e/\Di<=0)\/(e<=2*m/\Di<=2*m-e))
  (wa:(d<=e-m/\d<=a+2*R)\/e-m-a=2*R)
  (i:g-R-N<=P)
  (F:(e-d-h<=0/\N=0)\/(0<=e-d-h/\2*N-(e-d-h)=0)\/(0<=e-d-h/\2*N-(e-d-h)=1))
  (A:P=Q+2*t)
  (V:(t=g+zd/\g+zd<=b+yd)\/(t=b+yd/\b+yd<=g+zd)\/(g+zd=b+yd/\g+zd<=t))
  (s:U=t+(R-b))(r:k=2*kr)
  (j:Di=-(o+2*U))(n:x=Q+t)(q:T=kr-2*x)
  (p:S=k+R-b)
  (I:0<=a+zz+4*S)
  (f H O:ℤ)(hH:16<=H)(B:0<=f)(l:b-H<=f)
  (c:4*O=zd+4*x+3*T-S-zz)
  (G:(b=0/\zz=0)\/(b=H/\zd=0/\zz=1)\/(2*H<=b/\zd=0/\zz=1))
  (wb:16*O<=5*H\/6*H<=16*O):
  11*(b-R)<=3*k+30*x+6*zz+3*f+(0):=by
 suffices w:11*(b-R)-(3*k+30*x+6*zz+3*f)<=0 by linarith only[w]
 have L:0<=yy:=by rcases z with h | h<;>omega
 have M:yy<=1:=by rcases z with h | h<;>omega
 have C:0<=2*d-m:=by rcases u with h | h<;>omega
 have D:2*d-m<=1:=by rcases u with h | h<;>omega
 by_contra! _bad
 let _l0:=_V 16 Wh
 let UO:=_V 17 0x48392c3308322630982a782858212a20011c2c1a261826132d11180f180a2607f001
 let _l2:=_V 7 0x43e023b01300228011801130107
 let _l3:=_V 19 (sD Wo 32 0 0x4e1d64053f0d23040c3f00001a13151400094b05740258027801)
 let _l4:=_V 19 (sD Wf 32 0 0x4e1d64053f0d23040c3f00007200681b15140008af057402bc027801)
 let _l5:=_V 17 0x273a103304321630582a3c2803252021101a16180c1716130c0b13070c030c027801
 let _l6:=_V 13 0x263e013d0b330232262a0b281621061b0b1a0611060f060a3c01
 let _l7:=_V 23 (iY Wu 73 0x3a9d741c00840607b06d5833404f753a564320e36d0b7a1ac20800010808340800000078d0080008003b8001)
 let _l8:=_V 23 0x753be83ae83801080adcc0cc30c880c4e8c3a0b440aed0a0249580850080c068e860e84c80449028c41c900fa00805a0281
 let _l9:=_V 20 _hu
 let _l10:=_V 22 (iY WA 159 0xb041706a7053c8da48ea00fa18c19849685a5826d1de29c8785)
 let _l11:=_V 21 0xf8e7b0d520d100cc50c8ecc2d8a20084207fb0750068cc61705fb054ec4ce044f03cf02bb0220c1c0960281
 let _l12:=_V 20 WX
 let _l13:=_V 21 (iY Wo 58 0x9ced60e9a0e020d0bc2170210820c068b06c1c5d2030d0202cfce8e4d834602c00043)
 let _l14:=_V 21 (iY Wf 58 0x9ce9a0e020d020cc8c210820c068b06c1c5d2030d0202cfce8e520242825b024001c3)
 let _l15:=_V 21 0x103914351234143304320130122b28282821281d141a151804170415011316110c0f0c0a280813077801
 let _l16:=_V 19 (iY Wh 72 0x24394c381633200b5a0217022f18600b29082d3e1a0102025f0d00001b)
 let _l17:=_V 18 (iY Wh 96 0x24394c37320a12014803000070021009203a1a0105025f0d)
 let _l18:=_V 18 (kS Wf 193 0x139dbf80000024020a008901 26 0xf0101809c82c0018400000039)
 let _l19:=_V 18 (iY WT 48 0x1000f)
 let _l20:=_V 18 (iY WU 48 0xf0007000f)
 let _l21:=_V 18 (kS WT 240 0xf 48 0x1000f)
 let _l22:=_V 18 (kS WU 256 0xf 48 0xf0007000f)
 let _l23:=_V 17 0x11392c35163410330432162b2628032520212c1d161b101a0c0a2c0813070c037801
 let _l24:=_V 17 (iY Wh 80 0x2439020105072d0117026a1b2f0310095e3a09013a023505)
 let _l25:=_V 17 (iY Wh 80 0x2439020e05072d0117026a1b2f0310095e3a09013a023505)
 let _l26:=_V 16 (iY _hq 16 0x3001f00010001)
 exact Hc 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L H) (_B 2 (_L P) (_L R))) (_B 4 (_L T) (_B 5 (_L a) (_L O)))) (_B 9 (_B 7 (_L f) (_B 8 (_L Q) (_L d))) (_B 11 (_B 10 (_L U) (_L g)) (_B 12 (_L b) (_L h))))) (_B 20 (_B 16 (_B 14 (_L k) (_B 15 (_L kr) (_L Di))) (_B 18 (_B 17 (_L m) (_L o)) (_B 19 (_L N) (_L S)))) (_B 23 (_B 21 (_L e) (_B 22 (_L t) (_L x))) (_B 25 (_B 24 (_L yd) (_L yy)) (_B 26 (_L zd) (_L zz))))))
   (_B 33 (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (jJ (_v 22) (_a (_v 7) (_v 21)))) (_L (jJ (_a (_v 7) (_v 21)) (_v 22)))) (_B 3 (_L (jJ (_n 16) (_v 0))) (_L (jJ (_v 19) (_s (_a (_v 13) (_v 2)) (_v 11)))))) (_B 6 (_B 5 (_L (jJ (_s (_a (_v 13) (_v 2)) (_v 11)) (_v 19))) (_L (jJ (_v 3) (_s (_v 14) (_m 2 (_v 22)))))) (_B 7 (_L (jJ (_s (_v 14) (_m 2 (_v 22))) (_v 3))) (_L (jJ (_n 1) (_v 4)))))) (_B 12 (_B 10 (_B 9 (_L (jJ (_v 1) (_a (_v 7) (_m 2 (_v 21))))) (_L (jJ (_a (_v 7) (_m 2 (_v 21))) (_v 1)))) (_B 11 (_L (_p (_v 6))) (_L (jJ (_s (_v 11) (_v 0)) (_v 6))))) (_B 14 (_B 13 (_L (jQ (Bp (Bp (jJ (_v 21) (_a (_v 10) (_v 25))) (jJ (_a (_v 10) (_v 25)) (_v 21))) (jJ (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23)))) (jQ (Bp (Bp (jJ (_v 21) (_a (_v 11) (_v 23))) (jJ (_a (_v 11) (_v 23)) (_v 21))) (jJ (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (Bp (Bp (jJ (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23))) (jJ (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (jJ (_a (_v 10) (_v 25)) (_v 21)))))) (_L (jJ (_v 13) (_m 2 (_v 14))))) (_B 15 (_L (jJ (_m 2 (_v 14)) (_v 13))) (_L (jJ (_m 2 (_v 8)) (_v 13))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (jQ (Bp (jJ (_s (_m 2 (_v 8)) (_v 16)) (_n 0)) (jJ (_n 0) (_s (_m 2 (_v 8)) (_v 16)))) (Bp (jJ (_s (_m 2 (_v 8)) (_v 16)) (_n 1)) (jJ (_n 1) (_s (_m 2 (_v 8)) (_v 16)))))) (_L (_p (_s (_m 2 (_v 8)) (_v 16))))) (_B 19 (_L (jJ (_s (_m 2 (_v 8)) (_v 16)) (_n 1))) (_L (jJ (_a (_v 4) (_v 12)) (_a (_m 2 (_v 17)) (_v 24)))))) (_B 22 (_B 21 (_L (jJ (_a (_m 2 (_v 17)) (_v 24)) (_a (_v 4) (_v 12)))) (_L (_p (_v 10)))) (_B 23 (_L (_p (_v 11))) (_L (jQ (Bp (Bp (jJ (_v 11) (_n 0)) (jJ (_n 0) (_v 11))) (Bp (jJ (_v 26) (_n 0)) (jJ (_n 0) (_v 26)))) (jQ (Bp (Bp (jJ (_v 11) (_v 0)) (jJ (_v 0) (_v 11))) (Bp (Bp (jJ (_v 25) (_n 0)) (jJ (_n 0) (_v 25))) (Bp (jJ (_v 26) (_n 1)) (jJ (_n 1) (_v 26))))) (Bp (jJ (_m 2 (_v 0)) (_v 11)) (Bp (Bp (jJ (_v 25) (_n 0)) (jJ (_n 0) (_v 25))) (Bp (jJ (_v 26) (_n 1)) (jJ (_n 1) (_v 26))))))))))) (_B 28 (_B 26 (_B 25 (_L (_p (_v 12))) (_L (jJ (_v 15) (_g (_a (_v 17) (_m 2 (_v 9))))))) (_B 27 (_L (jJ (_g (_a (_v 17) (_m 2 (_v 9)))) (_v 15))) (_L (_p (_v 16))))) (_B 30 (_B 29 (_L (jJ (_v 16) (_m 2 (_v 20)))) (_L (jJ (_s (_s (_v 10) (_v 2)) (_v 18)) (_v 1)))) (_B 31 (_L (_p (_v 17))) (_B 32 (_L (jQ (Bp (jJ (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 0)) (Bp (jJ (_v 18) (_n 0)) (jJ (_n 0) (_v 18)))) (jQ (Bp (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (Bp (jJ (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 0)) (jJ (_n 0) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12)))))) (Bp (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (Bp (jJ (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 1)) (jJ (_n 1) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))))))))) (_L (jQ (Bp (jJ (_v 8) (_s (_v 20) (_v 16))) (jJ (_v 8) (_a (_v 4) (_m 2 (_v 2))))) (Bp (jJ (_s (_s (_v 20) (_v 16)) (_v 4)) (_m 2 (_v 2))) (jJ (_m 2 (_v 2)) (_s (_s (_v 20) (_v 16)) (_v 4)))))))))))) (_B 50 (_B 41 (_B 37 (_B 35 (_B 34 (_L (jJ (_v 9) (_a (_v 21) (_s (_v 2) (_v 11))))) (_L (jJ (_a (_v 21) (_s (_v 2) (_v 11))) (_v 9)))) (_B 36 (_L (jJ (_m 4 (_v 5)) (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)))) (_L (jJ (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)) (_m 4 (_v 5)))))) (_B 39 (_B 38 (_L (_p (_a (_a (_v 4) (_v 26)) (_m 4 (_v 19))))) (_L (jQ (jJ (_m 16 (_v 5)) (_m 5 (_v 0))) (jJ (_m 6 (_v 0)) (_m 16 (_v 5)))))) (_B 40 (_L (jQ (Bp (jJ (_m 2 (_v 16)) (_v 20)) (jJ (_v 15) (_n 0))) (Bp (jJ (_v 20) (_m 2 (_v 16))) (jJ (_v 15) (_s (_m 2 (_v 16)) (_v 20)))))) (_L (jJ (_v 17) (_a (_m 2 (_v 7)) (_v 26))))))) (_B 45 (_B 43 (_B 42 (_L (jJ (_a (_m 2 (_v 7)) (_v 26)) (_v 17))) (_L (_p (_v 21)))) (_B 44 (_L (jJ (_v 20) (_a (_v 17) (_m 2 (_v 10))))) (_L (jJ (_a (_v 17) (_m 2 (_v 10))) (_v 20))))) (_B 47 (_B 46 (_L (_p (_v 23))) (_L (jQ (Bp (jJ (_v 24) (_n 0)) (jJ (_n 0) (_v 24))) (Bp (jJ (_v 24) (_n 1)) (jJ (_n 1) (_v 24)))))) (_B 48 (_L (_p (_v 24))) (_B 49 (_L (jJ (_v 24) (_n 1))) (_L (_p (_v 25)))))))) (_B 58 (_B 54 (_B 52 (_B 51 (_L (_lt (_n 0) (_s (_m 11 (_s (_v 11) (_v 2))) (_a (_a (_a (_m 3 (_v 13)) (_m 30 (_v 22))) (_m 6 (_v 26))) (_m 3 (_v 6)))))) (_L (_p (_n 0)))) (_B 53 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 56 (_B 55 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 57 (_L (_p (_n 0))) (_L (_p (_n 0)))))) (_B 62 (_B 60 (_B 59 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 61 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 64 (_B 63 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 65 (_L (_p (_n 0))) (_B 66 (_L (_p (_n 0))) (_L (_p (_n 0))))))))))
   (_J 39 (_J 32 (_J 31 (_J 12 (_J 23 _l0 (_J 23 (_C 7 (-1) _l2 _l6) _l5)) (_J 12 (_J 23 _l0 (_J 23 (_V 22 (kS Wt 94 0x483b1319cab2f250b4d4f118ba1fe005a40024e9ee63e5d7a8232087f0542015d0734010003 33 0xf)) (_V 22 (kS Wt 94 0x483a6e3458637e81f80609f64fe3c1d8ba74d808241167943627b6eb323875b738a34010003 32 0xd1)))) (_J 23 _l17 (_J 23 _l3 _l4)))) (_J 31 (_J 12 (_J 23 _l0 (_J 23 (_C 7 (-1) _l2 _l6) _l5)) (_J 12 (_J 23 _l0 (_J 23 _l18 (_V 18 0x273a5838103304321630582d3c2803252021101a1618581716130c0a13070c03b0027801))) (_J 23 _l17 (_J 23 _l3 _l4)))) (_J 12 (_J 23 _l0 (_J 23 (_C 7 (-1) _l2 _l6) _l5)) (_J 12 (_J 23 _l0 (_J 23 _l18 (_V 18 0x273a5838103304321630582d3c2803252021101a1618641716130c0b13070c03bc027801))) (_J 23 _l0 (_J 23 _l3 _l4)))))) (_J 31 (_J 12 (_J 23 _l23 (_J 23 (_V 20 0x1d4ed60e8b0d170cc30c8b0c2c0aad0a02496e084b07c586d7068b04c584890293c1c900d600805a0281) (_V 20 0x1d4e8b0d170cc30c8b0c2c0aad0a02496e084b07c586d7069f05cb04c5848902d3c1c900f500805a0281))) (_J 12 (_J 23 _l23 (_J 23 (_V 20 0x168ec07e82ba013c0ae404b02b8013c0adc28ca68c009a02ad9e2c9628332737209a1f9a132f121e0f1e0a630701fa0a0804b0281) (_V 20 0x168e804f02b9012c0ae004f02b70a329a3002680ab678b258a0cc9cdc82687c08602979a132f121e0f1e0b630704120a0804b0281))) (_J 23 (_V 21 0x7942b902c00adec0d006b02b3343202c00ac6c0c00c302a8112503580a86c07ec06c06b029a01600a580b00295b013580f9c0a014f0a1d100c1860281) (_J 23 (_V 22 0x1d4ec04202bab038b0372c345c330c322c30b02db4280925b8212c1f161b5c1a2c131612240a4f07240301080a0805a0281) (_V 22 0x1d4eac0e2c0dcb0d170cc30c8b0c2c0b6d0a02496e084b07c586d706804b02972c131612240b4f07240302340a0805a0281))))) (_J 31 (_J 12 (_J 23 _l24 (_J 23 _l19 _l20)) (_J 12 (_J 23 _l0 (_J 23 _l12 (_V 20 WI))) (_J 23 _l25 (_J 23 _l21 _l22)))) (_J 12 (_J 23 _l24 (_J 23 _l19 _l20)) (_J 12 (_J 23 _l0 (_J 23 _l12 (_V 20 (kS WI 137 0x5 33 0x2000000d)))) (_J 23 _l25 (_J 23 _l21 _l22))))))) (_J 32 (_J 31 (_J 12 (_J 23 UO (_J 23 (_C 7 (-1) (_V 4 0x23e013b0128011e) (_V 15 0x743e043d21330632012c722a202842212020211a02152211120f120ab401)) (_V 22 0x1d4e850e0c0cc30c850c424c028afd0aad0a0249580850c80247da078c068905c244c7444902c900c900805a0281))) (_J 12 (_J 23 UO (_J 23 (_V 23 0x273b743a1c3958381c37103304321d30742d0e2c3c28032520211f201d1f101a1d1301110c0a1a070c0374027801) (_V 23 0x273a1c3958381c37103304321d30742d0e2c3c28032520211f201d1f101a80171d1301110c0b1a070c03f4027801))) (_J 23 UO (_J 23 (_V 22 (sD Wo 80 0 0x4e1d64053f0d23040c3f083a0414131d021b4e1170100c0a13070c0358027801)) (_V 22 (sD Wf 80 0 0x4e1d64053f0d23040c3f083a6c071c160d1f6814aa1170100c0b13070c03bc027801)))))) (_J 31 (_J 12 (_J 23 _l16 (_J 23 (_C 7 (-1) _l2 _l26) (_V 22 _hx))) (_J 12 (_J 23 (_V 22 0x220e404c02b8983518332032773001300ab508ac05202a83e27302101300a746068043c298ac157713ac11600f600a01300a21dc1c0f00281) (_J 23 _l13 _l14)) (_J 23 (_V 17 (sD Wh 16 0 0x1a3b17010502000b1f021b1e00051f0d6b067801)) (_J 23 _l8 _l7)))) (_J 12 (_J 23 _l16 (_J 23 (_C 7 (-1) _l2 _l26) (_V 22 (iY _hx 120 0x33000004000037)))) (_J 12 (_J 23 UO (_J 23 _l13 _l14)) (_J 23 (_V 20 (iY Wh 72 0x24394c384c371633200b0503481f2f18600b2a082d3a1a0105025f0e00001b)) (_J 23 _l8 _l7)))))) (_J 31 (_J 12 (_J 23 _l11 (_J 23 (_J 38 (_J 46 (_J 16 (_C 7 0 (_V 24 _hy) (_C 3 (-1) (_V 22 _hz) (_V 21 W1))) _l10) (_J 16 (_C 3 (-1) (_V 22 (iY _hz 336 0x1)) (_V 21 (iY W1 320 0x1))) _l10)) (_V 23 0x163d8a399835323419330632192b3228092624233221981d191a2217360e660c120b980832076c0524040202fc01)) (_V 19 0xc4ea20d500d0b0cc30c910adc0a02495608620746070b068705c902e2020dc1c900c500805a0281))) (_J 12 (_J 23 (_V 22 0xc3934351034083304320d30222802251021081f341d081a0518141734150d13040f0c0a34081b0708037801) (_J 23 (_V 22 0xf3b923a01000ae404002b7963514340a32403001000ab4d4b12ca0249d007e5875004c0848783c782a5821501e480804b0281) (_V 22 0x3ce804002b901000ade58d450d028c900c004002ad352c4b280927401f961d9217401302121e0f1e0a9608540701240a0804b0281))) (_J 23 _l11 (_J 23 _l9 (_V 20 (iY Wu 87 0xda7402d0cfb4099043218d0b10e1ab417bdb42da86a082801ffa011d020000001ef402003e000eb)))))) (_J 31 (_J 12 (_J 23 _l15 (_J 23 (_C 7 (-1) _l2 (_J 38 (_J 46 (_J 16 (_C 18 0 (_C 7 0 (_V 25 (kS _hy 368 0x50427801 177 0xe0105038b0e8d0109020f8707810402881f)) (_V 25 (kS Wg 235 0xfa1c0a0c022c0410180e0e1e0220062c3c00001 48 0x504090e1404001f00030001000f))) (_V 26 (kS Wg 320 0x84100010e0506011602060d 48 0x5040f03020e14020a051e3e0504090e1404001f00030001000f))) (_V 22 (iY WA 159 0xb3b9706a7053c8da48ea00fa18c19849685a5826d1de29c8785))) (_V 25 (iY (iY (iY Wg 363 0x280028003) 235 0x1) 48 0x504090e1404001f00030001000f))) (_V 27 0x4a02be8a3d6e3998354a344b3312324a2f972b4e281b266c23962101300a752c693861985d2851304688380830d82c04c028801440a15b01018080bd0281))) (_V 22 0x29ce940e2e0d6b0d210cc90c940c780ac05902a81b2501080a8405c029d841ab81854175c116c0b01700a22441db00cf00810e0281))) (_J 12 (_J 23 _l15 (_J 23 (_V 20 0x123b283a02393c38023702320b303e2d012c1e280b20091e051c0b180b130611060f060a28023c01) (_V 20 (iY We 64 0xc000c000c0004001c001c00070005000d003e03030c001e0e000200010d01)))) (_J 23 (_V 21 W2) (_J 23 _l9 (_V 20 (iY Wu 87 0xda7402d0cfb4099043218d0b10e1ab417bdb42da86a082801f9703108805a8b116c006003e000eb)))))) (_C 18 0 (_V 3 0x2370136011f) (_J 12 (_J 23 (_V 21 W3) (_J 23 (_C 7 (-1) (_V 7 0x43f023c01300228011801130107) (_J 38 (_V 26 (kS Wg 320 0x103f1a03100510021c0d060d 48 0x5040f03020e14020a051e3e0504090e1404001f00030001000f)) (_V 24 0x1c3c623994376435193306323e314b2b6428092624233221341d191a641822173211360e120b34086c0524040202fc01))) (_V 22 (iY (iY (sD W2 16 391 0x10007) 108 0x4c0000000001) 0 0xe0e838f0281)))) (_J 12 (_J 23 (_V 19 0x483a58372c35023308323b30ec2a782804212a20021a671854173b132e11180f180a1107f001) (_J 23 (_V 20 0x123c283b023a3c39023802320b303e2d012c1e280b20091e051c0b180b130611060f060a28023c01) (_V 20 (iY We 64 0xd000f000d000b001c001c00070005000d003e03030c001e0e000200010d01)))) (_J 23 (_V 21 (iY W3 332 0x1)) (_J 23 (_V 20 (iY _hu 284 0x7000100000004000000f)) (_V 20 0x6d3b01680ae405a02b80c325a3001680ab6d0a004950081007e686004302975a134011200f240b1907040301f40a0805a0281))))))))))
   51
   ⟨⟨⟨(_8 ((n).le) ((n).ge) hH ((p).le) ((p).ge) ((q).le) ((q).ge) ha),⟨(_4 ((A).le) ((A).ge) B l),⟨⟨(V).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩)),(r).le⟩,⟨(r).ge,W⟩⟩⟩⟩,⟨⟨⟨⟨(u).imp (fun _x=>⟨(_x).le,(_x).ge⟩) (fun _x=>⟨(_x).le,(_x).ge⟩),C⟩,⟨D,(E).le⟩⟩,⟨⟨(E).ge,hg⟩,⟨v,(G).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (((_x).2).le) (((_x).2).ge))) (fun _x=>(_x).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (_2 ((((_x).2).1).le) ((((_x).2).1).ge)) (_2 ((((_x).2).2).le) ((((_x).2).2).ge)))) (fun _x=>⟨(_x).1,(_4 ((((_x).2).1).le) ((((_x).2).1).ge) ((((_x).2).2).le) ((((_x).2).2).ge))⟩))⟩⟩⟩,⟨(_4 hh ((j).le) ((j).ge) hm),⟨⟨y,i⟩,⟨ho,⟨(F).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩)),(wa).imp (fun _x=>_x) (fun _x=>⟨(_x).le,(_x).ge⟩)⟩⟩⟩⟩⟩⟩,⟨⟨(_8 ((s).le) ((s).ge) ((c).le) ((c).ge) I wb wc ((J).le)),⟨(_4 ((J).ge) wd ((K).le) ((K).ge)),⟨⟨we,(z).imp (fun _x=>⟨(_x).le,(_x).ge⟩) (fun _x=>⟨(_x).le,(_x).ge⟩)⟩,⟨L,⟨M,wf⟩⟩⟩⟩⟩,(_6 _bad (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (le_refl (0:ℤ)) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))))⟩⟩
   (by decide+kernel)
private lemma l1x
  (a h o g b yd zd P t m yy zz M e k kr Di R Q x O N d K:ℤ)
  (ha:a=1)(hh:2<=h)(ho:0<=o)(hg:0<=g)(U:0<=b)
  (wd:0<=yd)(we:0<=zd)(hP:0<=P)(wc:0<=t)(hm:0<=m)(V:m<=2*e)
  (I:yy=0\/yy=1)(B:a+h=2*o+yy)(E:o=2*M+zz)(G:e=o+2*g)
  (y:2*d-m=0\/2*d-m=1)(T:2*d<=k)
  (wb:(2*m<=e/\Di<=0)\/(e<=2*m/\Di<=2*m-e))
  (F:(d<=e-m/\d<=a+2*R)\/e-m-a=2*R)
  (W:g-R-K<=P)
  (i:(e-d-h<=0/\K=0)\/(0<=e-d-h/\2*K-(e-d-h)=0)\/(0<=e-d-h/\2*K-(e-d-h)=1))
  (v:P=M+2*t)
  (S:(t=g+zd/\g+zd<=b+yd)\/(t=b+yd/\b+yd<=g+zd)\/(g+zd=b+yd/\g+zd<=t))
  (s:Q=t+(R-b))(r:k=2*kr)
  (j:Di=-(o+2*Q))(n:x=M+t)(q:O=kr-2*x)
  (p:N=k+R-b)
  (D:18<=a+zz+4*N)
  (f H L:ℤ)(hH:16<=H)(w:0<=f)(l:b-H<=f)
  (c:4*L=zd+4*x+3*O-N-zz)
  (C:(b=0/\zz=0)\/(b=H/\zd=0/\zz=1)\/(2*H<=b/\zd=0/\zz=1))
  (wa:16*L<=5*H\/6*H<=16*L):
  11*(b-R)<=3*k+30*x+6*zz+3*f+(-13):=by
 suffices u:11*(b-R)-(3*k+30*x+6*zz+3*f) <=-13 by linarith only[u]
 have wf:0<=yy:=by rcases I with h | h<;>omega
 have J:yy<=1:=by rcases I with h | h<;>omega
 have z:0<=2*d-m:=by rcases y with h | h<;>omega
 have A:2*d-m<=1:=by rcases y with h | h<;>omega
 by_contra! _bad
 let _l0:=_V 15 WO
 let UO:=_V 17 (iY (sD WO 32 256 0x3) 0 0x1a051a181f041f0b74020c027801)
 let _l2:=_V 21 0xcf42b703700ad806e02b401b80ac360bd30b811e02addc2901b40a981096c092448c0b002a201b00a7f6064108028ee40b01270a20210028605040a0c0da0281
 let _l3:=_V 23 0x30cdc07602b6203502580ad008e02b34030102f142e962c02580aac40a804b02a60f23201f10199617961320113c0b47083c0301d80a080960281
 let _l4:=_V 20 WP
 let _l5:=_V 20 (kS WP 140 0x402d00022bb424ffb8eed990413d8e1fc6895ac3ba117994dd8ee418d81 49 0x3800001d)
 let _l6:=_V 23 0x3637ca34192f062ea62d65297e2609242421321f1a1e981d1919981722164c11360f120c1a076c0524040202fc01
 let _l7:=_V 20 WB
 let _l8:=_V 20 0x1d4d804402b42c2f0c2e01100ab620a6d098248d607c107ae074b066e05c705970449030341c900c500805a0281
 let _l9:=_V 22 Wa
 let _l10:=_V 20 (iY WB 294 0x483764ec11e3ca02d)
 let _l11:=_V 20 WC
 let _l12:=_V 20 (iY WC 264 0x4836fce934ec11e3ca02d)
 let _l13:=_V 20 0x24375036043578340433042e1f2c7c2b022a3c26161e141d33171f1316110c100c0b090850027801
 let _l14:=_V 20 0x2436043578340433042e1f2c7c2b022a3c26161e141d33175c161f1316110c100c0c0908ac027801
 let _l15:=_V 19 0x24374c364c34162f042e132c4c2b3c262c1f0c1a1619131713130c110c100c0b13084c027801
 let _l16:=_V 19 0x2737583658345833102f042e162c582b3c260323201f1019161716130c0b13080c0358027801
 let _l17:=_V 19 0x273658345833102f042e162c582b3c260323201f10191617641616130c0c13080c03bc027801
 let _l18:=_V 18 0x168d708d008c0d4bc28bb08b584a65899a87e5874d466585c1059a8447840782c081c04b0281
 let _l19:=_V 19 0x27350c30042f042e1c2c70283c260323081f041d0419201718161c1308110c0b0d080c037801
 let _l20:=_V 19 0x123578311c30082e172c0e293c260e250623781b171740165c151713180b78092d081803f001
 let _l21:=_V 19 0x24374c3678347833042e1e2c782b3c26161e161d011a34171e1317110c100c0b08084c027801
 let _l22:=_V 19 0x243678347833042e1e2c782b3c26161e161d011a341758161e1317110c100c0c0808a4027801
 let _l23:=_V 18 0x6cd568c4a8c030b968a56898b094248c0876d06d705d8058b844902ed0248420900c05a0281
 let _l24:=_V 18 WQ
 let _l25:=_V 18 (iY WQ 256 0x20007)
 let _l26:=_V 18 (iY WM 32 0x100030000000300010001001f0001000f)
 let _l27:=_V 18 (iY WN 32 0x1000300000003000100030001001f0007000f)
 let _l28:=_V 18 (iY WQ 75 0x5c06580e00002c001)
 let _l29:=_V 18 (sD WL 32 0 0x70d0c0839050307071605270c1b070019131a54123a0d06023c01)
 let _l30:=_V 18 0x363576341f2f062e762d3b295a263e1f021e5c1d1f195c17041640111210120b0207b401
 let _l31:=_V 17 0x2735042e222c082a78283c2608250323101e22172016101522130c0b0f080c037801
 let _l32:=_V 17 W4
 let _l33:=_V 17 (iY W4 240 0x7)
 exact Hc 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L H) (_B 2 (_L P) (_L R))) (_B 4 (_L O) (_B 5 (_L a) (_L L)))) (_B 9 (_B 7 (_L f) (_B 8 (_L M) (_L d))) (_B 11 (_B 10 (_L Q) (_L g)) (_B 12 (_L b) (_L h))))) (_B 20 (_B 16 (_B 14 (_L k) (_B 15 (_L kr) (_L Di))) (_B 18 (_B 17 (_L m) (_L o)) (_B 19 (_L K) (_L N)))) (_B 23 (_B 21 (_L e) (_B 22 (_L t) (_L x))) (_B 25 (_B 24 (_L yd) (_L yy)) (_B 26 (_L zd) (_L zz))))))
   (_B 29 (_B 14 (_B 7 (_B 3 (_B 1 (_L (jJ (_v 22) (_a (_v 7) (_v 21)))) (_B 2 (_L (jJ (_a (_v 7) (_v 21)) (_v 22))) (_L (jJ (_n 16) (_v 0))))) (_B 5 (_B 4 (_L (jJ (_v 19) (_s (_a (_v 13) (_v 2)) (_v 11)))) (_L (jJ (_s (_a (_v 13) (_v 2)) (_v 11)) (_v 19)))) (_B 6 (_L (jJ (_v 3) (_s (_v 14) (_m 2 (_v 22))))) (_L (jJ (_s (_v 14) (_m 2 (_v 22))) (_v 3)))))) (_B 10 (_B 8 (_L (jJ (_v 4) (_n 1))) (_B 9 (_L (jJ (_n 1) (_v 4))) (_L (jJ (_v 1) (_a (_v 7) (_m 2 (_v 21))))))) (_B 12 (_B 11 (_L (jJ (_a (_v 7) (_m 2 (_v 21))) (_v 1))) (_L (_p (_v 6)))) (_B 13 (_L (jJ (_s (_v 11) (_v 0)) (_v 6))) (_L (jQ (Bp (Bp (jJ (_v 21) (_a (_v 10) (_v 25))) (jJ (_a (_v 10) (_v 25)) (_v 21))) (jJ (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23)))) (jQ (Bp (Bp (jJ (_v 21) (_a (_v 11) (_v 23))) (jJ (_a (_v 11) (_v 23)) (_v 21))) (jJ (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (Bp (Bp (jJ (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23))) (jJ (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (jJ (_a (_v 10) (_v 25)) (_v 21)))))))))) (_B 21 (_B 17 (_B 15 (_L (jJ (_v 13) (_m 2 (_v 14)))) (_B 16 (_L (jJ (_m 2 (_v 14)) (_v 13))) (_L (jJ (_m 2 (_v 8)) (_v 13))))) (_B 19 (_B 18 (_L (_p (_s (_m 2 (_v 8)) (_v 16)))) (_L (jJ (_s (_m 2 (_v 8)) (_v 16)) (_n 1)))) (_B 20 (_L (jJ (_a (_v 4) (_v 12)) (_a (_m 2 (_v 17)) (_v 24)))) (_L (jJ (_a (_m 2 (_v 17)) (_v 24)) (_a (_v 4) (_v 12))))))) (_B 25 (_B 23 (_B 22 (_L (_p (_v 10))) (_L (jQ (Bp (Bp (jJ (_v 11) (_n 0)) (jJ (_n 0) (_v 11))) (Bp (jJ (_v 26) (_n 0)) (jJ (_n 0) (_v 26)))) (jQ (Bp (Bp (jJ (_v 11) (_v 0)) (jJ (_v 0) (_v 11))) (Bp (Bp (jJ (_v 25) (_n 0)) (jJ (_n 0) (_v 25))) (Bp (jJ (_v 26) (_n 1)) (jJ (_n 1) (_v 26))))) (Bp (jJ (_m 2 (_v 0)) (_v 11)) (Bp (Bp (jJ (_v 25) (_n 0)) (jJ (_n 0) (_v 25))) (Bp (jJ (_v 26) (_n 1)) (jJ (_n 1) (_v 26))))))))) (_B 24 (_L (jJ (_n 2) (_v 12))) (_L (jJ (_v 15) (_g (_a (_v 17) (_m 2 (_v 9)))))))) (_B 27 (_B 26 (_L (jJ (_g (_a (_v 17) (_m 2 (_v 9)))) (_v 15))) (_L (_p (_v 16)))) (_B 28 (_L (jJ (_s (_s (_v 10) (_v 2)) (_v 18)) (_v 1))) (_L (_p (_v 17)))))))) (_B 43 (_B 36 (_B 32 (_B 30 (_L (jQ (Bp (jJ (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 0)) (Bp (jJ (_v 18) (_n 0)) (jJ (_n 0) (_v 18)))) (jQ (Bp (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (Bp (jJ (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 0)) (jJ (_n 0) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12)))))) (Bp (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (Bp (jJ (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 1)) (jJ (_n 1) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))))))))) (_B 31 (_L (jQ (Bp (jJ (_v 8) (_s (_v 20) (_v 16))) (jJ (_v 8) (_a (_v 4) (_m 2 (_v 2))))) (Bp (jJ (_s (_s (_v 20) (_v 16)) (_v 4)) (_m 2 (_v 2))) (jJ (_m 2 (_v 2)) (_s (_s (_v 20) (_v 16)) (_v 4)))))) (_L (jJ (_v 9) (_a (_v 21) (_s (_v 2) (_v 11))))))) (_B 34 (_B 33 (_L (jJ (_a (_v 21) (_s (_v 2) (_v 11))) (_v 9))) (_L (jJ (_m 4 (_v 5)) (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26))))) (_B 35 (_L (jJ (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)) (_m 4 (_v 5)))) (_L (jJ (_n 18) (_a (_a (_v 4) (_v 26)) (_m 4 (_v 19)))))))) (_B 39 (_B 37 (_L (jQ (jJ (_m 16 (_v 5)) (_m 5 (_v 0))) (jJ (_m 6 (_v 0)) (_m 16 (_v 5))))) (_B 38 (_L (jQ (Bp (jJ (_m 2 (_v 16)) (_v 20)) (jJ (_v 15) (_n 0))) (Bp (jJ (_v 20) (_m 2 (_v 16))) (jJ (_v 15) (_s (_m 2 (_v 16)) (_v 20)))))) (_L (jJ (_v 17) (_a (_m 2 (_v 7)) (_v 26)))))) (_B 41 (_B 40 (_L (jJ (_a (_m 2 (_v 7)) (_v 26)) (_v 17))) (_L (_p (_v 21)))) (_B 42 (_L (jJ (_v 20) (_a (_v 17) (_m 2 (_v 10))))) (_L (jJ (_a (_v 17) (_m 2 (_v 10))) (_v 20))))))) (_B 50 (_B 46 (_B 44 (_L (_p (_v 23))) (_B 45 (_L (jJ (_v 24) (_n 1))) (_L (_p (_v 25))))) (_B 48 (_B 47 (_L (_lt (_n (-13)) (_s (_m 11 (_s (_v 11) (_v 2))) (_a (_a (_a (_m 3 (_v 13)) (_m 30 (_v 22))) (_m 6 (_v 26))) (_m 3 (_v 6)))))) (_L (_p (_n 0)))) (_B 49 (_L (_p (_n 0))) (_L (_p (_n 0)))))) (_B 54 (_B 52 (_B 51 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 53 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 56 (_B 55 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 57 (_L (_p (_n 0))) (_L (_p (_n 0)))))))))
   (_J 37 (_J 30 (_J 29 (_J 13 (_J 22 _l0 (_J 22 (_V 15 (iY WO 225 0x1)) UO)) (_J 13 (_J 22 _l0 (_J 22 (_V 21 WR) (_V 21 W5))) (_J 22 _l0 (_J 22 (_V 23 (kS WR 108 0x273784360b0220021406681b481d311c80052706f80d25091c39083d2a0321041 29 0x1)) (_V 23 0x9cd8b0d610d160cc40bc10b884b210ac58a8f0980c8c807c2c78847440664058844c2c4830307820300c04502827801))))) (_J 29 (_J 13 (_J 22 (_V 16 0x27351030042e1e2c78283c260323081a1e1720161e1308110c0b0b080c037801) (_J 22 _l24 UO)) (_J 13 (_J 22 _l0 (_J 22 _l15 (_V 19 0x24364c34162f042e132c4c2b3c262c1f0c1a161913174c1613130c110c100c0b130898027801))) (_J 22 _l25 (_J 22 _l16 _l17)))) (_J 13 (_J 22 _l0 (_J 22 _l24 UO)) (_J 13 (_J 22 _l0 (_J 22 _l15 (_V 17 W6))) (_J 22 _l25 (_J 22 _l16 _l17)))))) (_J 29 (_J 13 (_J 22 _l31 (_J 22 (_V 20 0x1d4dd60d8b0c170bc30b8b0b2c0a2d098248ee07cb07458697064b04c5848902d3c20900d600805a0281) (_V 20 0x1d4d8b0c170bc30b8b0b2c0a2d098248ee07cb07458697065f058b04c584890313c20900f500805a0281))) (_J 13 (_J 22 _l31 (_J 22 (_V 21 0x30cdc0e802b601e80ad409602b401e80acc50b804402ac04400aafd0a804b02a66c250f23501e01100a74044029388123c0bb1083c0303a00a080960281) (_V 21 0x30cd807a02b502580ad007a02b3142e01100ab011002abf42a012c0a99b0943c8d4078044029d03a00a58044029388123c0bb1083c0307400a080960281))) (_J 22 (_V 19 0x273520342033042e222c202b082a58283c2608250323101e2217101522130c0b0f080c037801) (_J 22 (_V 22 0x1d4dc04202b6b034b0332c305c2f0c2e2c2cb02bb4260923b81f2c1d161a5c192c131612240b4f08240301080a0805a0281) (_V 22 0x1d4dac0d2c0ccb0c170bc30b8b0b2c0aed098248ee07cb0745869706404b02962c131612240c4f08240302340a0805a0281))))) (_J 29 (_J 13 (_J 22 _l32 (_J 22 _l26 _l27)) (_J 13 (_J 22 (_V 19 0x17351031042e0e2c102938282c260323201b081a1e1720160e1308110c0b20090b080c037801) (_J 22 _l12 _l10)) (_J 22 _l33 (_J 22 _l11 _l7)))) (_J 13 (_J 22 _l32 (_J 22 _l26 _l27)) (_J 13 (_J 22 (_V 17 0x75350c2e5a2c01680aa2d0984094248cc0788075e85d8059684c4044902c8420900c05a0281) (_J 22 _l12 _l10)) (_J 22 _l33 (_J 22 _l11 _l7))))))) (_J 30 (_J 29 (_J 13 (_J 22 (_V 20 0x1d4d480d0c0bc30b880b4e8b040a7a0a2d098248d807d0078c064e85ce84c8044902cc420900c05a0281) (_J 22 (_V 20 0x1d4dc80d0c0bc30b880b4e8b040a7a0a2d098248d807d0078c064e85ce84c8044902cc420900c05a0281) (_V 19 0x2436162f042e132c4c283c262c1f161e011a161913170c16131317110c100c0c13080c027801))) (_J 13 (_J 22 (_V 18 0x27351030042e202c042a78283c2604250323201720160815201308110c0b0d080c037801) (_J 22 (_V 20 (kS Wt 278 0x120d886c03dadeee5113ca009 46 0x1000300030000000000010003001f0001000f)) (_V 20 Wb))) (_J 22 (_V 22 0x1b80adb0cd408e02b402380acd00c040bc50ba58b008e02ab102a012c0a983c8c807c4066585c8056584c8044f02d1c20f00c0960281) (_J 22 (_V 21 (iY WR 266 0x2f000d)) (_V 21 (iY (iY (iY W5 296 0x2f000d) 136 0x5) 32 0x1c00000000007)))))) (_J 29 (_J 13 (_J 22 _l18 (_J 22 _l28 _l29)) (_J 13 (_J 22 _l19 (_J 22 _l4 _l5)) (_J 22 (_V 16 0x3635b4332130062eb42d5a295a2635258f1d8f1742166a111210120b2107b401) (_J 22 _l3 _l9)))) (_J 13 (_J 22 _l18 (_J 22 _l28 _l29)) (_J 13 (_J 22 _l19 (_J 22 _l4 _l5)) (_J 22 (_V 19 0xc33501c00acc10c130bc50b807002ade029012c0a983c8e607c04b029d4c19012c0a5c205a6044f02c4c1cf00c0960281) (_J 22 _l3 _l9)))))) (_J 29 (_J 13 (_J 22 (_V 17 0x17352031042e162c38282c260323201b16172016201516130c0b200913080c037801) (_J 22 (_J 36 (_V 21 0x1b4ddd0d8e8d0e8c074bc28ba58b474a4e8985c904c8d7088e87c74662838782c9c200450286a80301027401) (_V 23 0x16398a3598313230192f062e1929322609242421321f981b19192216360f660d120c980932086c0524040202fc01)) (_V 20 0x64d980d6e0c560c0b0bc30b8b0a56098248d607ee06cb064705980349032e0253c20900c500805a0281))) (_J 13 (_J 22 _l20 (_J 22 (_V 22 0x1537a036d4352434d43366310730082e3e2cf82b372a45263e1d661b3e1307121810180b66094508a002f001) (_V 22 0x54db50d490d350cd98c41cc020b8f8b3e0acdca91498f875986e8058f84c1c486040602d982514200500282f001))) (_J 22 _l20 (_J 22 (_V 22 0x1a3750362c357c3450331431042e1f2c7c2b0c2a32260c1e141b1f171f130c110c100c0b1409130850027801) (_V 22 0x1a362c357c3450331431042e1f2c7c2b0c2a32260c1e141b1f175c161f130c110c100c0c14091308ac027801))))) (_J 29 (_J 13 (_J 22 _l30 (_J 22 (_J 36 _l2 _l6) _l8)) (_J 13 (_J 22 _l23 (_J 22 _l13 _l14)) (_J 22 (_V 17 0x1d4d405a02b30c2e01680ab6d0a6d098b094248cc078044029d01100a5d805a2044902ce41c900c05a0281) (_J 22 _l21 _l22)))) (_J 13 (_J 22 _l30 (_J 22 (_J 36 _l2 _l6) _l8)) (_J 13 (_J 22 _l23 (_J 22 _l13 _l14)) (_J 22 (_V 16 0x3635b433062eb42d5a295a261f25211e9a1d9a1742165f111210120b2107b401) (_J 22 _l21 _l22))))))))
   47
   ⟨⟨⟨(_4 ((n).le) (_2 ((n).ge) hH) (_2 ((p).le) ((p).ge)) (_2 ((q).le) ((q).ge))),⟨⟨(ha).le,⟨(ha).ge,(v).le⟩⟩,⟨⟨(v).ge,w⟩,⟨l,(S).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩))⟩⟩⟩⟩,⟨(_4 ((r).le) (_2 ((r).ge) T) (_2 z A) (_2 ((B).le) ((B).ge))),⟨⟨⟨hg,(C).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (((_x).2).le) (((_x).2).ge))) (fun _x=>(_x).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (_2 ((((_x).2).1).le) ((((_x).2).1).ge)) (_2 ((((_x).2).2).le) ((((_x).2).2).ge)))) (fun _x=>⟨(_x).1,(_4 ((((_x).2).1).le) ((((_x).2).1).ge) ((((_x).2).2).le) ((((_x).2).2).ge))⟩))⟩,⟨hh,(j).le⟩⟩,(_4 ((j).ge) hm W ho)⟩⟩⟩,⟨⟨⟨⟨(i).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩)),⟨(F).imp (fun _x=>_x) (fun _x=>⟨(_x).le,(_x).ge⟩),(s).le⟩⟩,(_4 ((s).ge) ((c).le) ((c).ge) D)⟩,(_4 wa (_2 wb ((E).le)) (_2 ((E).ge) wc) (_2 ((G).le) ((G).ge)))⟩,(_8 wd (_2 J we) (_2 _bad (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))))⟩⟩
   (by decide+kernel)
private lemma l1P
  (a h o g b yd zd P t m yy zz O e k kr Di R T x S Q d M:ℤ)
  (ha:0<=a)(hh:(-1)<=h)(ho:(-1)<=o)(hg:0<=g)(u:0<=b)
  (wd:0<=yd)(we:0<=zd)(hP:0<=P)(wc:0<=t)(hm:0<=m)(w:m<=2*e)
  (K:yy=0\/yy=1)(D:a+h=2*o+yy)(I:o=2*O+zz)(J:e=o+2*g)
  (A:2*d-m=0\/2*d-m=1)(V:2*d-2<=k)
  (wb:(2*m<=e/\Di<=2)\/(e<=2*m/\Di<=2*m-e+2))
  (F:(d<=e-m/\d-1<=a+2*R)\/e-m-1-a=2*R)
  (W:g-1-R-M<=P)
  (i:(e-d-h-1<=0/\M=0)\/(0<=e-d-h-1/\2*M-(e-d-h-1)=0)\/(0<=e-d-h-1/\2*M-(e-d-h-1)=1))
  (y:P=O+2*t)
  (U:(t=g+zd/\g+zd<=b+yd)\/(t=b+yd/\b+yd<=g+zd)\/(g+zd=b+yd/\g+zd<=t))
  (s:T=t+(R-b))(r:k=2*kr)
  (j:Di=-(o+2*T))(n:x=O+t)(q:S=kr-2*x)
  (p:Q=k+R-b)
  (G: -10<=a+zz+4*Q)
  (f H N:ℤ)(hH:16<=H)(z:0<=f)(l:b-H<=f)
  (c:4*N=zd+4*x+3*S-Q-zz)
  (E:(b=0/\zz=0)\/(b=H/\zd=0/\zz=1)\/(2*H<=b/\zd=0/\zz=1))
  (wa:16*N<=5*H\/6*H<=16*N):
  11*(b-R)<=3*k+30*x+6*zz+3*f+(28):=by
 suffices v:11*(b-R)-(3*k+30*x+6*zz+3*f)<=28 by linarith only[v]
 have wf:0<=yy:=by rcases K with h | h<;>omega
 have L:yy<=1:=by rcases K with h | h<;>omega
 have B:0<=2*d-m:=by rcases A with h | h<;>omega
 have C:2*d-m<=1:=by rcases A with h | h<;>omega
 by_contra! _bad
 let _l0:=_V 19 Wr
 let UO:=_V 18 (iY Wr 104 0x6372a041203001e120508031a3700001a070d03000000001d)
 let _l2:=_V 21 0x1b4e5d0e0e8d8e8c874c428c258bc74ace8a05c984c957090e884746a2838782c9c200450287a80401027401
 let _l3:=_V 19 WD
 let _l4:=_V 19 (kS WD 281 0x9 88 0x1402170100001600000000001b)
 let _l5:=_V 19 (iY Wr 104 0x123f000020071303000000001d)
 let _l6:=_V 18 Wl
 let _l7:=_V 18 Wm
 let _l8:=_V 17 Ws
 let _l9:=_V 16 0x1139103104300b2e262803252021101a0b180b130c0b2c0908080c042c037801
 let _l10:=_V 16 WS
 let _l11:=_V 20 0x2739583610310430582f032e262b3c28032520213620311b101a03180c1503131b110c0b0c047801
 let _l12:=_V 20 Wn
 let _l13:=_V 19 WE
 let _l14:=_V 18 (kS WE 183 0x101b9e0315011d0fb20c0f07a704159e93 102 0x13)
 let _l15:=_V 17 0x123826360b310230262f132b1e2816211e201d1b0b1a061715110610060c06023c01
 let _l16:=_V 15 (iY (BH Ws 32 224 0xf) 0 0x60001001b740d)
 exact Hc 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L H) (_B 2 (_L P) (_L R))) (_B 4 (_L S) (_B 5 (_L a) (_L N)))) (_B 9 (_B 7 (_L f) (_B 8 (_L O) (_L d))) (_B 11 (_B 10 (_L T) (_L g)) (_B 12 (_L b) (_L h))))) (_B 20 (_B 16 (_B 14 (_L k) (_B 15 (_L kr) (_L Di))) (_B 18 (_B 17 (_L m) (_L o)) (_B 19 (_L M) (_L Q)))) (_B 23 (_B 21 (_L e) (_B 22 (_L t) (_L x))) (_B 25 (_B 24 (_L yd) (_L yy)) (_B 26 (_L zd) (_L zz))))))
   (_B 30 (_B 15 (_B 7 (_B 3 (_B 1 (_L (jJ (_v 22) (_a (_v 7) (_v 21)))) (_B 2 (_L (jJ (_a (_v 7) (_v 21)) (_v 22))) (_L (jJ (_n 16) (_v 0))))) (_B 5 (_B 4 (_L (_p (_v 1))) (_L (jJ (_v 19) (_s (_a (_v 13) (_v 2)) (_v 11))))) (_B 6 (_L (jJ (_s (_a (_v 13) (_v 2)) (_v 11)) (_v 19))) (_L (jJ (_v 3) (_s (_v 14) (_m 2 (_v 22)))))))) (_B 11 (_B 9 (_B 8 (_L (jJ (_s (_v 14) (_m 2 (_v 22))) (_v 3))) (_L (_p (_v 4)))) (_B 10 (_L (jJ (_v 1) (_a (_v 7) (_m 2 (_v 21))))) (_L (jJ (_a (_v 7) (_m 2 (_v 21))) (_v 1))))) (_B 13 (_B 12 (_L (_p (_v 6))) (_L (jJ (_s (_v 11) (_v 0)) (_v 6)))) (_B 14 (_L (jQ (Bp (Bp (jJ (_v 21) (_a (_v 10) (_v 25))) (jJ (_a (_v 10) (_v 25)) (_v 21))) (jJ (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23)))) (jQ (Bp (Bp (jJ (_v 21) (_a (_v 11) (_v 23))) (jJ (_a (_v 11) (_v 23)) (_v 21))) (jJ (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (Bp (Bp (jJ (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23))) (jJ (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (jJ (_a (_v 10) (_v 25)) (_v 21)))))) (_L (jJ (_v 13) (_m 2 (_v 14)))))))) (_B 22 (_B 18 (_B 16 (_L (jJ (_m 2 (_v 14)) (_v 13))) (_B 17 (_L (jJ (_s (_m 2 (_v 8)) (_n 2)) (_v 13))) (_L (_p (_s (_m 2 (_v 8)) (_v 16)))))) (_B 20 (_B 19 (_L (jJ (_s (_m 2 (_v 8)) (_v 16)) (_n 1))) (_L (jJ (_a (_v 4) (_v 12)) (_a (_m 2 (_v 17)) (_v 24))))) (_B 21 (_L (jJ (_a (_m 2 (_v 17)) (_v 24)) (_a (_v 4) (_v 12)))) (_L (_p (_v 10)))))) (_B 26 (_B 24 (_B 23 (_L (_p (_v 11))) (_L (jQ (Bp (Bp (jJ (_v 11) (_n 0)) (jJ (_n 0) (_v 11))) (Bp (jJ (_v 26) (_n 0)) (jJ (_n 0) (_v 26)))) (jQ (Bp (Bp (jJ (_v 11) (_v 0)) (jJ (_v 0) (_v 11))) (Bp (Bp (jJ (_v 25) (_n 0)) (jJ (_n 0) (_v 25))) (Bp (jJ (_v 26) (_n 1)) (jJ (_n 1) (_v 26))))) (Bp (jJ (_m 2 (_v 0)) (_v 11)) (Bp (Bp (jJ (_v 25) (_n 0)) (jJ (_n 0) (_v 25))) (Bp (jJ (_v 26) (_n 1)) (jJ (_n 1) (_v 26))))))))) (_B 25 (_L (jJ (_n (-1)) (_v 12))) (_L (jJ (_v 15) (_g (_a (_v 17) (_m 2 (_v 9)))))))) (_B 28 (_B 27 (_L (jJ (_g (_a (_v 17) (_m 2 (_v 9)))) (_v 15))) (_L (_p (_v 16)))) (_B 29 (_L (jJ (_v 16) (_m 2 (_v 20)))) (_L (jJ (_s (_s (_s (_v 10) (_n 1)) (_v 2)) (_v 18)) (_v 1)))))))) (_B 45 (_B 37 (_B 33 (_B 31 (_L (jJ (_n (-1)) (_v 17))) (_B 32 (_L (jQ (Bp (jJ (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1)) (_n 0)) (Bp (jJ (_v 18) (_n 0)) (jJ (_n 0) (_v 18)))) (jQ (Bp (_p (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (Bp (jJ (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (_n 0)) (jJ (_n 0) (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1)))))) (Bp (_p (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (Bp (jJ (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (_n 1)) (jJ (_n 1) (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))))))))) (_L (jQ (Bp (jJ (_v 8) (_s (_v 20) (_v 16))) (jJ (_s (_v 8) (_n 1)) (_a (_v 4) (_m 2 (_v 2))))) (Bp (jJ (_s (_s (_s (_v 20) (_v 16)) (_n 1)) (_v 4)) (_m 2 (_v 2))) (jJ (_m 2 (_v 2)) (_s (_s (_s (_v 20) (_v 16)) (_n 1)) (_v 4)))))))) (_B 35 (_B 34 (_L (jJ (_v 9) (_a (_v 21) (_s (_v 2) (_v 11))))) (_L (jJ (_a (_v 21) (_s (_v 2) (_v 11))) (_v 9)))) (_B 36 (_L (jJ (_m 4 (_v 5)) (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)))) (_L (jJ (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)) (_m 4 (_v 5))))))) (_B 41 (_B 39 (_B 38 (_L (jJ (_n (-10)) (_a (_a (_v 4) (_v 26)) (_m 4 (_v 19))))) (_L (jQ (jJ (_m 16 (_v 5)) (_m 5 (_v 0))) (jJ (_m 6 (_v 0)) (_m 16 (_v 5)))))) (_B 40 (_L (jQ (Bp (jJ (_m 2 (_v 16)) (_v 20)) (jJ (_v 15) (_n 2))) (Bp (jJ (_v 20) (_m 2 (_v 16))) (jJ (_v 15) (_a (_s (_m 2 (_v 16)) (_v 20)) (_n 2)))))) (_L (jJ (_v 17) (_a (_m 2 (_v 7)) (_v 26)))))) (_B 43 (_B 42 (_L (jJ (_a (_m 2 (_v 7)) (_v 26)) (_v 17))) (_L (_p (_v 21)))) (_B 44 (_L (jJ (_v 20) (_a (_v 17) (_m 2 (_v 10))))) (_L (jJ (_a (_v 17) (_m 2 (_v 10))) (_v 20))))))) (_B 52 (_B 48 (_B 46 (_L (_p (_v 23))) (_B 47 (_L (jJ (_v 24) (_n 1))) (_L (_p (_v 25))))) (_B 50 (_B 49 (_L (_lt (_n 28) (_s (_m 11 (_s (_v 11) (_v 2))) (_a (_a (_a (_m 3 (_v 13)) (_m 30 (_v 22))) (_m 6 (_v 26))) (_m 3 (_v 6)))))) (_L (_p (_n 0)))) (_B 51 (_L (_p (_n 0))) (_L (_p (_n 0)))))) (_B 56 (_B 54 (_B 53 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 55 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 58 (_B 57 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 59 (_L (_p (_n 0))) (_L (_p (_n 0)))))))))
   (_J 39 (_J 32 (_J 31 (_J 13 (_J 23 _l0 (_J 23 _l9 _l8)) (_J 13 (_J 23 _l0 (_J 23 (_V 22 (kS Wb 120 0x120e404510b5c93ae43b4939e73d0a3bd9650165081f929b9887679a6d9c15f8ba30d 32 0x1c00000f9)) (_V 22 (kS Wb 120 0x120e1f0df4002a0037017700da47824e9ee63e5d7a83320b7f0642015d0700a80004d 34 0xb)))) (_J 23 _l0 (_J 23 (_V 22 (kS Wb 120 0x483901140ae0d0075487ebbad39e73d0a3bd9650165081f929b9887679a6d9c15f8ba30d 32 0x1c00000f9)) (_V 22 (kS Wb 120 0x48387c3701152a0130037017700da47824e9ee63e5d7a83320b7f0642015d0700a80004d 34 0xb)))))) (_J 31 (_J 13 (_J 23 UO (_J 23 _l9 _l8)) (_J 13 (_J 23 UO (_J 23 (_V 18 WF) (_V 18 WG))) (_J 23 UO (_J 23 (_V 19 (iY WF 240 0x27397f01200e0003)) (_V 19 (iY WG 256 0x27385f0e0003)))))) (_J 13 (_J 23 _l16 (_J 23 _l9 _l8)) (_J 13 (_J 23 _l14 (_J 23 (_V 16 W7) (_V 17 Wd))) (_J 23 _l14 (_J 23 (_V 17 (iY W7 208 0x12393401000e0003)) (_V 18 (iY Wd 240 0x24385c0e0003)))))))) (_J 31 (_J 13 (_J 23 _l3 (_J 23 _l6 _l7)) (_J 13 (_J 23 _l3 (_J 23 (_V 20 Wc) (_V 20 (kS Wc 143 0x8063001e002000080080006161921f45554c41ce224e4f25cab7c02b41ef4d311 47 0xe00000bd)))) (_J 23 _l3 (_J 23 (_V 20 (iY Wc 300 0xd10000001)) (_V 20 (kS Wc 143 0x8063001e06a800080000006161921f45554c41ce224e4f25cab7c02b41ef4d311 47 0xe00000bd)))))) (_J 31 (_J 13 (_J 23 _l4 (_J 23 _l6 _l7)) (_J 13 (_J 23 _l4 (_J 23 (_V 19 (kS Wl 96 0x243968016a0e300717023a1f481d1a073f0a3033443b0c033a09 25 0x35)) (_V 19 (kS Wm 98 0x90e1a038c01c5c08e87d2074681cfc28c0cd10ec300dc434841 26 0x3f)))) (_J 23 _l4 (_J 23 (_V 18 (iY Wl 240 0x3)) (_V 20 (kS Wm 98 0x90e130d9a034c01c5c08e87d2074681cfc28c0cd10ec300dc434841 26 0x3f)))))) (_J 13 (_J 23 _l16 (_J 23 _l6 _l7)) (_J 13 (_J 23 _l13 (_J 23 (_V 20 (kS WX 223 0x100010007000700010001000f 32 0x1f0001000f)) (_V 20 (kS WI 253 0x10007000700010001000f 46 0x1f0007000f)))) (_J 23 _l13 (_J 23 (_V 20 (kS WX 223 0x9071f9ae69bc23a79475a010001000f 32 0x1f0001000f)) (_V 20 (kS WI 253 0x9072c9bc23a79475a010001000f 46 0x1f0007000f))))))))) (_J 32 (_J 31 (_J 13 (_J 23 _l5 (_J 23 (_V 15 0x123926360b310230262f132b1e2816211e201d1b0b1a15110610060b3c01) (_V 17 (iY Ws 72 0x113c02070000000001)))) (_J 13 (_J 23 _l5 (_J 23 (_V 22 Wv) (_V 22 Ww))) (_J 23 _l5 (_J 23 (_V 22 (iY Wv 296 0x363924df7ad529ee9200b)) (_V 22 (iY Ww 340 0x363852d529ee9200b)))))) (_J 31 (_J 13 (_J 23 UO (_J 23 _l11 _l15)) (_J 13 (_J 23 UO (_J 23 (_V 22 (kS Wa 113 0x7bb06bb018002918d138f8d8e3482ba83ad850c1bb11f809c9e06cd87 25 0x3800047)) (_V 22 (iY Wa 112 0xe000206027006001e001e000200060006000e003e003e0003000f0001)))) (_J 23 UO (_J 23 (_V 22 (kS Wa 113 0x7bb06bb018302a98d138f8d8e3482ba83ad850c1bb11f809c9e06cd87 25 0x3800047)) (_V 22 (iY Wa 112 0xe000200020006001e001e000200060006000e003e003e0003000f0001)))))) (_J 13 (_J 23 (_V 16 0x123726360b310230262f132b1e28162101201d1f0b1a1d1815110610060b3c01) (_J 23 _l11 _l15)) (_J 13 (_J 23 (_V 19 0xbcdca8c8b8c440c0a8ba3ca17084b87c3478b8696061505ca84d7044c040c02f0827080c0780281) (_J 23 (_V 17 (kS Wd 96 0x1340e6e041202121e6e0344052c36070501034e0f 27 0xfd)) (_V 18 (iY Wd 82 0x90e1a039b81c48092074a8195030a4204404c4140009643d381)))) (_J 23 (_V 16 0x123726350b310230262f132b1e28162101201d1f0b1a1d1815110610060b3c01) (_J 23 (_V 22 0x27395838683668350832083104300b2e682d3c280325102108201e1e081a0b180b1308110c0b0c0458027801) (_V 22 0x2738683668350832083104300b2e682d3c280325102108201e1e081a0b1864170b1308110c0c0c04bc027801))))))) (_J 31 (_J 13 (_J 23 _l0 (_J 23 (_J 38 _l2 (_V 22 Wi)) (_V 19 (iY (BH Wn 16 265 0x3) 0 0x520228010000560f1c062c01001c16050e0bbe03)))) (_J 13 (_J 23 _l0 (_J 23 (_V 20 Wj) (_V 20 (kS Wj 96 0x1540f7c017c030005121e6a037e013e042a08003f04010702490b 26 0x1ff)))) (_J 23 _l0 (_J 23 (_V 20 (iY Wj 250 0x1001f)) (_V 20 (kS Wj 96 0x1540f780100030005121e6a037e013e042a08003f04010702490b 26 0x1ff)))))) (_J 31 (_J 13 (_J 23 _l10 (_J 23 (_J 38 _l2 (_V 24 (iY (sD Wi 32 345 0x17) 0 0x17000000380f14181f1d02067e0a100c6e04d8040202fc01))) _l12)) (_J 13 (_J 23 _l10 (_J 23 (_V 20 Wx) (_V 20 Wy))) (_J 23 _l10 (_J 23 (_V 21 (iY Wx 272 0x4839d001740e0003)) (_V 21 (iY Wy 302 0x4838a40e0003)))))) (_J 13 (_J 23 (_V 19 (iY (BH Wn 16 288 0xf) 0 0x52022f0100005a000a002d00000000070000be03)) (_J 23 (_J 38 _l2 (_V 24 (iY Wi 113 0xe1cb11b03053d839901938f268dad03a106a0059d83b71e031e1683ab021d868803))) _l12)) (_J 13 (_J 23 (_V 21 0x150dcc8cc90c4b0c270b805702a848219c20641d471c241ace18019c0a5d9056704e74461042102c09c0289020c0a0c14a0281) (_J 23 (_V 20 (kS Wj 216 0x9 32 0x1c030d060a0f1a020d01001b0503)) (_V 20 Wk))) (_J 23 (_V 19 (iY (BH Wn 16 272 0xf0003) 0 0x52022f0100005a000a002d00000000070000be03)) (_J 23 (_V 20 (kS Wj 216 0x4007c00000009 32 0x1c030d060a0f1a020d01001b0503)) (_V 20 (iY Wk 266 0x1001f))))))))))
   49
   ⟨⟨⟨(_4 ((n).le) (_2 ((n).ge) hH) (_2 hP ((p).le)) (_2 ((p).ge) ((q).le))),⟨(_4 ((q).ge) ha ((y).le) ((y).ge)),⟨⟨z,l⟩,⟨(U).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩)),(r).le⟩⟩⟩⟩,⟨(_4 ((r).ge) (_2 V B) (_2 C ((D).le)) (_2 ((D).ge) hg)),⟨⟨⟨u,(E).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (((_x).2).le) (((_x).2).ge))) (fun _x=>(_x).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (_2 ((((_x).2).1).le) ((((_x).2).1).ge)) (_2 ((((_x).2).2).le) ((((_x).2).2).ge)))) (fun _x=>⟨(_x).1,(_4 ((((_x).2).1).le) ((((_x).2).1).ge) ((((_x).2).2).le) ((((_x).2).2).ge))⟩))⟩,⟨hh,(j).le⟩⟩,(_4 ((j).ge) hm w W)⟩⟩⟩,⟨⟨⟨⟨ho,⟨(i).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩)),(F).imp (fun _x=>_x) (fun _x=>⟨(_x).le,(_x).ge⟩)⟩⟩,(_4 ((s).le) ((s).ge) ((c).le) ((c).ge))⟩,(_8 G wa wb ((I).le) ((I).ge) wc ((J).le) ((J).ge))⟩,(_8 wd (_2 L we) (_2 _bad (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))))⟩⟩
   (by decide+kernel)
private lemma l1y
  (a h o g b yd zd P t m yy zz O e k kr Di R T x S Q d M:ℤ)
  (ha:0<=a)(hh:(-1)<=h)(ho:(-1)<=o)(hg:0<=g)(u:0<=b)
  (wd:0<=yd)(we:0<=zd)(hP:0<=P)(wc:0<=t)(hm:0<=m)(w:m<=2*e)
  (K:yy=0\/yy=1)(D:a+h=2*o+yy)(I:o=2*O+zz)(J:e=o+2*g)
  (A:2*d-m=0\/2*d-m=1)(V:2*d-2<=k)
  (wb:(2*m<=e/\Di<=2)\/(e<=2*m/\Di<=2*m-e+2))
  (F:(d<=e-m/\d-1<=a+2*R)\/e-m-1-a=2*R)
  (W:g-1-R-M<=P)
  (i:(e-d-h-1<=0/\M=0)\/(0<=e-d-h-1/\2*M-(e-d-h-1)=0)\/(0<=e-d-h-1/\2*M-(e-d-h-1)=1))
  (y:P=O+2*t)
  (U:(t=g+zd/\g+zd<=b+yd)\/(t=b+yd/\b+yd<=g+zd)\/(g+zd=b+yd/\g+zd<=t))
  (s:T=t+(R-b))(r:k=2*kr)
  (j:Di=-(o+2*T))(n:x=O+t)(q:S=kr-2*x)
  (p:Q=k+R-b)
  (G: -11<=a+zz+4*Q)
  (f H N:ℤ)(hH:16<=H)(z:0<=f)(l:b-H<=f)
  (c:4*N=zd+4*x+3*S-Q-zz)
  (E:(b=0/\zz=0)\/(b=H/\zd=0/\zz=1)\/(2*H<=b/\zd=0/\zz=1))
  (wa:16*N<=5*H\/6*H<=16*N):
  11*(b-R)<=3*k+30*x+6*zz+3*f+(30):=by
 suffices v:11*(b-R)-(3*k+30*x+6*zz+3*f)<=30 by linarith only[v]
 have wf:0<=yy:=by rcases K with h | h<;>omega
 have L:yy<=1:=by rcases K with h | h<;>omega
 have B:0<=2*d-m:=by rcases A with h | h<;>omega
 have C:2*d-m<=1:=by rcases A with h | h<;>omega
 by_contra! _bad
 let _l0:=_V 18 (iY Wr 104 0x6372a0512020001120608021a3800011a060d0c000100001d)
 let UO:=_V 16 (iY WS 88 0x13a01001f0001000f000300011c00010200011b)
 let _l2:=_V 22 0x168e1d0dce8c50cc028bd28b824ace89c5c95708e18810c653045304228384834782ce82004502875c0401027401
 let _l3:=_V 19 (iY WD 112 0x10001001f00030001000f003f000100070001000f0001)
 let _l4:=_V 19 (iY WD 88 0x11201001f00030001000f003f140317000001160f000100001b)
 let _l5:=_V 19 (iY Wr 128 0x10001001f00030001000f00010001000700010001)
 let _l6:=_V 18 (iY Wl 96 0x1000f000300030001001f00010001000f000100010003)
 let _l7:=_V 18 (iY Wm 96 0xf000300030001001f00010001000f0001000100030001)
 let _l8:=_V 17 (iY Ws 80 0xf00030001001f00010001000f00010007000100030001)
 let _l9:=_V 16 (iY WS 96 0x10001001f0001000f000300010001000f0001)
 let _l10:=_V 15 WJ
 let _l11:=_V 20 (iY Wn 88 0xf000300010001001f00010001000f000152032f0600035a0f00012d)
 let _l12:=_V 19 (iY WE 126 0x10001001f0003000f0001003f000700010003000f0001)
 let _l13:=_V 18 (iY WE 102 0x20373c072a013a1e64071e0c4e072b3c26010003000f0001000013)
 let _l14:=_V 17 (iY (sD WJ 32 256 0xf) 0 0x13071301001b3a0d06023c01)
 let _l15:=_V 16 0x24384c351630042f4c2e262a3c272c20261e1f1a161926171f110c100c0b7801
 let _l16:=_V 15 0x24364c351630042f4c2e262a3c272c20131b1f1a16190c110c100c0b7801
 exact Hc 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L H) (_B 2 (_L P) (_L R))) (_B 4 (_L S) (_B 5 (_L a) (_L N)))) (_B 9 (_B 7 (_L f) (_B 8 (_L O) (_L d))) (_B 11 (_B 10 (_L T) (_L g)) (_B 12 (_L b) (_L h))))) (_B 20 (_B 16 (_B 14 (_L k) (_B 15 (_L kr) (_L Di))) (_B 18 (_B 17 (_L m) (_L o)) (_B 19 (_L M) (_L Q)))) (_B 23 (_B 21 (_L e) (_B 22 (_L t) (_L x))) (_B 25 (_B 24 (_L yd) (_L yy)) (_B 26 (_L zd) (_L zz))))))
   (_B 29 (_B 14 (_B 7 (_B 3 (_B 1 (_L (jJ (_v 22) (_a (_v 7) (_v 21)))) (_B 2 (_L (jJ (_a (_v 7) (_v 21)) (_v 22))) (_L (jJ (_n 16) (_v 0))))) (_B 5 (_B 4 (_L (_p (_v 1))) (_L (jJ (_v 19) (_s (_a (_v 13) (_v 2)) (_v 11))))) (_B 6 (_L (jJ (_s (_a (_v 13) (_v 2)) (_v 11)) (_v 19))) (_L (jJ (_v 3) (_s (_v 14) (_m 2 (_v 22)))))))) (_B 10 (_B 8 (_L (jJ (_s (_v 14) (_m 2 (_v 22))) (_v 3))) (_B 9 (_L (_p (_v 4))) (_L (jJ (_v 1) (_a (_v 7) (_m 2 (_v 21))))))) (_B 12 (_B 11 (_L (jJ (_a (_v 7) (_m 2 (_v 21))) (_v 1))) (_L (_p (_v 6)))) (_B 13 (_L (jJ (_s (_v 11) (_v 0)) (_v 6))) (_L (jQ (Bp (Bp (jJ (_v 21) (_a (_v 10) (_v 25))) (jJ (_a (_v 10) (_v 25)) (_v 21))) (jJ (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23)))) (jQ (Bp (Bp (jJ (_v 21) (_a (_v 11) (_v 23))) (jJ (_a (_v 11) (_v 23)) (_v 21))) (jJ (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (Bp (Bp (jJ (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23))) (jJ (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (jJ (_a (_v 10) (_v 25)) (_v 21)))))))))) (_B 21 (_B 17 (_B 15 (_L (jJ (_v 13) (_m 2 (_v 14)))) (_B 16 (_L (jJ (_m 2 (_v 14)) (_v 13))) (_L (jJ (_s (_m 2 (_v 8)) (_n 2)) (_v 13))))) (_B 19 (_B 18 (_L (_p (_s (_m 2 (_v 8)) (_v 16)))) (_L (jJ (_s (_m 2 (_v 8)) (_v 16)) (_n 1)))) (_B 20 (_L (jJ (_a (_v 4) (_v 12)) (_a (_m 2 (_v 17)) (_v 24)))) (_L (jJ (_a (_m 2 (_v 17)) (_v 24)) (_a (_v 4) (_v 12))))))) (_B 25 (_B 23 (_B 22 (_L (_p (_v 11))) (_L (jQ (Bp (Bp (jJ (_v 11) (_n 0)) (jJ (_n 0) (_v 11))) (Bp (jJ (_v 26) (_n 0)) (jJ (_n 0) (_v 26)))) (jQ (Bp (Bp (jJ (_v 11) (_v 0)) (jJ (_v 0) (_v 11))) (Bp (Bp (jJ (_v 25) (_n 0)) (jJ (_n 0) (_v 25))) (Bp (jJ (_v 26) (_n 1)) (jJ (_n 1) (_v 26))))) (Bp (jJ (_m 2 (_v 0)) (_v 11)) (Bp (Bp (jJ (_v 25) (_n 0)) (jJ (_n 0) (_v 25))) (Bp (jJ (_v 26) (_n 1)) (jJ (_n 1) (_v 26))))))))) (_B 24 (_L (jJ (_n (-1)) (_v 12))) (_L (jJ (_v 15) (_g (_a (_v 17) (_m 2 (_v 9)))))))) (_B 27 (_B 26 (_L (jJ (_g (_a (_v 17) (_m 2 (_v 9)))) (_v 15))) (_L (_p (_v 16)))) (_B 28 (_L (jJ (_v 16) (_m 2 (_v 20)))) (_L (jJ (_s (_s (_s (_v 10) (_n 1)) (_v 2)) (_v 18)) (_v 1)))))))) (_B 44 (_B 36 (_B 32 (_B 30 (_L (jJ (_n (-1)) (_v 17))) (_B 31 (_L (jQ (Bp (jJ (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1)) (_n 0)) (Bp (jJ (_v 18) (_n 0)) (jJ (_n 0) (_v 18)))) (jQ (Bp (_p (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (Bp (jJ (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (_n 0)) (jJ (_n 0) (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1)))))) (Bp (_p (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (Bp (jJ (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (_n 1)) (jJ (_n 1) (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))))))))) (_L (jQ (Bp (jJ (_v 8) (_s (_v 20) (_v 16))) (jJ (_s (_v 8) (_n 1)) (_a (_v 4) (_m 2 (_v 2))))) (Bp (jJ (_s (_s (_s (_v 20) (_v 16)) (_n 1)) (_v 4)) (_m 2 (_v 2))) (jJ (_m 2 (_v 2)) (_s (_s (_s (_v 20) (_v 16)) (_n 1)) (_v 4)))))))) (_B 34 (_B 33 (_L (jJ (_v 9) (_a (_v 21) (_s (_v 2) (_v 11))))) (_L (jJ (_a (_v 21) (_s (_v 2) (_v 11))) (_v 9)))) (_B 35 (_L (jJ (_m 4 (_v 5)) (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)))) (_L (jJ (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)) (_m 4 (_v 5))))))) (_B 40 (_B 38 (_B 37 (_L (jJ (_n (-11)) (_a (_a (_v 4) (_v 26)) (_m 4 (_v 19))))) (_L (jQ (jJ (_m 16 (_v 5)) (_m 5 (_v 0))) (jJ (_m 6 (_v 0)) (_m 16 (_v 5)))))) (_B 39 (_L (jQ (Bp (jJ (_m 2 (_v 16)) (_v 20)) (jJ (_v 15) (_n 2))) (Bp (jJ (_v 20) (_m 2 (_v 16))) (jJ (_v 15) (_a (_s (_m 2 (_v 16)) (_v 20)) (_n 2)))))) (_L (jJ (_v 17) (_a (_m 2 (_v 7)) (_v 26)))))) (_B 42 (_B 41 (_L (jJ (_a (_m 2 (_v 7)) (_v 26)) (_v 17))) (_L (_p (_v 21)))) (_B 43 (_L (jJ (_v 20) (_a (_v 17) (_m 2 (_v 10))))) (_L (jJ (_a (_v 17) (_m 2 (_v 10))) (_v 20))))))) (_B 51 (_B 47 (_B 45 (_L (_p (_v 23))) (_B 46 (_L (jJ (_v 24) (_n 1))) (_L (_p (_v 25))))) (_B 49 (_B 48 (_L (_lt (_n 30) (_s (_m 11 (_s (_v 11) (_v 2))) (_a (_a (_a (_m 3 (_v 13)) (_m 30 (_v 22))) (_m 6 (_v 26))) (_m 3 (_v 6)))))) (_L (_p (_n 0)))) (_B 50 (_L (_p (_n 0))) (_L (_p (_n 0)))))) (_B 55 (_B 53 (_B 52 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 54 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 57 (_B 56 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 58 (_L (_p (_n 0))) (_L (_p (_n 0)))))))))
   (_J 38 (_J 31 (_J 30 (_J 13 (_J 22 UO (_J 22 (_V 18 0x110e160c040bc98b6909ec08098784c6cc0696064984c7444c040c02e60249822600c0780281) _l8)) (_J 13 (_J 22 UO (_J 22 (_V 22 (kS Wb 120 0x120e004510bac93be4384938e73c0a24d9660165081b928798bb679e6d6015fcba3cd 32 0x1c00000f9)) (_V 22 (kS Wb 120 0x120ddf0db400ea00770137071a47424e9ee73e5a7a8c320a7f3942005d0400a80000d 34 0xb)))) (_J 22 UO (_J 22 (_V 22 (kS Wb 120 0x483801140adcd0035487eb8ad38e73c0a24d9660165081b928798bb679e6d6015fcba3cd 32 0x1c00000f9)) (_V 22 (kS Wb 120 0x48377c3601152a0d300770137071a47424e9ee73e5a7a8c320a7f3942005d0400a80000d 34 0xb)))))) (_J 30 (_J 13 (_J 22 _l9 (_J 22 _l15 _l8)) (_J 13 (_J 22 _l9 (_J 22 (_V 18 (iY WF 112 0x1000f00030003001f00030001000f00010001000f)) (_V 18 (iY WG 112 0xf00030003001f00030001000f00010001000f0001)))) (_J 22 _l9 (_J 22 (_V 19 (iY WF 112 0x27387f0e200d00020003001f00030001000f00010001000f)) (_V 19 (iY WG 112 0x27375f0d00020003001f00030001000f00010001000f0001)))))) (_J 13 (_J 22 _l16 (_J 22 _l15 _l8)) (_J 13 (_J 22 _l13 (_J 22 (_V 17 (kS Wd 105 0x1a00b70389008900b7002202161c8383008127 27 0xfd)) (_V 17 (iY Wd 96 0xf00030003001f00030001000f00030001000f0001)))) (_J 22 _l13 (_J 22 (_V 18 (kS Wd 105 0x121c34078001b70309008900b7002202161c8383008127 27 0xfd)) (_V 18 (iY Wd 96 0x24375c0d00020003001f00030001000f00030001000f0001)))))))) (_J 30 (_J 13 (_J 22 _l3 (_J 22 _l6 _l7)) (_J 13 (_J 22 _l3 (_J 22 (_V 20 (iY Wc 140 0x4000000f00000004000000300000004007c000c00000010007000f0001003f0001)) (_V 20 (kS Wc 140 0x38031800e0010000800400020b1390f92aaa620a710e72452e51befd5a0b7a69889 47 0xe00000bd)))) (_J 22 _l3 (_J 22 (_V 20 (iY Wc 140 0x4000000f000000040d1000300100004007c000c00000010007000f0001003f0001)) (_V 20 (kS Wc 140 0x38031800e0354000800000020b1390f92aaa620a710e72452e51befd5a0b7a69889 47 0xe00000bd)))))) (_J 30 (_J 13 (_J 22 _l4 (_J 22 _l6 _l7)) (_J 13 (_J 22 _l4 (_J 22 (_V 19 (kS Wl 96 0x2438680e6a0d3006171d3a1c481c1a083f0b303244380c0c3a09 25 0x35)) (_V 19 (kS Wm 98 0x90dda034c0185c74e87120706820fc2cc0c910e03031c430841 26 0x3f)))) (_J 22 _l4 (_J 22 (_V 18 (iY Wl 96 0x1000f000200030001001f00010001000f000100010003)) (_V 20 (kS Wm 98 0x90dd30d5a030c0185c74e87120706820fc2cc0c910e03031c430841 26 0x3f)))))) (_J 13 (_J 22 _l16 (_J 22 _l6 _l7)) (_J 13 (_J 22 _l12 (_J 22 (_V 20 (iY WC 128 0x4836fcd534e811efca06d01c0004000400000070001000100030001)) (_V 20 (iY WB 158 0x483764e811efca06d01c0004000400000070001000100030001)))) (_J 22 _l12 (_J 22 (_V 20 (iY WC 128 0xf0001000300000004001c0004000400000070001000100030001)) (_V 20 (iY WB 158 0x1000300000004001c0004000400000070001000100030001))))))))) (_J 31 (_J 30 (_J 13 (_J 22 UO (_J 22 _l10 (_V 17 (iY Ws 72 0xf00030001001f00010001000f0001110302000003000101)))) (_J 13 (_J 22 UO (_J 22 (_V 22 (iY Wv 96 0x4003c0004000c0004000c0004007c000c00000010007000f0001003f00010003)) (_V 22 (iY Ww 110 0xf00010003000100030001001f000300000004001c003c000400fc0004000c0000001)))) (_J 22 UO (_J 22 (_V 22 (iY Wv 96 0x363824d07ad429ee920cb004000c0004007c000c00000010007000f0001003f00010003)) (_V 22 (iY Ww 110 0xd8dd4b50a7ba4832c0100030001001f000300000004001c003c000400fc0004000c0000001)))))) (_J 30 (_J 13 (_J 22 _l0 (_J 22 _l10 _l14)) (_J 13 (_J 22 _l0 (_J 22 (_V 22 (kS Wa 112 0xe760276020006231b271e1b03690675065b0d1838623e01063c0e9b01 25 0x3800047)) (_V 22 (iY Wa 160 0x1000306017007001f00010001000700010001003f0001)))) (_J 22 _l0 (_J 22 (_V 22 (kS Wa 112 0xe760276020606531b271e1b03690675065b0d1838623e01063c0e9b01 25 0x3800047)) (_V 22 (iY Wa 160 0x1000300010007001f00010001000700010001003f0001)))))) (_J 13 (_J 22 (_V 15 (iY WJ 225 0x7)) (_J 22 _l10 _l14)) (_J 13 (_J 22 (_V 14 0x48362c30082f9829782758202a1f4c1d011b2c192d111810180bf001) (_J 22 (_V 20 (iY WP 172 0x3c0000001000000040004007c0004000400000070001003f0003)) (_V 17 (iY W6 160 0x1000100010001000100070001)))) (_J 22 (_V 16 0x123626340b30022f262e132a1e271620011f1d1e0b191d1715110610060b3c01) (_J 22 (_V 22 0x27385837703570340c310430042f0f2d702c3c27032408201a1d021b04190f170f1306110c0b0c0458027801) (_V 22 0x2737703570340c310430042f0f2d702c3c27032408201a1d021b04190f1764160f1306110c0c0c04bc027801))))))) (_J 30 (_J 13 (_J 22 _l5 (_J 22 (_J 37 _l2 (_V 22 (iY Wi 112 0x1000300010001001f00010001000f0003000100010001000700030001))) (_V 19 (iY Wn 90 0xd0e16805b0186c0c6401a0015c1584099819a0fc0004cc051c040004b)))) (_J 13 (_J 22 _l5 (_J 22 (_V 20 Wz) (_V 20 (kS Wz 96 0xf2a013e033e01001b090235013f071f0c153802020c060e0c2501 25 0x3bf)))) (_J 22 _l5 (_J 22 (_V 20 (iY Wz 249 0x1001f)) (_V 20 (kS Wz 96 0xf2a013c030001001b090235013f071f0c153802020c060e0c2501 25 0x3bf)))))) (_J 30 (_J 13 (_J 22 _l0 (_J 22 (_J 37 _l2 (_V 24 (iY Wi 113 0xe1c311a8305bd83190e138fa68d2d04210720051d83081f8b9d168214059d861783))) _l11)) (_J 13 (_J 22 _l0 (_J 22 (_V 20 (iY Wx 112 0x1000f00030001001f00030001000f0001003f00010003000f)) (_V 20 (iY Wy 126 0xf00030001001f00030001000f0001003f00010003000f0001)))) (_J 22 _l0 (_J 22 (_V 21 (iY Wx 112 0x4838d00e740d00020001001f00030001000f0001003f00010003000f)) (_V 21 (iY Wy 126 0x4837a40d00020001001f00030001000f0001003f00010003000f0001)))))) (_J 13 (_J 22 (_V 19 0x34366e3502321f30062f6e2e392a58273e20041c2b1b1f190217041613111210120b0409b401) (_J 22 (_J 37 _l2 (_V 24 (iY Wi 113 0xe1c311a8305bd83190e138fa68d2d04210720051d83371e831e96822b059d860803))) _l11)) (_J 13 (_J 22 (_V 18 0x48360230082f3b2dec29782704202a1f161b02193b1754163b1318111810180b1108f001) (_J 22 (_V 20 (kS Wk 120 0x54007c007c0000041b0163007e003e032a07020027066f 26 0x1c0003f)) (_V 20 (iY Wk 89 0x7800080018000800f8001800080038007801f8f021607800080000d)))) (_J 22 (_V 21 0x12360a320c30082f162d0a2a42271820161f141c111b0c192017401616131d111810180b6c095803f001) (_J 22 (_V 20 (kS Wk 120 0x54007c0078007c041b0163007e003e032a07020027066f 26 0x1c0003f)) (_V 20 (iY Wk 89 0x780008201be00800f8001800080038007801f8f021607800080000d))))))))))
   48
   ⟨⟨⟨(_4 ((n).le) (_2 ((n).ge) hH) (_2 hP ((p).le)) (_2 ((p).ge) ((q).le))),⟨⟨(q).ge,⟨ha,(y).le⟩⟩,⟨⟨(y).ge,z⟩,⟨l,(U).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩))⟩⟩⟩⟩,⟨(_4 ((r).le) (_2 ((r).ge) V) (_2 B C) (_2 ((D).le) ((D).ge))),⟨⟨⟨u,(E).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (((_x).2).le) (((_x).2).ge))) (fun _x=>(_x).imp (fun _x=>(_4 (((_x).1).le) (((_x).1).ge) (_2 ((((_x).2).1).le) ((((_x).2).1).ge)) (_2 ((((_x).2).2).le) ((((_x).2).2).ge)))) (fun _x=>⟨(_x).1,(_4 ((((_x).2).1).le) ((((_x).2).1).ge) ((((_x).2).2).le) ((((_x).2).2).ge))⟩))⟩,⟨hh,(j).le⟩⟩,(_4 ((j).ge) hm w W)⟩⟩⟩,⟨⟨⟨⟨ho,⟨(i).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩)),(F).imp (fun _x=>_x) (fun _x=>⟨(_x).le,(_x).ge⟩)⟩⟩,(_4 ((s).le) ((s).ge) ((c).le) ((c).ge))⟩,(_8 G wa wb ((I).le) ((I).ge) wc ((J).le) ((J).ge))⟩,(_8 wd (_2 L we) (_2 _bad (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))) (_2 (le_refl (0:ℤ)) (le_refl (0:ℤ))))⟩⟩
   (by decide+kernel)
private lemma cxx{k:oY}{n:TerminalPointNumbers}
  (data:aaH k n):
  (n.crossPolynomial=n.firstNumerator+n.secondDenominator /\
   n.firstNumerator+n.secondDenominator<=n.secondNumerator+n.firstDenominator) \/
  (n.crossPolynomial=n.secondNumerator+n.firstDenominator /\
   n.secondNumerator+n.firstDenominator<=n.firstNumerator+n.secondDenominator) \/
  (n.firstNumerator+n.secondDenominator=n.secondNumerator+n.firstDenominator /\
   n.firstNumerator+n.secondDenominator<=n.crossPolynomial):=by
 have a:=data.cross_low
 have b:=data.cross_upper_first
 have c:=data.cross_upper_second
 omega
private lemma cxy(n:TerminalPointNumbers):
  2*n.GP-n.effectivePole=0\/2*n.GP-n.effectivePole=1:=by
 unfold TerminalPointNumbers.GP;omega
private lemma i9b{k:oY}{n:TerminalPointNumbers}
  (data:aaH k n):
  (2*n.effectivePole<=n.wronskianOrder/\n.shiftedLoss<=2*k.qW) \/
  (n.wronskianOrder<=2*n.effectivePole /\
   n.shiftedLoss<=2*n.effectivePole-n.wronskianOrder+2*k.qW):=by
 have h:=data.aJQ
 rcases le_total (2*n.effectivePole) n.wronskianOrder with a | a
 ·left;exact⟨a,by rw[max_eq_left (by omega)] at h;omega⟩
 ·right;exact⟨a,by rw[max_eq_right (by omega)] at h;omega⟩
private lemma i9a{k:oY}{n:TerminalPointNumbers}
  (data:aaH k n):
  (n.GP<=n.wronskianOrder-n.effectivePole /\
   n.GP-k.qW<=n.leading+2*n.firstDirection) \/
  n.wronskianOrder-n.effectivePole-k.qW-n.leading=2*n.firstDirection:=by
 by_cases h:n.GP>n.wronskianOrder-n.effectivePole
 ·exact Or.inr (data.polar_exact h)
 ·left
  have a:n.GP<=n.wronskianOrder-n.effectivePole:=le_of_not_gt h
  have b:=data.polar_lower
  rw[min_eq_left a] at b
  exact⟨a,b⟩
private lemma i89{k:oY}{n:TerminalPointNumbers}:
  let a:=n.wronskianOrder-n.GP-n.middle-k.qW
  (a<=0/\n.HG k.qW=0) \/
  (0<=a/\2*n.HG k.qW-a=0) \/
  (0<=a/\2*n.HG k.qW-a=1):=by
 dsimp only[TerminalPointNumbers.HG]
 set a:=n.wronskianOrder-n.GP-n.middle-k.qW
 rcases le_total a 0 with b | b
 ·left;exact⟨b,by rw[max_eq_left b];decide⟩
 ·right
  rw[max_eq_right b]
  omega
lemma aaH.l1A{k:oY}{n:TerminalPointNumbers}
  (data:aaH k n)(v b e:ℤ)(x:16<=b)
  (d:4*v=n.secondDenominator+4*n.terminalDenominator +
   3*n.terminalVOrder-n.resultantDirection-n.finalSource)
  (a:0<=e)(c:n.secondNumerator-b<=e)
  (p:n.secondNumerator<=0\/b<=n.secondNumerator)
  (r:n.secondNumerator<=b\/2*b<=n.secondNumerator)
  (f:16*v<=5*b\/6*b<=16*v):
  11*(n.secondNumerator-n.firstDirection)<=3*n.determinant+30*n.terminalDenominator+6*n.finalSource+3*e+k.u4o:=by
 have o:=i9b data
 have m:=i9a data
 have l:=i89 (k:=k) (n:=n)
 have t:k.isNode=0 ->
   (n.secondNumerator=0/\n.finalSource=0)\/(n.secondNumerator=0/\n.finalSource=1) \/
   (n.secondNumerator=b/\n.secondDenominator=0/\n.finalSource=0) \/
   (2*b<=n.secondNumerator/\n.secondDenominator=0/\n.finalSource=0):=by
  intro z
  have y:=data.second_numerator_nonneg
  rcases p with C | D
  ·have s:n.secondNumerator=0:=by omega
   rcases data.second_source_simple with B | B
   ·exact Or.inl ⟨s,B⟩
   ·exact Or.inr (Or.inl ⟨s,B⟩)
  ·have u:n.secondDenominator=0:=by rcases data.coprime_second with h | h<;>omega
   have q:=data.exteriorY1 z (by omega)
   rcases r with A | w
   ·exact Or.inr (Or.inr (Or.inl ⟨by omega,u,q⟩))
   ·exact Or.inr (Or.inr (Or.inr ⟨w,u,q⟩))
 have j:k.isNode=1 ->
   (n.secondNumerator=0/\n.finalSource=0) \/
   (n.secondNumerator=b/\n.secondDenominator=0/\n.finalSource=1) \/
   (2*b<=n.secondNumerator/\n.secondDenominator=0/\n.finalSource=1):=by
  intro z
  have y:=data.second_numerator_nonneg
  have q:=data.originY1 z
  rcases p with C | D
  ·have s:n.secondNumerator=0:=by omega
   rw[s] at q;simp at q;exact Or.inl ⟨s,q⟩
  ·have u:n.secondDenominator=0:=by rcases data.coprime_second with h | h<;>omega
   rw[if_pos (by omega)] at q
   rcases r with A | w
   ·exact Or.inr (Or.inl ⟨by omega,u,q⟩)
   ·exact Or.inr (Or.inr ⟨w,u,q⟩)
 cases k with
 | exterior=>
  simp only[oY.qW,oY.u4o,mul_zero,add_zero,sub_zero] at o m l ⊢
  have g:=l1N
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.GP (n.HG 0)
   data.leading_nonneg (by simpa [oY.qW] using data.middle_lower)
   (by simpa [oY.qW] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (cxy n) (by simpa [oY.qW] using data.determinant_lower)
   o m (by simpa [oY.qW] using data.middle_plane) l
   data.umD (cxx data)
   data.amv data.det_eq data.Di data.D_eq data.V_eq data.S_eq
   e b v x a c d (t rfl) f
  simpa [TerminalPointNumbers.ctR] using g
 | high=>
  simp only[oY.qW,oY.u4o,mul_zero,add_zero,sub_zero] at o m l ⊢
  have g:=l1O
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.GP (n.HG 0)
   (data.high_leading rfl) (by simpa [oY.qW] using data.middle_lower)
   (by simpa [oY.qW] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (cxy n) (by simpa [oY.qW] using data.determinant_lower)
   o m (by simpa [oY.qW] using data.middle_plane) l
   data.umD (cxx data)
   data.amv data.det_eq data.Di data.D_eq data.V_eq data.S_eq
   (by have:=data.high_resultant rfl (Or.inl rfl);omega)
   e b v x a c d (j rfl) f
  simpa [TerminalPointNumbers.ctR] using g
 | exception=>
  simp only[oY.qW,oY.u4o,mul_zero,add_zero,sub_zero] at o m l ⊢
  have g:=l1M
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.GP (n.HG 0)
   (data.exception_leading rfl) (by simpa [oY.qW] using data.middle_lower)
   (by simpa [oY.qW] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (cxy n) (by simpa [oY.qW] using data.determinant_lower)
   o m (by simpa [oY.qW] using data.middle_plane) l
   data.umD (cxx data)
   data.amv data.det_eq data.Di data.D_eq data.V_eq data.S_eq
   (by have:=data.high_resultant rfl (Or.inr (Or.inl rfl));omega)
   e b v x a c d (j rfl) f
  simpa [TerminalPointNumbers.ctR] using g
 | three=>
  simp only[oY.qW,oY.u4o,mul_zero,add_zero,sub_zero] at o m l ⊢
  have g:=l1x
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.GP (n.HG 0)
   (data.three_leading rfl) (data.three_middle rfl)
   (by simpa [oY.qW] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (cxy n) (by simpa [oY.qW] using data.determinant_lower)
   o m (by simpa [oY.qW] using data.middle_plane) l
   data.umD (cxx data)
   data.amv data.det_eq data.Di data.D_eq data.V_eq data.S_eq
   (by have:=data.three_resultant rfl;omega)
   e b v x a c d (j rfl) f
  simpa [TerminalPointNumbers.ctR] using g
 | one=>
  simp only[oY.qW,oY.u4o,mul_one] at o m l ⊢
  have g:=l1P
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.GP (n.HG 1)
   data.leading_nonneg (by simpa [oY.qW] using data.middle_lower)
   (by simpa [oY.qW] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (cxy n) (by simpa [oY.qW] using data.determinant_lower)
   o m (by simpa [oY.qW] using data.middle_plane) l
   data.umD (cxx data)
   data.amv data.det_eq data.Di data.D_eq data.V_eq data.S_eq
   (by have:=data.one_resultant rfl;omega)
   e b v x a c d (j rfl) f
  simpa [TerminalPointNumbers.ctR] using g
 | zero=>
  simp only[oY.qW,oY.u4o,mul_one] at o m l ⊢
  have g:=l1y
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.GP (n.HG 1)
   data.leading_nonneg (by simpa [oY.qW] using data.middle_lower)
   (by simpa [oY.qW] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (cxy n) (by simpa [oY.qW] using data.determinant_lower)
   o m (by simpa [oY.qW] using data.middle_plane) l
   data.umD (cxx data)
   data.amv data.det_eq data.Di data.D_eq data.V_eq data.S_eq
   (by have:=data.zero_resultant rfl;omega)
   e b v x a c d (j rfl) f
  simpa [TerminalPointNumbers.ctR] using g
