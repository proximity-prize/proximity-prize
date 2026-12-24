import ProximityPrize.Benchmark.TargetLower

/- Standalone arithmetic of the 74 endpoint tests from Estuary018, including
   the finite-difference scan at h and h+1. The hypotheses connecting the
   rectangular loss to these tests still need the agreement update. -/
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000
set_option Elab.async false
namespace Terminal7101
abbrev agreement : ℕ := 178460
private abbrev ZN := ℕ × ℕ
private def znNat (n : ℕ) : ZN := (n, 0)
private def znAdd (a b : ZN) : ZN := (Nat.add a.1 b.1, Nat.add a.2 b.2)
private def znSub (a b : ZN) : ZN := (Nat.add a.1 b.2, Nat.add a.2 b.1)
private def znMul (a b : ZN) : ZN :=
  (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2), Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))
private def znScale (k : ℕ) (a : ZN) : ZN := (Nat.mul k a.1, Nat.mul k a.2)
private def znBeq (a : ZN) (z : ℕ) : Bool := Nat.beq a.1 (Nat.add a.2 z)
private def mnN (x y : ℕ) : ℕ := Nat.sub x (Nat.sub x y)
private def linEndN (base step bound cap : ℕ) : ℕ :=
  cond (Nat.blt base bound)
    (cond (Nat.beq step 0) cap (mnN cap (Nat.add (Nat.div (Nat.sub (Nat.sub bound 1) base) step) 1)))
    0
private def seedEnd1N (U v d R : ℕ) : ℕ :=
  cond (Nat.beq v 0) R (mnN R (Nat.sub (Nat.add (Nat.div U v) 1) d))
private def seedEndN (U0 U1 o0 o1 d R : ℕ) : ℕ :=
  seedEnd1N U1 o1 d (seedEnd1N U0 o0 d R)
private structure ZLine where
  b : ZN
  s : ZN
private structure ZQuad where
  c : ZN
  l : ZN
  q : ZN
private structure ZCubic where
  c0 : ZN
  c1 : ZN
  c2 : ZN
  c3 : ZN
private def zQuadOfLines (x y z w : ZN) : ZQuad :=
  ⟨znMul x z, znAdd (znMul x w) (znMul y z), znMul y w⟩
private def zLineSub (l r : ZLine) : ZLine := ⟨znSub l.b r.b, znSub l.s r.s⟩
private def zLineAddC (l : ZLine) (c : ZN) : ZLine := ⟨znAdd l.b c, l.s⟩
private def zLineScale (l : ZLine) (c : ZN) : ZLine := ⟨znMul c l.b, znMul c l.s⟩
private def zLineShift (l r : ZLine) (c : ZN) : ZLine :=
  ⟨znAdd l.b (znMul c r.b), znAdd l.s (znMul c r.s)⟩
private def zCubicLines (x y z : ZLine) : ZCubic :=
  let q := zQuadOfLines x.b x.s y.b y.s
  ⟨znMul q.c z.b, znAdd (znMul q.c z.s) (znMul q.l z.b),
   znAdd (znMul q.l z.s) (znMul q.q z.b), znMul q.q z.s⟩
private def zWindowCubic (L R xLine yLine : ZLine) (b d : ZN) : ZCubic :=
  let n := zLineSub R L
  let x := zLineShift xLine L b
  let y := zLineShift yLine L d
  let m := zLineAddC n (0, 1)
  let w := zLineAddC (zLineScale n (2, 0)) (0, 1)
  let f := zCubicLines n x y
  let g := zCubicLines n m (zLineShift (zLineScale x d) y b)
  let k := zCubicLines n m w
  let bd := znMul b d
  ⟨znAdd (znAdd (znScale 6 f.c0) (znScale 3 g.c0)) (znMul bd k.c0),
   znAdd (znAdd (znScale 6 f.c1) (znScale 3 g.c1)) (znMul bd k.c1),
   znAdd (znAdd (znScale 6 f.c2) (znScale 3 g.c2)) (znMul bd k.c2),
   znAdd (znAdd (znScale 6 f.c3) (znScale 3 g.c3)) (znMul bd k.c3)⟩
private def zPrefixCubic (p : ZQuad) (q : ZCubic) (n : ℕ) : ZN :=
  cond (Nat.beq n 0) (0, 0)
    (let m := Nat.sub n 1
     let t := Nat.mul n m
     let u := Nat.mul t (Nat.sub (Nat.mul 2 n) 1)
     let tt := Nat.mul t t
     let t0 := znScale (Nat.mul 60 n) (znMul p.c q.c0)
     let t1 := znScale (Nat.mul 30 t) (znAdd (znMul p.c q.c1) (znMul p.l q.c0))
     let t2 := znScale (Nat.mul 10 u) (znAdd (znAdd (znMul p.c q.c2) (znMul p.l q.c1)) (znMul p.q q.c0))
     let t3 := znScale (Nat.mul 15 tt) (znAdd (znMul p.c q.c3) (znAdd (znMul p.l q.c2) (znMul p.q q.c1)))
     let t4 := znMul (znScale (Nat.mul 2 u) (Nat.mul 3 t, 1)) (znAdd (znMul p.l q.c3) (znMul p.q q.c2))
     let t5 := znMul (znScale (Nat.mul 5 tt) (Nat.mul 2 t, 1)) (znMul p.q q.c3)
     znAdd (znAdd (znAdd (znAdd (znAdd t0 t1) t2) t3) t4) t5)
private def zPrefixProduct (p q : ZQuad) (n : ℕ) : ZN :=
  cond (Nat.beq n 0) (0, 0)
    (let m := Nat.sub n 1
     let t := Nat.mul n m
     let u := Nat.mul t (Nat.sub (Nat.mul 2 n) 1)
     let tt := Nat.mul t t
     let t0 := znScale (Nat.mul 60 n) (znMul p.c q.c)
     let t1 := znScale (Nat.mul 30 t) (znAdd (znMul p.c q.l) (znMul p.l q.c))
     let t2 := znScale (Nat.mul 10 u) (znAdd (znAdd (znMul p.c q.q) (znMul p.l q.l)) (znMul p.q q.c))
     let t3 := znScale (Nat.mul 15 tt) (znAdd (znMul p.l q.q) (znMul p.q q.l))
     let t4 := znMul (znScale (Nat.mul 2 u) (Nat.mul 3 t, 1)) (znMul p.q q.q)
     znAdd (znAdd (znAdd (znAdd t0 t1) t2) t3) t4)
private def zCubicInterval (p : ZQuad) (q : ZCubic) (l r : ℕ) : ZN :=
  cond (Nat.blt l r)
    (cond (Nat.beq l 0) (zPrefixCubic p q r) (znSub (zPrefixCubic p q r) (zPrefixCubic p q l)))
    (0, 0)
private def zIntervalProduct (p q : ZQuad) (l r : ℕ) : ZN :=
  cond (Nat.blt l r) (znSub (zPrefixProduct p q r) (zPrefixProduct p q l)) (0, 0)
private def zSeedQuad (U0 U1 o0 o1 d : ℕ) : ZQuad :=
  let x : ZN := (Nat.add U0 1, Nat.mul d o0)
  let y : ZN := (Nat.add U1 1, Nat.mul d o1)
  zQuadOfLines (znScale 2 x) (0, Nat.mul 2 o0) y (0, o1)
private def zCoreWindow (col off step cap : ℕ) (sd : ZQuad) (cl wl : ZLine) (ws : ZN) (x c : ℕ) : ZN :=
  let n := linEndN (Nat.add c off) (Nat.add step 1) col (mnN cap (Nat.sub x c))
  let b := linEndN (Nat.add x off) step (Nat.add col 1) n
  let L : ZLine := ⟨znNat c, (1, 0)⟩
  let fixed : ZLine := ⟨znNat x, (0, 0)⟩
  let falling : ZLine := ⟨(col, off), (0, step)⟩
  znAdd
    (zCubicInterval sd (zWindowCubic L fixed cl wl (0, 1) ws) 0 b)
    (zCubicInterval sd (zWindowCubic L falling cl wl (0, 1) ws) b n)
private def zGroupValue (m B J h E U0 U1 o0 o1 d l r k : ℕ) : ZN :=
  cond (Nat.blt l r)
    (let D := Nat.sub 131071 h
     let p := Nat.sub E 1
     let w := Nat.mul E d
     let oe := seedEndN U0 U1 o0 o1 0 (Nat.add (Nat.div B E) 1)
     let cap := seedEndN U0 U1 o0 o1 d oe
     let sd := zSeedQuad U0 U1 o0 o1 d
     let cl : ZLine := ⟨(k, w), (0, p)⟩
     let wl : ZLine := ⟨(Nat.mul 2 (Nat.mul m agreement), Nat.mul D (Nat.sub (Nat.add w k) 1)), (0, Nat.add 2 (Nat.mul D p))⟩
     let ws : ZN := (2, Nat.add (Nat.mul 4 h) D)
     let wr0 := zCoreWindow k w p cap sd cl wl ws r 0
     let wrJ := zCoreWindow k w p cap sd cl wl ws r (Nat.add J 1)
     let wl0 := zCoreWindow k w p cap sd cl wl ws l 0
     let wlJ := zCoreWindow k w p cap sd cl wl ws l (Nat.add J 1)
     let cpDiff := znSub (znSub wr0 wrJ) (znSub wl0 wlJ)
     let ce := linEndN (Nat.mul (Nat.mul 2 h) l) D (Nat.mul m agreement) (Nat.add B 1)
     let out :=
       cond (Nat.blt ce (Nat.add B 1))
         (let es := Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.mul 2 h) l) (Nat.mul D ce)) 1) (Nat.mul m agreement)
          let oq : ZQuad := ⟨(Nat.mul 2 (Nat.add (Nat.mul m agreement) l),
              Nat.mul 2 (Nat.add (Nat.mul (Nat.mul 2 h) l) (Nat.mul D ce))), (0, 2), (0, 0)⟩
          let R := Nat.add (mnN l (Nat.sub oe 1)) 1
          let oEnd := mnN (Nat.sub (Nat.add l 1) es)
            (linEndN (Nat.add l w) p (Nat.add ce 1) (seedEndN U0 U1 o0 o1 d R))
          zIntervalProduct sd oq (Nat.sub l J) oEnd)
         (0, 0)
     znAdd cpDiff (znScale 6 out))
    (0, 0)
private def zBoundary (m B h n i : ℕ) : ℕ :=
  cond (Nat.beq i 0) 0
    (linEndN (Nat.mul (Nat.sub 131071 h) (Nat.sub (Nat.add B 1) i)) (Nat.mul 2 h) (Nat.mul m agreement) n)
private def zRunValue (m B J h E U0 U1 o0 o1 n i : ℕ) : ZN :=
  let l := zBoundary m B h n i
  let r := zBoundary m B h n (Nat.add i 1)
  let k := Nat.sub (Nat.add B 1) i
  znSub (zGroupValue m B J h E U0 U1 o0 o1 0 l r k) (zGroupValue m B J h E U0 U1 o0 o1 1 l r k)
private def zScanLoop (m B J h E U0 U1 o0 o1 n : ℕ) : ℕ → ZN × ZN
  | 0 => ((0, 0), (0, 0))
  | k + 1 =>
    let prev := zScanLoop m B J h E U0 U1 o0 o1 n k
    (znAdd prev.1 (zRunValue m B J h E U0 U1 o0 o1 n k),
     znAdd prev.2 (zRunValue m B J (Nat.add h 1) E U0 U1 o0 o1 n k))

structure Receipt where
  u : ℕ
  v : ℕ
  d : ℕ
  n : ℕ
  count : ℕ
  left : ℕ
  next : ℕ

def debit (h u v : ℕ) :=
  1440*((u+1)*(v+1)*391075862675456+h*(u+v+2)*3380937551023)
def valid (e : ℕ) (p : Receipt) : Bool :=
  let r := zScanLoop 2407 3400 663 5311 e p.u p.v 0 p.d p.n p.count
  decide (p.u+p.v ≤ 420000 ∧ p.count ≤ 3401 ∧
    663+seedEndN p.u p.v 0 p.d 0 (3400/e+1) = p.n ∧
    zBoundary 2407 3400 5311 p.n p.count = p.n ∧
    zBoundary 2407 3400 5312 p.n p.count = p.n ∧
    debit 5311 p.u p.v < p.left ∧
    p.left + debit 5312 p.u p.v ≤ p.next + debit 5311 p.u p.v) &&
  znBeq r.1 p.left && znBeq r.2 p.next

def data : ℕ → Receipt
  | 1 => ⟨210000,210000,234884,664,42,24887628054756315984573266400,24887784556906062290486650080⟩
  | 2 => ⟨210000,210000,227767,664,42,24887628054756315984573266400,24887784556906062290486650080⟩
  | 3 => ⟨210000,210000,221068,664,42,24887628054756315984573266400,24887784556906062290486650080⟩
  | 4 => ⟨211546,208454,117442,665,42,24885682692337204350497277120,24885839070803787225858334080⟩
  | 5 => ⟨212956,207044,72974,666,42,24881410268181670570450787520,24881566490844290786154424320⟩
  | 6 => ⟨217081,202919,49777,668,42,24857224799337602200515945600,24857380716636556681011388800⟩
  | 7 => ⟨217914,202086,36136,669,42,24849132356278522002447288000,24849288027717415829525174400⟩
  | 8 => ⟨221845,198155,27432,671,42,24804219661079710100880072960,24804374848448977233412450560⟩
  | 9 => ⟨225820,194180,21537,673,43,24740989590003932438420080320,24741144160955126782833782880⟩
  | 10 => ⟨229052,190948,17359,674,43,24676089546911784038103610080,24676243467520818344846241600⟩
  | 11 => ⟨233961,186039,14290,677,43,24555645368676589881294000000,24555798291824969433250320000⟩
  | 12 => ⟨238236,181764,11969,679,43,24428363354928695482399130400,24428515224313147776562149120⟩
  | 13 => ⟨242746,177254,10171,681,43,24271800860563815104336681280,24271951492182001178265901920⟩
  | 14 => ⟨247583,172417,8751,683,43,24078510777542713625360240640,24078659947919901759584655360⟩
  | 15 => ⟨252843,167157,7608,685,44,23838538673863310073649067520,23838686104062741294376615680⟩
  | 16 => ⟨259777,160223,6676,687,44,23475135747744914528004157440,23475280711022948182692510720⟩
  | 17 => ⟨266471,153529,5905,689,44,23072894958343687953126393600,23073037229059548603250694400⟩
  | 18 => ⟨272721,147279,5260,691,44,22651696701634696765029849600,22651836174575224135685798400⟩
  | 19 => ⟨281211,138789,4716,693,44,22009730055786116505211852800,22009865441503104286345370880⟩
  | 20 => ⟨288189,131811,4252,694,44,21421085680693401457160044800,21421217305600864038204019200⟩
  | 21 => ⟨292852,127148,3853,696,45,20996703744595696707335064000,20996832587641658778831609600⟩
  | 22 => ⟨300729,119271,3508,697,45,20225308225977801584368761600,20225432259732617659865433600⟩
  | 23 => ⟨305606,114394,3207,699,45,19712205901390728722429319840,19712326659880250838666231360⟩
  | 24 => ⟨311110,108890,2943,700,45,19101219572038629349103356800,19101336494824470315749385600⟩
  | 25 => ⟨316983,103017,2711,701,45,18411810058453943890019738880,18411922699101683351069391360⟩
  | 26 => ⟨322306,97694,2505,702,45,17753363899375671754944818400,17753472453819421638640382400⟩
  | 27 => ⟨327071,92929,2322,704,45,17136830625054566213283287040,17136935354187607677708533760⟩
  | 28 => ⟨329365,90635,2158,705,45,16830425109148751320814355840,16830527850911914804424897280⟩
  | 29 => ⟨333528,86472,2011,706,45,16260102833464110311806217760,16260202047576583606862157120⟩
  | 30 => ⟨337369,82631,1878,707,45,15716569480057409511150662400,15716665335110875813176998400⟩
  | 31 => ⟨340891,79109,1758,708,46,15203563904329720648957612800,15203656591335140075929555200⟩
  | 32 => ⟨344101,75899,1650,709,46,14723826021887357317765680000,14723915748166531571344416000⟩
  | 33 => ⟨347104,72896,1551,710,46,14264516237656691603985300000,14264603131929785287423689600⟩
  | 34 => ⟨348461,71539,1460,712,46,14053302381150526894049260800,14053387911219551099317996800⟩
  | 35 => ⟨351101,68899,1378,713,46,13637107429401165920469417600,13637190399990039352940371200⟩
  | 36 => ⟨353504,66496,1302,715,46,13251434082772221997542252000,13251514680019761502465915200⟩
  | 37 => ⟨354705,65295,1232,716,46,13056009287922929001868508160,13056088638663821657019294720⟩
  | 38 => ⟨355761,64239,1168,718,46,12882819170972591802119347200,12882897414061049855239372800⟩
  | 39 => ⟨356845,63155,1108,720,47,12703772946770534430114485760,12703850053312045508850896640⟩
  | 40 => ⟨356821,63179,1053,723,47,12707357277330953847563241600,12707434329467148676793980800⟩
  | 41 => ⟨355809,64191,1003,727,47,12873792466831017179496729600,12873870431493828241227724800⟩
  | 42 => ⟨350286,69714,955,736,48,13763314921676675449229503200,13763398056006737855321791200⟩
  | 43 => ⟨312064,107936,911,743,49,18979651829408086442361902400,18979765605866802210504732000⟩
  | 44 => ⟨286740,133260,870,741,48,21529811406536599668785992800,21529940216837551412752238400⟩
  | 45 => ⟨270079,149921,832,739,48,22813919053713127944017510400,22814055487686743583071846400⟩
  | 46 => ⟨258360,161640,796,737,48,23530043803962035539332433440,23530184539024736038458240000⟩
  | 47 => ⟨249747,170253,762,736,48,23957924961979315674189308160,23958068313408483401230890240⟩
  | 48 => ⟨243253,176747,731,734,48,24225452216851408619799479040,24225597247696169187656027520⟩
  | 49 => ⟨238159,181841,701,733,48,24402192709757317777561075200,24402338888449206064254451200⟩
  | 50 => ⟨234116,185884,673,732,48,24521788913560202615251361760,24521935905260299816253124480⟩
  | 51 => ⟨230859,189141,647,730,47,24604858501896733289674905600,24605006092339346987171846400⟩
  | 52 => ⟨228171,191829,622,729,47,24664511504063060860050938880,24664659554656428828124665600⟩
  | 53 => ⟨225955,194045,599,728,47,24707666361268475883271820160,24707814774224549947554441600⟩
  | 54 => ⟨224089,195911,577,726,47,24739796057849748397795910400,24739944766630762462905657600⟩
  | 55 => ⟨222504,197496,556,725,47,24764081088482627640324076800,24764230044807602876173353600⟩
  | 56 => ⟨221148,198852,536,724,47,24782680363168411592655041280,24782829531990345979083698400⟩
  | 57 => ⟨220002,199998,518,723,47,24796860434190065654602051680,24797009788150311718590064320⟩
  | 58 => ⟨218992,201008,500,722,47,24808180151205605488378318560,24808329670757588583118238880⟩
  | 59 => ⟨218115,201885,483,721,47,24817134502310024759366954880,24817284171527316809911079040⟩
  | 60 => ⟨217351,202649,467,720,47,24824283472984108345089281280,24824433279118516337709550080⟩
  | 61 => ⟨216682,203318,452,719,46,24830054522217678249541854720,24830204455012728274370009280⟩
  | 62 => ⟨216082,203918,437,718,46,24834838371759725180524964640,24834988423212857585375883840⟩
  | 63 => ⟨215567,204433,424,717,46,24838680485381010686267811840,24838830648519657069069158400⟩
  | 64 => ⟨215088,204912,410,717,46,24842003085542196405127261440,24842153354232845678188841280⟩
  | 65 => ⟨214677,205323,398,716,46,24844704672225734257602113280,24844855040977887034090099200⟩
  | 66 => ⟨214303,205697,386,715,46,24847025623111270015686236160,24847176088477375336470896640⟩
  | 67 => ⟨213961,206039,374,714,46,24849035375458134954241376640,24849185932930138831132663680⟩
  | 68 => ⟨213668,206332,364,714,46,24850705966077952082587039200,24850856612551559490269291520⟩
  | 69 => ⟨213389,206611,353,713,46,24852213455437556044728854400,24852364187129674704801979200⟩
  | 70 => ⟨213142,206858,343,712,46,24853512411158317540858270080,24853663225536620985738315360⟩
  | 71 => ⟨212914,207086,333,711,46,24854670491762753570972088000,24854821386103567167011150400⟩
  | 72 => ⟨212711,207289,324,711,46,24855686390171907992958266880,24855837361923816131389009920⟩
  | 73 => ⟨212524,207476,315,710,46,24856601088704252084478396000,24856752135767170422907692000⟩
  | 74 => ⟨210000,210000,0,709,46,24859966938049815560670005280,24860117959797954322373227200⟩
  | _ => ⟨0,0,0,0,0,0,0⟩
theorem check1 : valid 1 (data 1) = true := by decide +kernel
theorem check2 : valid 2 (data 2) = true := by decide +kernel
theorem check3 : valid 3 (data 3) = true := by decide +kernel
theorem check4 : valid 4 (data 4) = true := by decide +kernel
theorem check5 : valid 5 (data 5) = true := by decide +kernel
theorem check6 : valid 6 (data 6) = true := by decide +kernel
theorem check7 : valid 7 (data 7) = true := by decide +kernel
theorem check8 : valid 8 (data 8) = true := by decide +kernel
theorem check9 : valid 9 (data 9) = true := by decide +kernel
theorem check10 : valid 10 (data 10) = true := by decide +kernel
theorem check11 : valid 11 (data 11) = true := by decide +kernel
theorem check12 : valid 12 (data 12) = true := by decide +kernel
theorem check13 : valid 13 (data 13) = true := by decide +kernel
theorem check14 : valid 14 (data 14) = true := by decide +kernel
theorem check15 : valid 15 (data 15) = true := by decide +kernel
theorem check16 : valid 16 (data 16) = true := by decide +kernel
theorem check17 : valid 17 (data 17) = true := by decide +kernel
theorem check18 : valid 18 (data 18) = true := by decide +kernel
theorem check19 : valid 19 (data 19) = true := by decide +kernel
theorem check20 : valid 20 (data 20) = true := by decide +kernel
theorem check21 : valid 21 (data 21) = true := by decide +kernel
theorem check22 : valid 22 (data 22) = true := by decide +kernel
theorem check23 : valid 23 (data 23) = true := by decide +kernel
theorem check24 : valid 24 (data 24) = true := by decide +kernel
theorem check25 : valid 25 (data 25) = true := by decide +kernel
theorem check26 : valid 26 (data 26) = true := by decide +kernel
theorem check27 : valid 27 (data 27) = true := by decide +kernel
theorem check28 : valid 28 (data 28) = true := by decide +kernel
theorem check29 : valid 29 (data 29) = true := by decide +kernel
theorem check30 : valid 30 (data 30) = true := by decide +kernel
theorem check31 : valid 31 (data 31) = true := by decide +kernel
theorem check32 : valid 32 (data 32) = true := by decide +kernel
theorem check33 : valid 33 (data 33) = true := by decide +kernel
theorem check34 : valid 34 (data 34) = true := by decide +kernel
theorem check35 : valid 35 (data 35) = true := by decide +kernel
theorem check36 : valid 36 (data 36) = true := by decide +kernel
theorem check37 : valid 37 (data 37) = true := by decide +kernel
theorem check38 : valid 38 (data 38) = true := by decide +kernel
theorem check39 : valid 39 (data 39) = true := by decide +kernel
theorem check40 : valid 40 (data 40) = true := by decide +kernel
theorem check41 : valid 41 (data 41) = true := by decide +kernel
theorem check42 : valid 42 (data 42) = true := by decide +kernel
theorem check43 : valid 43 (data 43) = true := by decide +kernel
theorem check44 : valid 44 (data 44) = true := by decide +kernel
theorem check45 : valid 45 (data 45) = true := by decide +kernel
theorem check46 : valid 46 (data 46) = true := by decide +kernel
theorem check47 : valid 47 (data 47) = true := by decide +kernel
theorem check48 : valid 48 (data 48) = true := by decide +kernel
theorem check49 : valid 49 (data 49) = true := by decide +kernel
theorem check50 : valid 50 (data 50) = true := by decide +kernel
theorem check51 : valid 51 (data 51) = true := by decide +kernel
theorem check52 : valid 52 (data 52) = true := by decide +kernel
theorem check53 : valid 53 (data 53) = true := by decide +kernel
theorem check54 : valid 54 (data 54) = true := by decide +kernel
theorem check55 : valid 55 (data 55) = true := by decide +kernel
theorem check56 : valid 56 (data 56) = true := by decide +kernel
theorem check57 : valid 57 (data 57) = true := by decide +kernel
theorem check58 : valid 58 (data 58) = true := by decide +kernel
theorem check59 : valid 59 (data 59) = true := by decide +kernel
theorem check60 : valid 60 (data 60) = true := by decide +kernel
theorem check61 : valid 61 (data 61) = true := by decide +kernel
theorem check62 : valid 62 (data 62) = true := by decide +kernel
theorem check63 : valid 63 (data 63) = true := by decide +kernel
theorem check64 : valid 64 (data 64) = true := by decide +kernel
theorem check65 : valid 65 (data 65) = true := by decide +kernel
theorem check66 : valid 66 (data 66) = true := by decide +kernel
theorem check67 : valid 67 (data 67) = true := by decide +kernel
theorem check68 : valid 68 (data 68) = true := by decide +kernel
theorem check69 : valid 69 (data 69) = true := by decide +kernel
theorem check70 : valid 70 (data 70) = true := by decide +kernel
theorem check71 : valid 71 (data 71) = true := by decide +kernel
theorem check72 : valid 72 (data 72) = true := by decide +kernel
theorem check73 : valid 73 (data 73) = true := by decide +kernel
theorem check74 : valid 74 (data 74) = true := by decide +kernel
theorem checks (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ 74) : valid e (data e) = true := by
  interval_cases e
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
end Terminal7101
