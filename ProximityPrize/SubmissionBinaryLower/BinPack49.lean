import ProximityPrize.SubmissionBinaryLower.BinPack07
import ProximityPrize.SubmissionBinaryLower.BinPack46
import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open ube ube.ubf BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure Base53 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ):Prop where
 hz:z≤x 8
 n0:0≤x 4
 n1:0≤x 5
 n3:0≤x 6
 p8:0≤x 12
 p9:x 8≤x 1
 p10:x 9+2≤x 1
 p11:x 10+x 12+5≤2*x 1
 p12:2*x 13+x 12+3≤2*x 1
 p13:x 13=x 15+2*x 16
 p14:x 19≤x 18
 p15:2*x 17+x 15+1≤x 8+x 9
 p16:x 11=2*x 15+2*x 16+x 17-x 18+2*x 14
 p17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176≤9*x 1
 odd:2*x 18+1≤x 15
 s:4*x 6-2*x 5-3*x 4≤x 10+x 14-(524288+(x 18-x 19)/2)
 short39:1000*x 1+1300*(2*x 4+x 5)≤316483000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤319855000+1145*x 6
 cor:524288+(x 18-x 19)/2+2*(x 15-2*x 19)≤x 10/2+(x 17+x 15-x 19)+x 14+2*x 6+2*(x 4+x 5)
 op3:(1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000<296879
 op2:(1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000<299277
 op1:(1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000<291484
 bn:0≤back
 en:0≤ee
 tail:1000000*x 1+2416768*x 4+1208279*x 5-1107703*x 6-74453*z+33295*ee<293453000000
 dn:0≤db
 tn:0≤dt
 un:0≤du
 sn:0≤sl
 si:sl≤ ix
 ht:z+4*dt≤x 8
 ha:x 8+4*ix+sl≤x 1
 hb:x 9+2*ix+sl+2≤x 1
 hm:x 10+4*ix+sl+5≤2*x 1
 ixn:0≤ ix
 r0:x 10+x 12+3*ix+5≤2*x 1
 r1:2*x 13+x 12+5*ix+3≤2*x 1
 r2:2*x 13+1≤x 8+x 9
 r3:x 9+2*ix+2≤x 1
 r4:x 10+5*ix+5≤2*x 1
 r5:2*x 13+7*ix+3≤2*x 1
 r6:52+8*x 11+16*x 17+28*ix≤17*x 1+7*x 8+4*x 12+16*x 16
 r7:70+16*x 11+9*x 17+3*x 18+25*ix≤22*x 1+3*x 8+15*x 12+13*x 13+6*x 16
inductive Miss53 (x:ℕ→ℚ) (db dt du ix back:ℚ):Prop where
 | full {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
  {loss:ℚ} (ln:0≤ loss) (lm:loss≤ x 4)
  (gate:Move48.uCSZ x dt j (6224*loss) 0 0 ix)
  (lost:17766125*back+5100000000000+12460000000*db ≤
   325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*560+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*loss+5668200000*j+17766125*(du+9*dt)):Miss53 x db dt du ix back
 | fold {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
  {loss:ℚ} (ln:0≤ loss) (lm:loss≤ x 4) {gap:ℚ} (gn:0≤ gap) (ge:36≤ db)
  (gate:Move48.uA25 x dt j (6224*loss+6640*db-5312*gap) 1 db ix)
  (lost:17766125*back+5100000000000+12460000000*gap ≤
   325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*560+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*loss+5668200000*j+17766125*(du+9*dt)):Miss53 x db dt du ix back
 | trim {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
  {loss:ℚ} (ln:0≤ loss) (lm:loss≤ x 4) (sm:db≤36)
  (gate:Move48.uA25 x dt j (6224*loss) 0 0 ix)
  (lost:17766125*back+5100000000000 ≤
   325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*560+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*loss+5668200000*j+17766125*(du+9*dt)):Miss53 x db dt du ix back
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem Move48.base53 (m:Move48 x z ee db dt du ix sl back):Base53 x z ee db dt du ix sl back:=by
 obtain ⟨base,⟨en,tail⟩,roof,dn,tn,un,sn,si,ht,ha,hb,hm,bn⟩:=m
 have disj:=roof.cut base.row
 obtain ⟨ixn,r0,r1,r2,r3,_,_,r4,r5⟩:=roof
 obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base;unfold uhL at op1;unfold leadingObjective at op2;unfold directObjective at op3
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row;unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3;unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10;unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13;unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16;unfold terminalSmall.uhk at p17;unfold sRow qDegree at s;unfold url qDegree uDegree yDegree at cor;refine ⟨hz,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,by linarith only[p16],p17,odd,s,(by linarith only[short39]),(by linarith only[tight42]),cor,(by linarith only[op3]),(by linarith only[op2]),(by linarith only[op1]),bn,en,tail,dn,tn,un,sn,si,ht,ha,hb,hm,ixn,r0,r1,r2,r3,r4,r5,?_,?_⟩;rcases disj with cc|⟨c1,c2,c3⟩;linarith only[p13,p15,sn,ha,hb,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[sn,ha,ixn,c1,c2,c3];rcases disj with cc|⟨c1,c2,c3⟩;linarith only[p8,p13,p15,odd,sn,ha,hb,ixn,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[p12,p13,p16,r1,c1,c2,c3]
end
section
structure Price60 (t n m v db dt du ix back:ℚ):Prop where
 span:150*db+230*dt+90*n+183*ix≤1640000
 few:n≤15000
 unit:db=0→dt=0→du=0→ix=0→342964128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v≤0 ∨ (n+m+v≤16500 ∧ 342964128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)≤237000000+90*back ∧ 342964128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)≤283000000)
 work:∀j l g:ℚ,0≤ j → j≤dt → j≤m → 0≤ l → l≤n → 0≤ g → g≤db→
   -342164128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   (1389796070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∨
    1288524809476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∨
    1389797366649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∨
    1204760589236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) ∧
   -1707997929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0


/-- All four estimates have their maximum at the same feasible pair.
The slope along the sloping edge is positive for both loss coefficients. -/
private theorem uBdT {n db c A B C H : ℚ}
 (pay : ∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
  c-8100000*l+12000000*g ≤ 0 →
  A-12200000000*l+20840000000*g < 0 ∨
  B-12200000000*l+20840000000*g < 0 ∨
  C-7600000000*l+20840000000*g < 0 ∨
  H-12200000000*l+20840000000*g < 0) :
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
  c-8100000*l+12000000*g ≤ 0 → A-12200000000*l+20840000000*g < 0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
  c-8100000*l+12000000*g ≤ 0 → B-12200000000*l+20840000000*g < 0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
  c-8100000*l+12000000*g ≤ 0 → C-7600000000*l+20840000000*g < 0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
  c-8100000*l+12000000*g ≤ 0 → H-12200000000*l+20840000000*g < 0) := by
 by_cases h : 0 ≤ n ∧ 0 ≤ db ∧ c ≤ 8100000*n
 ·obtain ⟨hn,hd,hc⟩ := h
  let G := min db ((8100000*n-c)/12000000)
  let L := max 0 ((c+12000000*G)/8100000)
  have gd : G ≤ db := min_le_left _ _
  have gc : G ≤ (8100000*n-c)/12000000 := min_le_right _ _
  have gl : 0 ≤ G := le_min hd (by linarith only[hc])
  have ln : 0 ≤ L := le_max_left _ _
  have ll : (c+12000000*G)/8100000 ≤ L := le_max_right _ _
  have lm : L ≤ n := max_le hn (by linarith only[gc])
  have best (l g : ℚ) (hl : 0 ≤ l) (hm : l ≤ n) (hg : g ≤ db)
    (f : c-8100000*l+12000000*g ≤ 0) :
    g ≤ G ∧ 8100000*L+12000000*g ≤ 8100000*l+12000000*G := by
   have gg : g ≤ G := le_min hg (by linarith only[f,hm])
   refine ⟨gg,?_⟩
   obtain h|h:=le_total 0 ((c+12000000*G)/8100000)
   ·rw [show L = _ from max_eq_right h]
    linarith only[f]
   rw [show L = _ from max_eq_left h]
   linarith only[gg,hl]
  rcases pay L G ln lm gl gd (by linarith only[ll]) with e|e|e|e
  ·left
   intro l g hl hm _ hg f
   obtain ⟨a,b⟩ := best l g hl hm hg f
   linarith only[e,a,b]
  ·right;left
   intro l g hl hm _ hg f
   obtain ⟨a,b⟩ := best l g hl hm hg f
   linarith only[e,a,b]
  ·right;right;left
   intro l g hl hm _ hg f
   obtain ⟨a,b⟩ := best l g hl hm hg f
   linarith only[e,a,b]
  right;right;right
  intro l g hl hm _ hg f
  obtain ⟨a,b⟩ := best l g hl hm hg f
  linarith only[e,a,b]
 left
 intro l g hl hm h0 hg f
 exact False.elim (h ⟨hl.trans hm,h0.trans hg,by linarith only[f,hm,h0]⟩)

theorem Price60.uD2Y {t n m v db dt du ix back : ℚ}
 (p : Price60 t n m v db dt du ix back) (j : ℚ)
 (jn : 0 ≤ j) (jt : j ≤ dt) (jo : j ≤ m) :
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -342164128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1389796070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -342164128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1288524809476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -342164128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1389797366649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -342164128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1204760589236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) := by
 apply uBdT
 intro l g ln lm gn gm f
 exact (p.work j l g jn jt jo ln lm gn gm f).1
end
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ube
open ubf ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucl (uhd)
theorem ukf.uA33 {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n) (pr:TerminalPointRows kind n)
  (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (pn:0≤cash) (ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ} {m:Mode53}
  (hH:16≤H) (h16:16∣H)
  (hGdiv:H∣n.secondNumerator) (hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H≤L) (hL0:b%2=0→0≤L) (hh: -2≤h) (hh0:n.secondNumerator=0→4∣b→0≤h)
  (hh4:4∣b→ -1≤h) (hh1:n.secondNumerator=H→0<b→b%4=1→0≤h)
  (book:m.book H n.secondNumerator n.secondDenominator b (m.bare b) S)
  (pole:m=.p∨m=.a → n.secondNumerator=0 → b= -1 → -1≤h)
  (hn:m=.f∨m=.g → 0<n.secondNumerator →
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 →
   n.leading+2*n.secondNumerator≤n.determinantRoot+2*(n.secondNumerator-n.firstDirection) ∨
   n.secondNumerator+n.firstDenominator-n.crossPolynomial≤
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (hnear:0<n.secondNumerator →
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) →
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ν:ℤ,0<ν ∧
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν%2)≤L∧ν-2≤h∧(4≤ν→3≤h)∧m.book H n.secondNumerator n.secondDenominator b ν S)
  {P:ℤ} {d:Line53} {u73:ℤ} (db0:0≤db) (dt0:0≤dt) (ds0:0≤δ) (lev:ubJ P H) (valid:RulesSp73 m P d u73):
  0≤d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S)+u73*uhd kind.lowAllowance kind.threeCredit (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection) n.secondNumerator:=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 apply Line53.uAF6 ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have bet:H*b=4*(n.secondDenominator+k-r+w):=by
  unfold k r w
  linarith only[hb]
 have hd:=u4U hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain ⟨cn,hcases,_⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:uba k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 let sp:=uhd i v (2*n.terminalDenominator+n.finalSource) (G-n.firstDirection) G
 change 0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+u73*sp
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change m.book H G _ _ _ _ at book
  have sz:sp=0:=by unfold sp uhd;rw[if_pos gz]
  rw[sz,mul_zero,add_zero]
  rw[gz] at fr book ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun pm=>pole pm gz))
 have hg:H≤G:=by clear * - ge hH;omega
 have gp:0<G:=by omega
 have sp0:0≤sp:=by unfold sp uhd;rw[if_neg gp.ne'];exact le_max_left _ _
 have sp1:2*r-w+2*i-4*v-δ%2≤sp:=by
  unfold sp uhd
  rw[if_neg gp.ne']
  apply le_trans _ (le_max_right _ _)
  unfold r w
  linarith only[db0,dt0,ds0]
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact (gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie: i+v≤e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial≤r+i:=(pl.pos gp).2
 obtain ⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have far:w≤r → (2*G-i≤r∨2*G+a≤w+r) →
   0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+u73*sp:=by
  intro up ca
  refine valid.far sp0 sp1 fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 ?_)
  intro mf neg
  rcases hn mf gp (kt ▸ neg) with h1|h1
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G≤n.determinantRoot+2*(G-n.firstDirection) at h1
   linarith only[h1,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial≤n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at h1
  linarith only[h1,kt,cp,pr.first_denominator_nonneg]
 by_cases gc:G≤n.crossPolynomial
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) → _ at nq
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain ⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)≤H*ν∨4*G-2*(r+i)≤H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)≤H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,pr.first_denominator_nonneg,nm]
  have xl: -H≤H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  obtain ⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H∨2*H≤G:=by
   rcases upk hH hGdiv hc hg with q|q|q|q<;>clear * - q hH<;>omega
  exact valid.near sp0 sp1 fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4)
 by_cases wr:w≤r
 ·exact far wr (Or.inr (by clear * - near;omega))
 obtain ⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0≤k-r+w:=by
  have hk: -i≤k:=pl.basic.2.1
  have il:i+v≤1:=pl.low.2.2
  have vn:0≤v:=pl.low.2.1
  clear * - hk il vn wr
  omega
 exact valid.main sp0 sp1 fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
end ProximityPrize.SubmissionBinaryLower.ube
end
section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
def uiR (m:Mode53) (P:ℤ) (db dt back δ R z K U y low b v a boost sp:ℚ):Prop:=
 ∃j c x S:ℚ,Band53 P z y j c x∧Fee53 m z y (8*z+2*K-4*U-4*R) S ∧
  (m=.f → 4*S+48*P≤24*(8*z+(y-4*z))) ∧
  (∀ d:Line53,u9U m P d → 0≤d.total P db dt (back+boost) δ R z K U y low b v a j c x S) ∧
  (∀ d:Line53,ub6 m P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S) ∧
  ∀ (d:Line53) (u73:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 m P d u73 →
    0≤d.total P db dt back δ R z K U y low b v a j c x S+u73*sp
theorem uiR.plainB {m:Mode53} {P:ℤ} {db dt back δ R z K U y low b v a boost sp:ℚ}
 (w:uiR m P db dt back δ R z K U y low b v a boost sp):
 uARa m P db dt back δ R z K U y low b v a boost:=by
 obtain ⟨j,c,x,S,band,fee,extra,pb,p,_⟩:=w
 exact ⟨j,c,x,S,band,fee,extra,pb,p⟩
theorem uCSz {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -P)
  (lev:ubJ P H)
  (d:Line53) (u73 sp:ℤ) (hn:0≤d.n) (hb:0≤d.p) (hd:0≤d.l)
  (sum:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+u73*sp):
  0≤d.total P db dt back δ R z K U y low b v a j c x S+(u73:ℚ)*(sp:ℚ):=by
 have ll:d.l*L≤d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+u73*sp:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[← hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem uAo2 {m:Mode53} {H db dt back δ R z K U y low b v a j c x S k i p L lift paid sp:ℤ} (inc:paid≤back+lift)
  (caps:ucG.Joint53 H z y j) (extra:H=32→y=2048→z=0→j≤1800∨c≤0) (zn:0≤z) (mn:4*z+2*H≤y)
  (cc:4*c≤4*z+y) (xx:4*x≤8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -H)
  (fee:Fee53 m z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (ffee:m=.f → 4*S+48*H≤24*(8*z+(y-4*z)))
  (sum:∀(P:ℤ) (d:Line53),ubJ P H → ub6 m P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
  (sumSp:∀(P:ℤ) (d:Line53) (u73:ℤ),ubJ P H → 0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 m P d u73 →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+u73*sp)
  (sumB:∀(P:ℤ) (d:Line53),ubJ P H → u9U m P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i paid (2*δ) z L x S j):
  uiR m (min H 2048) db dt back δ R z K U y low b v a lift sp:=by
 have lev:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 have ll:=le_trans hl (neg_le_neg (min_le_left H 2048))
 refine ⟨j,c,x,S,band53 caps extra zn mn cc xx dz dy dc dx,fee,?_,?_,?_,?_⟩
 ·intro hm
  have f:=ffee hm
  have fm:min H 2048≤H:=min_le_left _ _
  exact_mod_cast (show 4*S+48*min H 2048≤24*(8*z+(y-4*z)) by omega)
 ·intro d eligible
  have h:=uCSu hk hi inc ll lev d eligible (sumB _ d lev eligible)
  rw[Int.cast_add] at h
  exact h
 ·intro d eligible
  exact uAh1 hk hi hp (.inl ll) lev d eligible (sum _ d lev eligible)
 ·intro d u73 hn hb hd hv
  exact uCSz hk hi hp ll lev d u73 sp hn hb hd (sumSp _ d u73 lev hn hb hd hv)
end ProximityPrize.SubmissionBinaryLower.ube.ubf

namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
def uADF (db dt back δ degR zDen degK degU degY nLow nOne nThree a:ℚ) (boost:ℚ:=0) (sp:ℚ:=0):Prop:=
 (uAYj db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
  uADP 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp) ∨
  (∃ (m:Mode53) (P:ℤ),m≠.even∧uwV P ∧ (m=.f → P≠128) ∧
  (m=.g → uAYs P db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
   uADP P db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp) ∧
  upH m P db dt back δ degR zDen degK degU degY nLow nOne nThree a ∧
  (m≠.g → uiR m P db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp))
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube
def uAZH (x:ℕ→ℚ) (z db dt back δ:ℚ) (boost:ℚ:=0):Prop:=
 ((ufj x∧lossE x∧ubf.uADF db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)) ∨
 (upy x∧uo1 x∧u9V x z db dt back δ)) ∨
 (ufj x∧lossE x∧(ubf.uiR .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) ∨
  ubf.uiR .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)))
end ProximityPrize.SubmissionBinaryLower.ucl
end
end
