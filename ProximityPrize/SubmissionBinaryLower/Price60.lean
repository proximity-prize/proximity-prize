import ProximityPrize.SubmissionBinaryLower.EarlyMove69
import ProximityPrize.SubmissionBinaryLower.Strong53
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
section
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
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
 short39:1000*x 1+1300*(2*x 4+x 5)≤315250000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤318450000+1145*x 6
 cor:524288+(x 18-x 19)/2+2*(x 15-2*x 19)≤x 10/2+(x 17+x 15-x 19)+x 14+2*x 6+2*(x 4+x 5)
 op3:(1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000<295421
 op2:(1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000<297708
 op1:(1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000<290124
 bn:0≤back
 en:0≤ee
 tail:1000000*x 1+2416768*x 4+1208279*x 5-1107703*x 6-74453*z+33295*ee<292146000000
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
  (gate:Move48.limitCold51 x dt j (6224*loss) 0 0 ix)
  (lost:17766125*back+5100000000000+12460000000*db ≤
   325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*560+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*loss+5668200000*j+17766125*(du+9*dt)):Miss53 x db dt du ix back
 | fold {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
  {loss:ℚ} (ln:0≤ loss) (lm:loss≤ x 4) {gap:ℚ} (gn:0≤ gap) (ge:36≤ db)
  (gate:Move48.limit51 x dt j (6224*loss+6640*db-5312*gap) 1 db ix)
  (lost:17766125*back+5100000000000+12460000000*gap ≤
   325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*560+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*loss+5668200000*j+17766125*(du+9*dt)):Miss53 x db dt du ix back
 | trim {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
  {loss:ℚ} (ln:0≤ loss) (lm:loss≤ x 4) (sm:db≤36)
  (gate:Move48.limit51 x dt j (6224*loss) 0 0 ix)
  (lost:17766125*back+5100000000000 ≤
   325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*560+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*loss+5668200000*j+17766125*(du+9*dt)):Miss53 x db dt du ix back
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem Move48.base53 (m:Move48 x z ee db dt du ix sl back):Base53 x z ee db dt du ix sl back:=by
 obtain ⟨base,⟨en,tail⟩,roof,dn,tn,un,sn,si,ht,ha,hb,hm,bn⟩:=m
 have disj:=roof.cut base.row
 obtain ⟨ixn,r0,r1,r2,r3,_,_,r4,r5⟩:=roof
 obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
 unfold evenObjective47 at op1
 unfold leadingObjective at op2
 unfold directObjective at op3
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0
 unfold terminalSmall.Predicate1 at n1
 unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate9 at p9
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14
 unfold terminalSmall.Predicate15 at p15
 unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 unfold wall1Correction qDegree uDegree yDegree at cor
 refine ⟨hz,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,by linarith only[p16],p17,odd,s,(by linarith only[short39]),(by linarith only[tight42]),cor,(by linarith only[op3]),(by linarith only[op2]),(by linarith only[op1]),bn,en,tail,dn,tn,un,sn,si,ht,ha,hb,hm,ixn,r0,r1,r2,r3,r4,r5,?_,?_⟩
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p13,p15,sn,ha,hb,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[sn,ha,ixn,c1,c2,c3]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p8,p13,p15,odd,sn,ha,hb,ixn,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p12,p13,p16,r1,c1,c2,c3]
end
section
structure Price60 (t n m v db dt du ix back:ℚ):Prop where
 span:15*(db+dt+ix)+10*n+8*dt+ix≤160000
 few:n≤15000
 unit:db=0→dt=0→du=0→ix=0→341668128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v≤0 ∨ (n+m+v≤16500 ∧ 341668128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)≤237000000+90*back ∧ 341668128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)≤283000000)
 work:∀j l g:ℚ,0≤ j → j≤dt → j≤m → 0≤ l → l≤n → 0≤ g → g≤db→
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   (1384613170649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∨
    1284076797476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∨
    1384613266649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∨
    1200856531791488-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) ∧
   -1717372029350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0


/-- All four estimates have their maximum at the same feasible pair.
The slope along the sloping edge is positive for both loss coefficients. -/
private theorem choose68 {n db c A B C H : ℚ}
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
   rcases le_total 0 ((c+12000000*G)/8100000) with h|h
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

theorem Price60.fixed68 {t n m v db dt du ix back : ℚ}
 (p : Price60 t n m v db dt du ix back) (j : ℚ)
 (jn : 0 ≤ j) (jt : j ≤ dt) (jo : j ≤ m) :
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1384613170649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1284076797476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1384613266649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1200856531791488-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) := by
 apply choose68
 intro l g ln lm gn gm f
 exact (p.work j l g jn jt jo ln lm gn gm f).1
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
