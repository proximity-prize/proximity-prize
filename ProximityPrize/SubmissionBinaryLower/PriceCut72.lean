import ProximityPrize.SubmissionBinaryLower.Price71

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
section
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure PriceCut72 (t n m v db dt du ix back cut:ℚ):Prop where
 span:15*(db+dt+ix)+10*(n+dt)+ix≤160000 ∨ 15*(db+dt+ix)+2*dt≤163308
 few:n≤15000
 unit:db=0→dt=0→du=0→ix=0→341668128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v≤0
 work:∀j l g:ℚ,0≤ j → j≤dt → j≤m → 0≤ l → l≤n → 0≤ g → g≤db→
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+1400000*cut-8100000*l+12000000*g≤0 →
   (1384613170649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∨
    1284076797476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∨
    1384613170649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∨
    1200856251791488-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-5204746400*cut-12200000000*l+20840000000*g<0 ∨
    1111233166107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 ∨
    1314669249190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) ∧
   -1721884029350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0


/-- All six estimates have their maximum at the same feasible pair.
The slope along the sloping edge is positive for both loss coefficients. -/
private theorem chooseCut72 {n db c A B C H J M : ℚ}
 (pay : ∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
  c-8100000*l+12000000*g ≤ 0 →
  A-12200000000*l+20840000000*g < 0 ∨
  B-12200000000*l+20840000000*g < 0 ∨
  C-7600000000*l+20840000000*g < 0 ∨
  H-12200000000*l+20840000000*g < 0 ∨
  J-12200000000*l+20840000000*g < 0 ∨
  M-12200000000*l+20840000000*g < 0) :
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
  c-8100000*l+12000000*g ≤ 0 → A-12200000000*l+20840000000*g < 0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
  c-8100000*l+12000000*g ≤ 0 → B-12200000000*l+20840000000*g < 0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
  c-8100000*l+12000000*g ≤ 0 → C-7600000000*l+20840000000*g < 0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
  c-8100000*l+12000000*g ≤ 0 → H-12200000000*l+20840000000*g < 0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
  c-8100000*l+12000000*g ≤ 0 → J-12200000000*l+20840000000*g < 0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
  c-8100000*l+12000000*g ≤ 0 → M-12200000000*l+20840000000*g < 0) := by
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
  rcases pay L G ln lm gl gd (by linarith only[ll]) with e|e|e|e|e|e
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
  ·right;right;right;left
   intro l g hl hm _ hg f
   obtain ⟨a,b⟩ := best l g hl hm hg f
   linarith only[e,a,b]
  ·right;right;right;right;left
   intro l g hl hm _ hg f
   obtain ⟨a,b⟩ := best l g hl hm hg f
   linarith only[e,a,b]
  right;right;right;right;right
  intro l g hl hm _ hg f
  obtain ⟨a,b⟩ := best l g hl hm hg f
  linarith only[e,a,b]
 left
 intro l g hl hm h0 hg f
 exact False.elim (h ⟨hl.trans hm,h0.trans hg,by linarith only[f,hm,h0]⟩)

theorem PriceCut72.fixed72 {t n m v db dt du ix back cut : ℚ}
 (p : PriceCut72 t n m v db dt du ix back cut) (j : ℚ)
 (jn : 0 ≤ j) (jt : j ≤ dt) (jo : j ≤ m) :
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+1400000*cut-8100000*l+12000000*g≤0 →
   1384613170649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+1400000*cut-8100000*l+12000000*g≤0 →
   1284076797476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+1400000*cut-8100000*l+12000000*g≤0 →
   1384613170649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+1400000*cut-8100000*l+12000000*g≤0 →
   1200856251791488-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-5204746400*cut-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+1400000*cut-8100000*l+12000000*g≤0 →
   1111233166107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+1400000*cut-8100000*l+12000000*g≤0 →
   1314669249190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) := by
 apply chooseCut72
 intro l g ln lm gn gm f
 exact (p.work j l g jn jt jo ln lm gn gm f).1
theorem PriceCut72.monoBack {t n m v db dt du ix back cut back' : ℚ}
    (hl : back ≤ back') (p : PriceCut72 t n m v db dt du ix back cut) : PriceCut72 t n m v db dt du ix back' cut := by
 refine ⟨p.span,p.few,?_,?_⟩
 ·intro a b c d
  linarith only[hl,p.unit a b c d]
 intro j l g jn jt jo ln lm gn gm f
 obtain ⟨a,b⟩ := p.work j l g jn jt jo ln lm gn gm (by linarith only[f,hl])
 refine ⟨?_,by linarith only[b,hl]⟩
 rcases a with u|u|u|u|u|u
 ·left;linarith only[u,hl]
 ·right;left;linarith only[u,hl]
 ·right;right;left;linarith only[u,hl]
 ·right;right;right;left;linarith only[u,hl]
 ·right;right;right;right;left;linarith only[u,hl]
 right;right;right;right;right;linarith only[u,hl]
theorem Price71.toCut72 {t n m v db dt du ix back cut : ℚ}
 (p : Price71 t n m v db dt du ix back) (hn:0≤cut) : PriceCut72 t n m v db dt du ix back cut := by
 refine ⟨p.span,p.few,p.unit,?_⟩
 intro j l g jn jt jo ln lm gn gm f
 obtain ⟨a,b⟩ := p.work j l g jn jt jo ln lm gn gm (by linarith only[f,hn])
 refine ⟨?_,b⟩
 rcases a with u|u|u|u|u|u
 ·exact .inl u
 ·exact .inr (.inl u)
 ·exact .inr (.inr (.inl u))
 ·right;right;right;left;linarith only[u,hn]
 ·exact .inr (.inr (.inr (.inr (.inl u))))
 exact .inr (.inr (.inr (.inr (.inr u))))
theorem PriceCut72.monoCut {t n m v db dt du ix back cut cut' : ℚ}
    (hl : cut ≤ cut') (p : PriceCut72 t n m v db dt du ix back cut) : PriceCut72 t n m v db dt du ix back cut' := by
 refine ⟨p.span,p.few,p.unit,?_⟩

 intro j l g jn jt jo ln lm gn gm f
 obtain ⟨a,b⟩ := p.work j l g jn jt jo ln lm gn gm (by linarith only[f,hl])
 refine ⟨?_,b⟩
 rcases a with u|u|u|u|u|u
 ·left;linarith only[u,hl]
 ·right;left;linarith only[u,hl]
 ·right;right;left;linarith only[u,hl]
 ·right;right;right;left;linarith only[u,hl]
 ·right;right;right;right;left;linarith only[u,hl]
 right;right;right;right;right;linarith only[u,hl]
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
