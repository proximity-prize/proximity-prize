import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.BinPack09
import ProximityPrize.SubmissionBinaryLower.BinPack28
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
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
structure Price72 (t n m v db dt du ix back:ℚ) (boost:ℚ:=0):Prop where
 span:150*db+230*dt+90*n+183*ix≤1640000
 few:n≤15000
 unit:db=0→dt=0→du=0→ix=0→342964128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v≤0 ∨ (n+m+v≤16500 ∧ 342964128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)≤237000000+90*back ∧ 342964128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)≤283000000)
 work:∀j l g:ℚ,0≤ j → j≤dt → j≤m → 0≤ l → l≤n → 0≤ g → g≤db→
   -342164128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   (1389796070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∨
    1288524809476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∨
    1389797366649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∨
    1204760589236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 ∨
    1114614926107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 ∨
    1319327169190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0 ∨
    1131469628699520-3561182000*t-98640400*(back+boost)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 ∨
    1151482512809984-3629052800*t-97132160*(back+boost)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0) ∧
   -1707997929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0


theorem Price71.to72 {t n m v db dt du ix back : ℚ}
 (h : Price71 t n m v db dt du ix back) : Price72 t n m v db dt du ix back := by
 refine ⟨h.span,h.few,h.unit,?_⟩
 intro j l g jn jt jo ln lm gn gm f
 obtain ⟨a,b⟩ := h.work j l g jn jt jo ln lm gn gm (by simpa using f)
 refine ⟨?_,b⟩
 rcases a with u|u|u|u|u|u
 ·exact .inl u
 ·exact .inr (.inl u)
 ·exact .inr (.inr (.inl u))
 ·exact .inr (.inr (.inr (.inl u)))
 ·exact .inr (.inr (.inr (.inr (.inl u))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inl u)))))

theorem Price72.monoBack {t n m v db dt du ix back back' boost : ℚ}
    (hl : back ≤ back') (p : Price72 t n m v db dt du ix back boost) : Price72 t n m v db dt du ix back' boost := by
 refine ⟨p.span,p.few,?_,?_⟩
 intro a b c d;rcases p.unit a b c d with v|⟨sz,lo,hi⟩;left;linarith only[hl,v];exact .inr ⟨sz,by linarith only[hl,lo],by linarith only[hl,hi]⟩
 intro j l g jn jt jo ln lm gn gm f
 obtain ⟨a,b⟩ := p.work j l g jn jt jo ln lm gn gm (by linarith only[f,hl]);refine ⟨?_,by linarith only[b,hl]⟩;rcases a with u|u|u|u|u|u|u|u;left;linarith only[u,hl];right;left;linarith only[u,hl];right;right;left;linarith only[u,hl];right;right;right;left;linarith only[u,hl];right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;linarith only[u,hl]

theorem Price72.uAZ9 {t n m v db dt du ix back boost : ℚ}
    (hl : 0 ≤ boost) (p : Price72 t n m v db dt du ix back) : Price72 t n m v db dt du ix back boost := by
 refine ⟨p.span,p.few,?_,?_⟩
 intro a b c d;rcases p.unit a b c d with v|⟨sz,lo,hi⟩;left;linarith only[hl,v];exact .inr ⟨sz,by linarith only[hl,lo],by linarith only[hl,hi]⟩
 intro j l g jn jt jo ln lm gn gm f
 obtain ⟨a,b⟩ := p.work j l g jn jt jo ln lm gn gm (by linarith only[f,hl]);refine ⟨?_,by linarith only[b,hl]⟩;rcases a with u|u|u|u|u|u|u|u;left;linarith only[u,hl];right;left;linarith only[u,hl];right;right;left;linarith only[u,hl];right;right;right;left;linarith only[u,hl];right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;linarith only[u,hl]

private theorem uBhw {n db c : ℚ}
 (feas : ∃ l g : ℚ, 0 ≤ l ∧ l ≤ n ∧ 0 ≤ g ∧ g ≤ db ∧ c-8100000*l+12000000*g ≤ 0) :
 ∃ L G : ℚ, 0 ≤ L ∧ L ≤ n ∧ 0 ≤ G ∧ G ≤ db ∧ c-8100000*L+12000000*G ≤ 0 ∧
 ∀ l g : ℚ, 0 ≤ l → l ≤ n → g ≤ db → c-8100000*l+12000000*g ≤ 0 →
 g ≤ G ∧ 8100000*L+12000000*g ≤ 8100000*l+12000000*G := by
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
  exact ⟨L,G,ln,lm,gl,gd,by linarith only[ll],best⟩
 obtain ⟨l,g,hl,hm,h0,hg,f⟩ := feas
 exact False.elim (h ⟨hl.trans hm,h0.trans hg,by linarith only[f,hm,h0]⟩)

theorem Price72.uCDv {t n m v db dt du ix back boost : ℚ}
 (p : Price72 t n m v db dt du ix back boost) (j : ℚ)
 (jn : 0 ≤ j) (jt : j ≤ dt) (jo : j ≤ m) :
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -342164128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1389796070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -342164128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1288524809476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -342164128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1389797366649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -342164128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1204760589236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -342164128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1114614926107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -342164128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1319327169190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -342164128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1131469628699520-3561182000*t-98640400*(back+boost)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0) ∨
 (∀ l g : ℚ, 0 ≤ l → l ≤ n → 0 ≤ g → g ≤ db →
   -342164128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   1151482512809984-3629052800*t-97132160*(back+boost)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0) := by
 let c : ℚ := -342164128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j;by_cases h : ∃ l g : ℚ, 0 ≤ l ∧ l ≤ n ∧ 0 ≤ g ∧ g ≤ db ∧ c-8100000*l+12000000*g ≤ 0
 obtain ⟨L,G,ln,lm,gn,gm,e,best⟩:=uBhw h;rcases (p.work j L G jn jt jo ln lm gn gm e).1 with q|q|q|q|q|q|q|q;left
 intro l g hl hm _ hg f
 obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;left
 intro l g hl hm _ hg f
 obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;left
 intro l g hl hm _ hg f
 obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;left
 intro l g hl hm _ hg f
 obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;left
 intro l g hl hm _ hg f
 obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;left
 intro l g hl hm _ hg f
 obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;left
 intro l g hl hm _ hg f
 obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right
 intro l g hl hm _ hg f
 obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];left
 intro l g hl hm hn hg f;exact False.elim (h ⟨l,g,hl,hm,hn,hg,f⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucl
open uby (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
def ujH (D:ubN):Prop:=
 (296879*1000000≤1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((denominator (D.gj 2)).natDegree:ℤ) ∨
 299277*1000000≤1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((denominator (D.gj 2)).natDegree:ℤ) ∨
 278465*1000000≤1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((denominator (D.gj 2)).natDegree:ℤ)+63*(ucu.nativeExceptional D:ℤ) ∨
 281988*1000000≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)+128*(ucu.nativeExceptional D:ℤ) ∨
 282976*1000000≤1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((denominator (D.gj 2)).natDegree:ℤ)+126*(ucu.nativeExceptional D:ℤ) ∨
 283146*1000000≤1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)+117*(ucu.nativeExceptional D:ℤ) ∨
 285101*1000000≤1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((denominator (D.gj 2)).natDegree:ℤ)+129*(ucu.nativeExceptional D:ℤ) ∨
 294159*1000000≤1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)+144*(ucu.nativeExceptional D:ℤ) ∨
 283206*1000000≤1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((denominator (D.gj 2)).natDegree:ℤ)+125*(ucu.nativeExceptional D:ℤ) ∨
 (295622*1000000≤1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((denominator (D.gj 2)).natDegree:ℤ)+22780*(ucu.nativeExceptional D:ℤ) ∨
 293474*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(ucu.nativeExceptional D:ℤ) ∨
 277724*1000000≤1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((denominator (D.gj 2)).natDegree:ℤ)+104*(ucu.nativeExceptional D:ℤ) ∨
 299417*1000000≤1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ) ∨
 291946*1000000≤1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ) ∨
 288384*1000000≤1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((denominator (D.gj 2)).natDegree:ℤ)+139*(ucu.nativeExceptional D:ℤ) ∨
 289067*1000000≤1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ) ∨
 293703*1000000≤1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ) ∨
 287692*1000000≤1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((denominator (D.gj 2)).natDegree:ℤ)+135*(ucu.nativeExceptional D:ℤ) ∨
 292833*1000000≤1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((denominator (D.gj 2)).natDegree:ℤ)+30003*(ucu.nativeExceptional D:ℤ) ∨
 287237*1000000≤1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((denominator (D.gj 2)).natDegree:ℤ)+119*(ucu.nativeExceptional D:ℤ)) ∨
 (291484*1000000≤1000000*((D.W_F:ℤ)-5242874)+2387812*(D.n0:ℤ)+1193814*(D.n1:ℤ)-
   1107063*(D.n3:ℤ)-79247*((denominator (D.gj 2)).natDegree:ℤ) ∨
 291771*1000000≤1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ) ∨
 290345*1000000≤1000000*((D.W_F:ℤ)-5242874)+2355321*(D.n0:ℤ)+1177491*(D.n1:ℤ)-
   1093916*(D.n3:ℤ)-82106*((denominator (D.gj 2)).natDegree:ℤ)+146691*((urW D).card:ℤ) ∨
 295132*1000000≤1000000*((D.W_F:ℤ)-5242874)+2370798*(D.n0:ℤ)+1185232*(D.n1:ℤ)-
   1062815*(D.n3:ℤ)-72994*((denominator (D.gj 2)).natDegree:ℤ)+179412*((urW D).card:ℤ) ∨
 (((urW D).card:ℤ)+(D.n1:ℤ)≤51000 ∧ 7296*(((urW D).card:ℤ)+(D.n1:ℤ))+320*((D.W_F:ℤ)-5242874)≤450000000 ∧ 0≤-76264894-((D.W_F:ℤ)-5242874)+7296*(((urW D).card:ℤ)+((u2S D).card:ℤ))+320*((uiU.spots D).card:ℤ)-756*(D.n0:ℤ)-756*(D.n1:ℤ)+5504*(D.n3:ℤ) ∧ 316450000000≤1000000*((D.W_F:ℤ)-5242874)+2561511*(D.n0:ℤ)+1280670*(D.n1:ℤ)-1201544*(D.n3:ℤ)+258500*((urW D).card:ℤ)+182000*((u2S D).card:ℤ)+330000*((uo7 D).card:ℤ)+60000*((uiU.spots D).card:ℤ)) ∨
 (((urW D).card:ℤ)+(D.n1:ℤ)≤80000 ∧ 0≤831166426-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ) ∧ 288880000000≤1000000*((D.W_F:ℤ)-5242874)+2349896*(D.n0:ℤ)+1174828*(D.n1:ℤ)-1187785*(D.n3:ℤ)-85475*((denominator (D.gj 2)).natDegree:ℤ)+156100*((urW D).card:ℤ)) ∨
 ((((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)≤275570→0≤1790421374-((D.W_F:ℤ)-5242874)-3288*((denominator (D.gj 2)).natDegree:ℤ)
     -2770*(D.n0:ℤ)-2770*(D.n1:ℤ)-66*(D.n3:ℤ)-2770*(ucu.nativeExceptional D:ℤ)) ∧
   292100*1000000≤1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
     -1153087*(D.n3:ℤ)-81240*((denominator (D.gj 2)).natDegree:ℤ)) ∨
  ((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)≤275570 →
   ut2.uARE ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (ucu.nativeExceptional D) (denominator (D.gj 2)).natDegree))))
end
section
def uqd {D:ubN} (s:ubh D):Prop:=
 ∃ (p q r:K[X]) (R T:E) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
  NativeInputs A r∧rationalOdd (udN D)≠0 ∧
  1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<331268001+1053*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤316483000+1197*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤319855000+1145*(D.n3:ℤ) ∧
  (¬ ujH D)∧A.secondPhi B=0 ∧
  StableGuard63 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∧
  (FitsBare69 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ) ∧ (((Fits60 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ) ∨ T60.u9Z A B r) ∧ ¬T60.uoJ A B r) ∨ T60.uoJ A B r))
theorem uqd.uu3 {D:ubN} {s:ubh D} (h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤340196)∧D.n0+D.n1≤19000 ∧
  D.n3≤20400∧195350≤(denominator (D.gj 2)).natDegree ∧
  4*((D.W_F:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)≤1048577+((denominator (D.gj 2)).natDegree:ℤ) ∧
  (D.W_F:ℤ)-5242874+((D.n0:ℤ)+D.n1)≤106850+((denominator (D.gj 2)).natDegree:ℤ) ∧
  2*((D.W_F:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((denominator (D.gj 2)).natDegree:ℤ)+32500 ∧
  (D.W_F:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)≤343800:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,sg,h,_⟩:=h
 have sg63:=sg.short63
 simp only[terminalCoordinates] at sg63
 have sgi:1000*((D.W_F:ℤ)-5242874)+1266*(2*(D.n0:ℤ)+D.n1)≤316002000+1186*(D.n3:ℤ):=by
  exact_mod_cast sg63
 obtain ⟨lo,hi,den,ar,siz,gap,wid,rg,_⟩:=h
 simp only[terminalCoordinates] at lo hi siz gap wid rg
 have vl:D.n0+D.n1≤19000:=by exact_mod_cast lo
 have vh:D.n3≤20400:=by norm_cast at hi <;> omega
 have hd:195350≤(denominator (D.gj 2)).natDegree:=by exact_mod_cast den
 refine ⟨by omega,vl,vh,by omega,?_,?_,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at gap ⊢;exact gap
 ·apply (Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem uqd.boundStrong {D:ubN} {s:ubh D} (h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤340196)∧D.n0+D.n1≤19000 ∧
  D.n3≤20400∧195350≤(denominator (D.gj 2)).natDegree:=by
 have:=h.uu3
 omega
theorem uqd.bound {D:ubN} {s:ubh D} (h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤340196)∧D.n0+D.n1≤19000 ∧
  D.n3≤20400∧195350≤(denominator (D.gj 2)).natDegree:=by
 have:=h.boundStrong
 omega
theorem uqd.nonzero {D:ubN} {s:ubh D} (h:uqd s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,_,_,input,_⟩:=h
 exact input.bn
end
end
section
open ucl
open uby (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open ub2
def uAZU (D:ubN):Prop:=
 1000*cost D+1278*(2*D.n0+D.n1)≤315615000+1210*D.n3 ∧
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(((tags47 D).card:ℤ)-D.n3)<293453000000 ∧
 1000000*((D.W_F:ℤ)-5242874)+2475327*(D.n0:ℤ)+1237537*(D.n1:ℤ)-1099190*(D.n3:ℤ)-63112*((denominator (D.gj 2)).natDegree:ℤ)+48622*(((tags47 D).card:ℤ)-D.n3)<299255421020 ∧
 1000000*((D.W_F:ℤ)-5242874)+2449384*(D.n0:ℤ)+1224559*(D.n1:ℤ)-1102810*(D.n3:ℤ)-68473*((denominator (D.gj 2)).natDegree:ℤ)+40456*(((tags47 D).card:ℤ)-D.n3)<296275943971 ∧
 1000000*((D.W_F:ℤ)-5242874)+2297518*(D.n0:ℤ)+1148640*(D.n1:ℤ)-1098530*(D.n3:ℤ)-
     95867*((denominator (D.gj 2)).natDegree:ℤ)<285445*1000000
def ui1 {D:ubN} (s:ubh D):Prop:=
 ∃f:Twin s,f.C0.derivative=0∧¬ ujH D ∧
 2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
 1000*cost D+1300*(2*D.n0+D.n1)≤316483000+1197*D.n3∧D.gj 1≠0∧uAZU D
theorem ui1.mu63 {D:ubN} {s:ubh D} (h:ui1 s):
  1000000*(cost D:ℤ)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-
  85519*((denominator (D.gj 2)).natDegree:ℤ)<289067000000:=by
 obtain ⟨_,_,bad,_⟩:=h
 by_contra paid
 apply bad
 unfold ujH
 iterate 9 right
 left
 iterate 6 right
 left
 have lo:=D.hWF_lo
 unfold cost at paid
 rw[show wY=1048575 from rfl] at paid lo
 have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
 omega
theorem ui1.nonzero {D:ubN} {s:ubh D} (h:ui1 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,mid,_⟩:=h
 exact mid
theorem ui1.high49 {D:ubN} {s:ubh D} (h:ui1 s):
  2097166+11*D.n3≤7*cost D+8*(D.n0+D.n1):=by
 obtain ⟨f,_⟩:=h
 have hh:=f.cap.high
 have hs:=f.cap.syz
 have hr:=f.cap.raw
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
private theorem uBS0 (t n m v d:ℤ)
  (nn:0≤ n) (mn:0≤ m) (vn:0≤ v)
  (h:2097166+11*v≤7*t+8*(n+m))
  (even:t-d+2097166+11*v≤7*t+8*(n+m)) (deg:d≤t)
  (sh:1000*t+1278*(2*n+m)≤315615000+1210*v)
  (width:1000*t+1266*(n+m)≤316002000+1186*v)
  (price:1000000*t+2416768*n+1208279*m-1140998*v-74453*d<293453000000)
  (low:1000000*t+2446384*n+1223102*m-1143624*v-74742*d<293703000000)
  (bonus: ¬ 293474*1000000≤1000000*t+2434298*n+1217079*m-1122903*v-74742*d)
  (extra:1000000*t+2460846*n+1230349*m-1146553*v-75293*d<294159000000)
  (no: ¬ 291771*1000000≤1000000*t+2378381*n+1189100*m-1098466*v-78933*d):
  t+n+m≤366488∧n+m+v≤98659∧v≤42568∧186842≤ d ∧
   t+n+m≤323920+v∧100*t+200*(n+m)≤38466429∧4*t+5*(n+m)≤1101568+d∧16*(t+n+m)+(n+m)≤3386742+7*d∧8*t+10*(n+m)≤2107641+2*d+4*v∧10*t+13*(n+m)≤3239197+10*v∧t+n+m≤98659+d:=by
 push Not at no bonus
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
theorem ui1.low65 {D:ubN} {s:ubh D} (h:ui1 s):
  (denominator (D.gj 2)).natDegree≤cost D ∧
  1000000*(cost D:ℤ)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<293703000000:=by
 have deg:=Twin.unP _ D.ucc
 have adeg:=(degABC D).1
 have lo:=D.hWF_lo
 obtain ⟨_,_,bad,_⟩:=h
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<293703000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  omega
 unfold cost at adeg ⊢
 unfold wY at lo adeg ⊢
 omega
theorem ui1.all60 {D:ubN} {s:ubh D} (h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤366488)∧D.n0+D.n1+D.n3≤98659 ∧
  D.n3≤42568∧186842≤(denominator (D.gj 2)).natDegree ∧
   cost D+(D.n0+D.n1)≤323920+D.n3 ∧
   100*cost D+200*(D.n0+D.n1)≤38466429 ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1101568+(denominator (D.gj 2)).natDegree∧
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤3386742+7*(denominator (D.gj 2)).natDegree∧
    8*cost D+10*(D.n0+D.n1)≤2107641+2*(denominator (D.gj 2)).natDegree+4*D.n3∧
    10*cost D+13*(D.n0+D.n1)≤3239197+10*D.n3 ∧
    cost D+(D.n0+D.n1)≤98659+(denominator (D.gj 2)).natDegree:=by
 have high:=h.high49
 obtain ⟨f,_,bad,_,sh,_,tail⟩:=h
 have width:=f.width63
 rw[loc_deg,low_card] at width
 obtain ⟨shB,tail,_⟩:=tail
 have even:=f.even67
 have deg:=Twin.unP _ D.ucc
 have adeg:=(degABC D).1
 have nrow: ¬uwT D:=by
  intro paid
  apply bad
  unfold ujH
  iterate 10 right
  right;left
  unfold uwT at paid
  omega
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<293703000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  omega
 have extra:1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)<294159000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  omega
 have bonus: ¬ 293474*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ):=by
  intro paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have lo:=D.hWF_lo
 unfold cost at high sh shB even adeg width ⊢
 unfold wY at high sh shB lo even adeg width ⊢
 have b:=uBS0 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 _
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) low63 bonus extra nrow
 omega
theorem ui1.narrow {D:ubN} {s:ubh D} (h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤366488)∧D.n0+D.n1≤98659 ∧
  D.n3≤42568∧186842≤(denominator (D.gj 2)).natDegree:=by
 have:=h.all60
 omega
theorem ui1.bound {D:ubN} {s:ubh D} (h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤366488)∧D.n0+D.n1≤98659 ∧
  D.n3≤42568∧186842≤(denominator (D.gj 2)).natDegree:=by
 have:=h.narrow
 omega
theorem ui1.uu3 {D:ubN} {s:ubh D} (h:ui1 s):
   100*cost D+200*(D.n0+D.n1)≤38466429 ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1101568+(denominator (D.gj 2)).natDegree∧
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤3386742+7*(denominator (D.gj 2)).natDegree:=
 by have pr:=h.all60;omega
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
