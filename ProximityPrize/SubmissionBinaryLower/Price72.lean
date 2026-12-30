import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open ube ube.ubf BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure Price71 (t n m v db dt du ix back:ℚ):Prop where
 span:150*db+230*dt+90*n+183*ix<=1640000
 few:n<=15000
 unit:db=0->dt=0->du=0->ix=0->345556128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v<=0 \/ (n+m+v<=16500 /\ 345556128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)<=237000000+90*back /\ 345556128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)<=283000000)
 work:∀j l g:ℚ,0<= j -> j<=dt -> j<=m -> 0<= l -> l<=n -> 0<= g -> g<=db->
   -343460128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g<=0 ->
   (1400164070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 \/
    1297420809476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 \/
    1400165366649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 \/
    1212568589236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 \/
    1121378446107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 \/
    1328643009190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) /\
   -1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0
lemma Price71.monoBack {t n m v db dt i ix back h:ℚ}(e:back <= h)(p:Price71 t n m v db dt i ix back) : Price71 t n m v db dt i ix h:=by refine ⟨p.span,p.few,?_,?_⟩;intro a b c d;rcases p.unit a b c d with v|⟨sz,lo,hi⟩;left;linarith only[e,v];exact .inr ⟨sz,by linarith only[e,lo],by linarith only[e,hi]⟩;intro j l g jn jt jo ln lm gn gm f;obtain ⟨a,b⟩:=p.work j l g jn jt jo ln lm gn gm (by linarith only[f,e]);refine ⟨?_,by linarith only[b,e]⟩;rcases a with u|u|u|u|u|u;left;linarith only[u,e];right;left;linarith only[u,e];right;right;left;linarith only[u,e];right;right;right;left;linarith only[u,e];right;right;right;right;left;linarith only[u,e];right;right;right;right;right;linarith only[u,e]
end
end ProximityPrize.SubmissionBinaryLower.ucl
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open ube ube.ubf BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
def unit76 (t n m v back:ℚ):ℚ:=max 0 (-2850191360+10240*t+3328*back-183040*n-129184*m-26050*v)
def work76 (t n m v db dt a ix back j:ℚ):ℚ:=max 0 (max (max (-3226945040+11110*t+4642*back-255310*n-186901*m-32751*v-415800*db+318472*dt-15752*a+371360*ix-38236*j) (-2294906640+5510*t+8322*back-457710*n-365541*m-42437*v-687800*db+585352*dt-13832*a+665760*ix-38076*j)) (max (-3159007040+10360*t+5992*back-329560*n-249676*m-37777*v-520800*db+415072*dt-16352*a+479360*ix-40936*j) (1268717040-11610*t+12258*back-674190*n-580149*m-40222*v-934200*db+881928*dt-648*a+934200*ix-14364*j)))
lemma work76_right (t n m v db dt a ix back j:ℚ) :
 -3226945040+11110*t+4642*back-255310*n-186901*m-32751*v-415800*db+318472*dt-15752*a+371360*ix-38236*j ≤ work76 t n m v db dt a ix back j :=
 ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
lemma work19_right (t n m v db dt a ix back j:ℚ) :
 -2294906640+5510*t+8322*back-457710*n-365541*m-42437*v-687800*db+585352*dt-13832*a+665760*ix-38076*j ≤ work76 t n m v db dt a ix back j :=
 ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
lemma work14_right (t n m v db dt a ix back j:ℚ) :
 -3159007040+10360*t+5992*back-329560*n-249676*m-37777*v-520800*db+415072*dt-16352*a+479360*ix-40936*j ≤ work76 t n m v db dt a ix back j :=
 ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
lemma work27_right (t n m v db dt a ix back j:ℚ) :
 1268717040-11610*t+12258*back-674190*n-580149*m-40222*v-934200*db+881928*dt-648*a+934200*ix-14364*j ≤ work76 t n m v db dt a ix back j :=
 ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
lemma relaxSpan77 {db dt n ix:ℚ}(b:0<=dt)(a:150*db+230*dt+90*n+183*ix<=1640000):
 150*db+221*dt+90*n+183*ix<=1640000:=by
 linarith only[a,b]
structure Price72 (t n m v db dt du ix back:ℚ) (boost:ℚ:=0):Prop where
 span:150*db+221*dt+90*n+183*ix<=1640000
 few:n<=15000
 unit:db=0->dt=0->du=0->ix=0->345556128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-unit76 t n m v back<=0 \/ (n+m+v<=16500 /\ 345556128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-unit76 t n m v back+8000*(n+m+v)<=237000000+90*back /\ 345556128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-unit76 t n m v back+8000*(n+m+v)<=283000000)
 work:∀j l g:ℚ,0<= j -> j<=dt -> j<=m -> 0<= l -> l<=n -> 0<= g -> g<=db->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   (1400164070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 \/
    1297420809476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 \/
    1400165366649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 \/
    1212568589236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 \/
    1121378446107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 \/
    1328643009190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0 \/
    1138420028699520-3561182000*t-98640400*(back+boost)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 \/
    1158660752809984-3629052800*t-97132160*(back+boost)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0 \/
    1212561666844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*boost<0 \/
    1297404606696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*boost<0 \/
    1212554556110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*boost<0 \/
    1247151687820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*boost<0) /\
   -1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0
lemma Price72.monoBack {t n m v db dt i ix back h boost:ℚ}(e:back <= h)(p:Price72 t n m v db dt i ix back boost) : Price72 t n m v db dt i ix h boost:=by
 refine ⟨p.span,p.few,?_,?_⟩
 have k:unit76 t n m v back<=unit76 t n m v h:=by
  apply max_le_max le_rfl;linarith only[e]
 intro a b c d;rcases p.unit a b c d with v|⟨sz,lo,hi⟩;left;linarith only[k,e,v];exact .inr ⟨sz,by linarith only[k,e,lo],by linarith only[k,e,hi]⟩
 intro j l g jn jt jo ln lm gn gm f
 have extra:work76 t n m v db dt i ix back j<=work76 t n m v db dt i ix h j:=by
  unfold work76;apply max_le_max le_rfl;apply max_le_max <;> apply max_le_max <;> linarith only[e]
 obtain ⟨a,b⟩:=p.work j l g jn jt jo ln lm gn gm (by linarith only[f,extra,e]);refine ⟨?_,by linarith only[b,e]⟩;rcases a with u|u|u|u|u|u|u|u|u|u|u|u;left;linarith only[u,e];right;left;linarith only[u,e];right;right;left;linarith only[u,e];right;right;right;left;linarith only[u,e];right;right;right;right;left;linarith only[u,e];right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;linarith only[u,e]
lemma Price72.uAZ9 {t n m v db dt h ix back boost:ℚ}(e : 0 <= boost)(p:Price72 t n m v db dt h ix back) : Price72 t n m v db dt h ix back boost:=by refine ⟨p.span,p.few,?_,?_⟩;intro a b c d;rcases p.unit a b c d with v|⟨sz,lo,hi⟩;left;linarith only[e,v];exact .inr ⟨sz,by linarith only[e,lo],by linarith only[e,hi]⟩;intro j l g jn jt jo ln lm gn gm f;obtain ⟨a,b⟩:=p.work j l g jn jt jo ln lm gn gm (by linarith only[f,e]);refine ⟨?_,by linarith only[b,e]⟩;rcases a with u|u|u|u|u|u|u|u|u|u|u|u;left;linarith only[u,e];right;left;linarith only[u,e];right;right;left;linarith only[u,e];right;right;right;left;linarith only[u,e];right;right;right;right;left;linarith only[u,e];right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;linarith only[u,e]
private lemma uBhw {n db c:ℚ}(d : ∃ l g:ℚ,0 <= l /\ l <= n /\ 0 <= g /\ g <= db /\ c-8100000*l+12000000*g <= 0) :
 ∃ L G:ℚ,0 <= L /\ L <= n /\ 0 <= G /\ G <= db /\ c-8100000*L+12000000*G <= 0 /\
 ∀ l g:ℚ,0 <= l -> l <= n -> g <= db -> c-8100000*l+12000000*g <= 0 ->
 g <= G /\ 8100000*L+12000000*g <= 8100000*l+12000000*G:=by
 by_cases h : 0 <= n /\ 0 <= db /\ c <= 8100000*n
 .obtain ⟨hn,hd,hc⟩:=h
  let G:=min db ((8100000*n-c)/12000000);let L:=max 0 ((c+12000000*G)/8100000);have i:G <= db:=min_le_left _ _;have e:G <= (8100000*n-c)/12000000:=min_le_right _ _;have j : 0 <= G:=le_min hd (by linarith only[hc])
  have o : 0 <= L:=le_max_left _ _;have k : (c+12000000*G)/8100000 <= L:=le_max_right _ _;have m:L <= n:=max_le hn (by linarith only[e])
  have b (l g:ℚ) (hl : 0 <= l) (hm:l <= n) (hg:g <= db)
    (f:c-8100000*l+12000000*g <= 0) :
    g <= G /\ 8100000*L+12000000*g <= 8100000*l+12000000*G:=by
   have a:g <= G:=le_min hg (by linarith only[f,hm])
   refine ⟨a,?_⟩;obtain h|h:=le_total 0 ((c+12000000*G)/8100000)
   .rw[show L = _ from max_eq_right h]
    linarith only[f]
   rw[show L = _ from max_eq_left h];linarith only[a,hl]
  exact ⟨L,G,o,m,j,i,by linarith only[k],b⟩
 obtain ⟨l,g,hl,hm,h0,hg,f⟩:=d;exact False.elim (h ⟨hl.trans hm,h0.trans hg,by linarith only[f,hm,h0]⟩)
lemma Price72.uCDv {t n m v db dt a ix back boost:ℚ}(p:Price72 t n m v db dt a ix back boost)(j:ℚ)(b : 0 <= j)(i:j <= dt)(d:j <= m) :
 (∀ l g:ℚ,0 <= l -> l <= n -> 0 <= g -> g <= db ->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j-8100000*l+12000000*g<=0 ->
   0x4f9711a0ef000-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*a-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0 <= l -> l <= n -> 0 <= g -> g <= db ->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j-8100000*l+12000000*g<=0 ->
   0x49bff52791b80-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*a-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0 <= l -> l <= n -> 0 <= g -> g <= db ->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j-8100000*l+12000000*g<=0 ->
   0x4f971674e5400-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*a-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0 <= l -> l <= n -> 0 <= g -> g <= db ->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j-8100000*l+12000000*g<=0 ->
   0x44ed32006f980-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*a-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0 <= l -> l <= n -> 0 <= g -> g <= db ->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j-8100000*l+12000000*g<=0 ->
   0x3fbe343f06280-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*a-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0 <= l -> l <= n -> 0 <= g -> g <= db ->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j-8100000*l+12000000*g<=0 ->
   0x4b864ce989880-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*a-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0 <= l -> l <= n -> 0 <= g -> g <= db ->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j-8100000*l+12000000*g<=0 ->
   0x40b63116a7380-3561182000*t-98640400*(back+boost)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*a-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0 <= l -> l <= n -> 0 <= g -> g <= db ->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j-8100000*l+12000000*g<=0 ->
   0x41dcbba962000-3629052800*t-97132160*(back+boost)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*a-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0) \/
 (∀ l g:ℚ,0 <= l -> l <= n -> 0 <= g -> g <= db ->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j-8100000*l+12000000*g<=0 ->
   0x44ed1836ba680-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*a-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*boost<0) \/
 (∀ l g:ℚ,0 <= l -> l <= n -> 0 <= g -> g <= db ->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j-8100000*l+12000000*g<=0 ->
   0x49bfb8cb64d80-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*a-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*boost<0) \/
 (∀ l g:ℚ,0 <= l -> l <= n -> 0 <= g -> g <= db ->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j-8100000*l+12000000*g<=0 ->
   0x44ecfdb967580-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*a-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*boost<0) \/
 (∀ l g:ℚ,0 <= l -> l <= n -> 0 <= g -> g <= db ->
   -344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j-8100000*l+12000000*g<=0 ->
   0x46e4721556500-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*a-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*boost<0):=by let c:ℚ:=-344706128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*a-8400000*ix-5519750*j+work76 t n m v db dt a ix back j;by_cases h : ∃ l g:ℚ,0 <= l /\ l <= n /\ 0 <= g /\ g <= db /\ c-8100000*l+12000000*g <= 0;obtain ⟨L,G,ln,lm,gn,gm,e,best⟩:=uBhw h;rcases (p.work j L G b i d ln lm gn gm e).1 with q|q|q|q|q|q|q|q|q|q|q|q;left;intro l g hl hm _ hg f;obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;left;intro l g hl hm _ hg f;obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;left;intro l g hl hm _ hg f;obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;left;intro l g hl hm _ hg f;obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;left;intro l g hl hm _ hg f;obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;left;intro l g hl hm _ hg f;obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;left;intro l g hl hm _ hg f;obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;left;intro l g hl hm _ hg f;obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;right;left;intro l g hl hm _ hg f;obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;left;intro l g hl hm _ hg f;obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;left;intro l g hl hm _ hg f;obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;intro l g hl hm _ hg f;obtain ⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];left;intro l g hl hm hn hg f;exact False.elim (h ⟨l,g,hl,hm,hn,hg,f⟩)
end
