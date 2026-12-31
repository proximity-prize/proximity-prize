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
 unit:db=0->dt=0->du=0->ix=0->346844028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v<=0\/(n+m+v<=16500/\346844028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)<=237000000+90*back/\346844028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)<=283000000)
 work:∀j l g:ℚ,0<=j->j<=dt->j<=m->0<=l->l<=n->0<=g->g<=db->
   -343460128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g<=0 ->
   (1405315670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 \/
    1301841009476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 \/
    1405316966649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 \/
    1216448189236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 \/
    1124739070107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 \/
    1333271817190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) /\
   -1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0
theorem Price71.monoBack{t n m v db dt du ix back back':ℚ}
  (hl:back<=back')(p:Price71 t n m v db dt du ix back):Price71 t n m v db dt du ix back':=by
 refine⟨p.span,p.few,?_,?_⟩
 intro a b c d;rcases p.unit a b c d with v|⟨sz,lo,hi⟩;left;linarith only[hl,v];exact .inr ⟨sz,by linarith only[hl,lo],by linarith only[hl,hi]⟩
 intro j l g jn jt jo ln lm gn gm f
 obtain⟨a,b⟩ := p.work j l g jn jt jo ln lm gn gm (by linarith only[f,hl]);refine⟨?_,by linarith only[b,hl]⟩;rcases a with u|u|u|u|u|u;left;linarith only[u,hl];right;left;linarith only[u,hl];right;right;left;linarith only[u,hl];right;right;right;left;linarith only[u,hl];right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;linarith only[u,hl]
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
def unit76(t n m v back:ℚ):ℚ:=max 0 (max (max (-2735471360+10240*t+3328*back-183040*n-129184*m-26050*v) (-3069205040+11110*t+4642*back-255310*n-186901*m-32751*v)) (-2113646640+5510*t+8322*back-608636*n-365541*m-42437*v))
def work76(t n m v db dt du ix back j:ℚ):ℚ:=max 0 (max (-3069205040+11110*t+4642*back-255310*n-186901*m-32751*v-415800*db+318472*dt-15752*du+371360*ix-38236*j) (max (-1063244160+440*t+9768*back-537240*n-441804*m-43001*v-783200*db+693088*dt-10208*du+781440*ix-31944*j) (max (924501760-8840*t+11752*back-646360*n-551356*m-41149*v-904800*db+843232*dt-2912*du+904800*ix-18616*j) (max (max (max (4352913360-24490*t+14322*back-787710*n-700941*m-34652*v-1047800*db+1041352*dt+10168*du+1047800*ix+6324*j) (max (-30692914130+99039*t+6592*back+30210*n-89872*m-141128*v-132159*db-422369*dt-105632*du-264000*ix+162930*j) (max (-60713712813+189578*t+14884*back+34417*n-274880*m-280145*v-230313*db-851538*dt-204463*du-528000*ix+406046*j) (max (-71428786000+219951*t+18409*back+28149*n-370689*m-330064*v-255807*db-1009639*dt-238362*du-666775*ix+518500*j) (max (max (-84646032471+255684*t+23263*back+13481*n-515447*m-391907*v-278740*db-1209053*dt-278948*du-867479*ix+680137*j) (max (-52602546016+165851*t+12429*back+36223*n-213620*m-242471*v-207405*db-733720*dt-178281*du-456000*ix+330636*j) (-79384042050+241706*t+21258*back+20311*n-454018*m-367248*v-270827*db-1129035*dt-262966*du-783720*ix+612511*j))) (-44432000478+141373*t+10125*back+35731*n-160765*m-204611*v-181493*db-616502*dt-151499*du-384000*ix+262310*j)))))) (max (-2113646640+5510*t+8322*back-457710*n-365541*m-42437*v-687800*db+585352*dt-13832*du+665760*ix-38076*j) (2855718160-17690*t+13282*back-730510*n-639421*m-37809*v-991800*db+960712*dt+4408*du+991800*ix-4756*j))) (-2786557440+8960*t+6912*back-380160*n-294336*m-40199*v-588800*db+481792*dt-15872*du+552960*ix-40896*j)))))
theorem relaxSpan77{db dt n ix:ℚ}(hd:0<=db)(ht:0<=dt)
 (old:150*db+230*dt+90*n+183*ix<=1640000):
 144*db+187*dt+90*n+183*ix<=1640000:=by
 linarith only[old,hd,ht]
structure Price72 (t n m v db dt du ix back:ℚ)(boost:ℚ:=0):Prop where
 span:144*db+187*dt+90*n+183*ix<=1640000
 few:n<=15000
 unit:db=0->dt=0->du=0->ix=0->346844028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-unit76 t n m v back<=0\/(n+m+v<=16500/\346844028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-unit76 t n m v back+8000*(n+m+v)<=237000000+90*back/\346844028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-unit76 t n m v back+8000*(n+m+v)<=283000000)
 work:∀j l g:ℚ,0<=j->j<=dt->j<=m->0<=l->l<=n->0<=g->g<=db->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   (1405315670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 \/
    1301841009476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 \/
    1405316966649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 \/
    1216448189236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 \/
    1124739070107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 \/
    1333271817190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0 \/
    1141873508699520-3561182000*t-98640400*(back+boost)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 \/
    1162227440809984-3629052800*t-97132160*(back+boost)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0 \/
    1216441266844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*boost<0 \/
    1301824806696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*boost<0 \/
    1216434156110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*boost<0 \/
    1251253887820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*boost<0) /\
   -1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0
theorem Price72.monoBack{t n m v db dt du ix back back' boost:ℚ}
    (hl:back<=back')(p:Price72 t n m v db dt du ix back boost):Price72 t n m v db dt du ix back' boost:=by
 refine⟨p.span,p.few,?_,?_⟩
 have more:unit76 t n m v back<=unit76 t n m v back':=by
  apply max_le_max le_rfl
  apply max_le_max
  ·apply max_le_max<;>linarith only[hl]
  linarith only[hl]
 intro a b c d;rcases p.unit a b c d with v|⟨sz,lo,hi⟩;left;linarith only[more,hl,v];exact .inr ⟨sz,by linarith only[more,hl,lo],by linarith only[more,hl,hi]⟩
 intro j l g jn jt jo ln lm gn gm f
 have extra:work76 t n m v db dt du ix back j<=work76 t n m v db dt du ix back' j:=by
  apply max_le_max le_rfl
  apply max_le_max
  ·linarith only[hl]
  apply max_le_max
  ·linarith only[hl]
  apply max_le_max
  ·linarith only[hl]
  apply max_le_max
  ·apply max_le_max
   ·apply max_le_max
    ·linarith only[hl]
    repeat' first | apply max_le_max | linarith only[hl]
   apply max_le_max<;>linarith only[hl]
  ·linarith only[hl]
 obtain⟨a,b⟩ := p.work j l g jn jt jo ln lm gn gm (by linarith only[f,extra,hl]);refine⟨?_,by linarith only[b,hl]⟩;rcases a with u|u|u|u|u|u|u|u|u|u|u|u;left;linarith only[u,hl];right;left;linarith only[u,hl];right;right;left;linarith only[u,hl];right;right;right;left;linarith only[u,hl];right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;right;right;right;linarith only[u,hl]
theorem Price72.uAZ9{t n m v db dt du ix back boost:ℚ}
  (hl:0<=boost)(p:Price72 t n m v db dt du ix back):Price72 t n m v db dt du ix back boost:=by
 refine⟨p.span,p.few,?_,?_⟩
 intro a b c d;rcases p.unit a b c d with v|⟨sz,lo,hi⟩;left;linarith only[hl,v];exact .inr ⟨sz,by linarith only[hl,lo],by linarith only[hl,hi]⟩
 intro j l g jn jt jo ln lm gn gm f
 obtain⟨a,b⟩ := p.work j l g jn jt jo ln lm gn gm (by linarith only[f,hl]);refine⟨?_,by linarith only[b,hl]⟩;rcases a with u|u|u|u|u|u|u|u|u|u|u|u;left;linarith only[u,hl];right;left;linarith only[u,hl];right;right;left;linarith only[u,hl];right;right;right;left;linarith only[u,hl];right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;right;right;right;linarith only[u,hl]
private theorem uBhw{n db c:ℚ}
 (feas : ∃ l g:ℚ,0<=l/\l<=n/\0<=g/\g<=db/\c-8100000*l+12000000*g<=0) :
 ∃ L G:ℚ,0<=L/\L<=n/\0<=G/\G<=db/\c-8100000*L+12000000*G<=0 /\
 ∀ l g:ℚ,0<=l->l<=n->g<=db->c-8100000*l+12000000*g<=0 ->
 g<=G/\8100000*L+12000000*g<=8100000*l+12000000*G:=by
 by_cases h:0<=n/\0<=db/\c<=8100000*n
 ·obtain⟨hn,hd,hc⟩ := h
  let G:=min db ((8100000*n-c)/12000000)
  let L:=max 0 ((c+12000000*G)/8100000)
  have gd:G<=db:=min_le_left _ _
  have gc:G<=(8100000*n-c)/12000000:=min_le_right _ _
  have gl:0<=G:=le_min hd (by linarith only[hc])
  have ln:0<=L:=le_max_left _ _
  have ll:(c+12000000*G)/8100000<=L:=le_max_right _ _
  have lm:L<=n:=max_le hn (by linarith only[gc])
  have best (l g:ℚ)(hl:0<=l)(hm:l<=n)(hg:g<=db)
    (f:c-8100000*l+12000000*g<=0) :
    g<=G/\8100000*L+12000000*g<=8100000*l+12000000*G:=by
   have gg:g<=G:=le_min hg (by linarith only[f,hm])
   refine⟨gg,?_⟩
   obtain h|h:=le_total 0 ((c+12000000*G)/8100000)
   ·rw [show L=_ from max_eq_right h]
    linarith only[f]
   rw [show L=_ from max_eq_left h]
   linarith only[gg,hl]
  exact⟨L,G,ln,lm,gl,gd,by linarith only[ll],best⟩
 obtain⟨l,g,hl,hm,h0,hg,f⟩ := feas
 exact False.elim (h ⟨hl.trans hm,h0.trans hg,by linarith only[f,hm,h0]⟩)
theorem Price72.uCDv{t n m v db dt du ix back boost:ℚ}
 (p:Price72 t n m v db dt du ix back boost)(j:ℚ)
 (jn:0<=j)(jt:j<=dt)(jo:j<=m) :
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1405315670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1301841009476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1405316966649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1216448189236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1124739070107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1333271817190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1141873508699520-3561182000*t-98640400*(back+boost)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1162227440809984-3629052800*t-97132160*(back+boost)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1216441266844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*boost<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1301824806696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*boost<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1216434156110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*boost<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1251253887820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*boost<0):=by
 let c:ℚ := -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 t n m v db dt du ix back j;by_cases h : ∃ l g:ℚ,0<=l/\l<=n/\0<=g/\g<=db/\c-8100000*l+12000000*g<=0
 obtain⟨L,G,ln,lm,gn,gm,e,best⟩:=uBhw h;rcases(p.work j L G jn jt jo ln lm gn gm e).1 with q|q|q|q|q|q|q|q|q|q|q|q;left
 intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];left
 intro l g hl hm hn hg f;exact False.elim (h ⟨l,g,hl,hm,hn,hg,f⟩)
set_option maxHeartbeats 6000000
def work80(t n m v db dt du ix back j heavy:ℚ):ℚ:=max 0 (max (-3069205040+11110*t+4642*back-255310*n-186901*m-32751*v-415800*db+318472*dt-15752*du+371360*ix-38236*j) (max (-1063244160+440*t+9768*back-537240*n-441804*m-43001*v-783200*db+693088*dt-10208*du+781440*ix-31944*j) (max (924501760-8840*t+11752*back-646360*n-551356*m-41149*v-904800*db+843232*dt-2912*du+904800*ix-18616*j) (max (max (max (4352913360-24490*t+14322*back-787710*n-700941*m-34652*v-1047800*db+1041352*dt+10168*du+1047800*ix+6324*j) (max (-30692914130+185785*heavy+99039*t+6592*back+30210*n-89872*m-141128*v-132159*db-422369*dt-105632*du-264000*ix+162930*j) (max (-60713712813+443489*heavy+189578*t+14884*back+34417*n-274880*m-280145*v-230313*db-851538*dt-204463*du-528000*ix+406046*j) (max (-71428786000+558769*heavy+219951*t+18409*back+28149*n-370689*m-330064*v-255807*db-1009639*dt-238362*du-666775*ix+518500*j) (max (max (-84646032471+721765*heavy+255684*t+23263*back+13481*n-515447*m-391907*v-278740*db-1209053*dt-278948*du-867479*ix+680137*j) (max (-52602546016+365039*heavy+165851*t+12429*back+36223*n-213620*m-242471*v-207405*db-733720*dt-178281*du-456000*ix+330636*j) (-79384042050+653902*heavy+241706*t+21258*back+20311*n-454018*m-367248*v-270827*db-1129035*dt-262966*du-783720*ix+612511*j))) (-44432000478+292943*heavy+141373*t+10125*back+35731*n-160765*m-204611*v-181493*db-616502*dt-151499*du-384000*ix+262310*j)))))) (max (-2113646640+5510*t+8322*back-457710*n-365541*m-42437*v-687800*db+585352*dt-13832*du+665760*ix-38076*j) (2855718160-17690*t+13282*back-730510*n-639421*m-37809*v-991800*db+960712*dt+4408*du+991800*ix-4756*j))) (-2786557440+8960*t+6912*back-380160*n-294336*m-40199*v-588800*db+481792*dt-15872*du+552960*ix-40896*j)))))
structure Price80 (t n m v db dt du ix back:ℚ)(boost heavy:ℚ):Prop where
 span:144*db+187*dt+90*n+183*ix<=1640000
 few:n<=15000
 unit:db=0->dt=0->du=0->ix=0->346844028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-unit76 t n m v back<=0\/(n+m+v<=16500/\346844028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-unit76 t n m v back+8000*(n+m+v)<=237000000+90*back/\346844028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-unit76 t n m v back+8000*(n+m+v)<=283000000)
 work:∀j l g:ℚ,0<=j->j<=dt->j<=m->0<=l->l<=n->0<=g->g<=db->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   (1405315670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 \/
    1301841009476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 \/
    1405316966649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 \/
    1216448189236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 \/
    1124739070107264-3503538800*t-99921360*(back+14*heavy)-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 \/
    1333271817190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0 \/
    1141873508699520-3561182000*t-98640400*(back+boost)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 \/
    1162227440809984-3629052800*t-97132160*(back+boost)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0 \/
    1216441266844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*boost<0 \/
    1301824806696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*boost<0 \/
    1216434156110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*boost<0 \/
    1251253887820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*boost<0) /\
   -1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0
theorem Price80.monoBack{t n m v db dt du ix back back' boost heavy:ℚ}
    (hl:back<=back')(p:Price80 t n m v db dt du ix back boost heavy):Price80 t n m v db dt du ix back' boost heavy:=by
 refine⟨p.span,p.few,?_,?_⟩
 have more:unit76 t n m v back<=unit76 t n m v back':=by
  apply max_le_max le_rfl
  apply max_le_max
  ·apply max_le_max<;>linarith only[hl]
  linarith only[hl]
 intro a b c d;rcases p.unit a b c d with v|⟨sz,lo,hi⟩;left;linarith only[more,hl,v];exact .inr ⟨sz,by linarith only[more,hl,lo],by linarith only[more,hl,hi]⟩
 intro j l g jn jt jo ln lm gn gm f
 have extra:work80 t n m v db dt du ix back j heavy<=work80 t n m v db dt du ix back' j heavy:=by
  apply max_le_max le_rfl
  apply max_le_max
  ·linarith only[hl]
  apply max_le_max
  ·linarith only[hl]
  apply max_le_max
  ·linarith only[hl]
  apply max_le_max
  ·apply max_le_max
   ·apply max_le_max
    ·linarith only[hl]
    repeat' first | apply max_le_max | linarith only[hl]
   apply max_le_max<;>linarith only[hl]
  ·linarith only[hl]
 obtain⟨a,b⟩ := p.work j l g jn jt jo ln lm gn gm (by linarith only[f,extra,hl]);refine⟨?_,by linarith only[b,hl]⟩;rcases a with u|u|u|u|u|u|u|u|u|u|u|u;left;linarith only[u,hl];right;left;linarith only[u,hl];right;right;left;linarith only[u,hl];right;right;right;left;linarith only[u,hl];right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;right;right;right;linarith only[u,hl]
theorem Price80.uCDv{t n m v db dt du ix back boost heavy:ℚ}
 (p:Price80 t n m v db dt du ix back boost heavy)(j:ℚ)
 (jn:0<=j)(jt:j<=dt)(jo:j<=m) :
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1405315670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1301841009476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1405316966649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1216448189236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1124739070107264-3503538800*t-99921360*(back+14*heavy)-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1333271817190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1141873508699520-3561182000*t-98640400*(back+boost)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1162227440809984-3629052800*t-97132160*(back+boost)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1216441266844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*boost<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1301824806696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*boost<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1216434156110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*boost<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1251253887820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*boost<0):=by
 let c:ℚ := -345994028000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work80 t n m v db dt du ix back j heavy;by_cases h : ∃ l g:ℚ,0<=l/\l<=n/\0<=g/\g<=db/\c-8100000*l+12000000*g<=0
 obtain⟨L,G,ln,lm,gn,gm,e,best⟩:=uBhw h;rcases(p.work j L G jn jt jo ln lm gn gm e).1 with q|q|q|q|q|q|q|q|q|q|q|q;left
 intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;left;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;intro l g hl hm _ hg f
 obtain⟨x,y⟩:=best l g hl hm hg f;linarith only[q,x,y];left
 intro l g hl hm hn hg f;exact False.elim (h ⟨l,g,hl,hm,hn,hg,f⟩)
theorem workRich80{t n m v db dt du ix back j heavy:ℚ}(hl:0<=heavy):
 work76 t n m v db dt du ix back j<=work80 t n m v db dt du ix back j heavy:=by
  apply max_le_max le_rfl
  apply max_le_max
  ·linarith only[hl]
  apply max_le_max
  ·linarith only[hl]
  apply max_le_max
  ·linarith only[hl]
  apply max_le_max
  ·apply max_le_max
   ·apply max_le_max
    ·linarith only[hl]
    repeat' first | apply max_le_max | linarith only[hl]
   apply max_le_max<;>linarith only[hl]
  ·linarith only[hl]
theorem Price72.to80{t n m v db dt du ix back boost heavy:ℚ}(hl:0<=heavy)
 (p:Price72 t n m v db dt du ix back boost):Price80 t n m v db dt du ix back boost heavy:=by
 refine⟨p.span,p.few,p.unit,?_⟩
 intro j l g jn jt jo ln lm gn gm f
 have extra:work76 t n m v db dt du ix back j<=work80 t n m v db dt du ix back j heavy:=workRich80 hl
 obtain⟨a,b⟩ := p.work j l g jn jt jo ln lm gn gm (by linarith only[f,extra,hl]);refine⟨?_,by linarith only[b,hl]⟩;rcases a with u|u|u|u|u|u|u|u|u|u|u|u;left;linarith only[u,hl];right;left;linarith only[u,hl];right;right;left;linarith only[u,hl];right;right;right;left;linarith only[u,hl];right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;right;right;right;right;right;right;linarith only[u,hl]
end
end ProximityPrize.SubmissionBinaryLower.ucl
