import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open jZ jZ.jY BetaKernel.Table
set_option maxHeartbeats 15000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure euV (t n m v db dt du ix back:ℚ):Prop where
 span:150*db+230*dt+90*n+183*ix<=1640000
 few:n<=15000
 unit:db=0->dt=0->du=0->ix=0->347492028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v<=0\/(n+m+v<=16500/\347492028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)<=237000000+90*back/\347492028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)<=283000000)
 work:∀j l g:ℚ,0<=j->j<=dt->j<=m->0<=l->l<=n->0<=g->g<=db->
   -343460128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g<=0 ->
   (1407907670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 \/
    1304065009476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 \/
    1407908966649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 \/
    1218400189236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 \/
    1126429950107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 \/
    1335600777190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) /\
   -1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0
lemma euV.monoBack{t n m v db dt du ix back e:ℚ}
  (h:back<=e)(p:euV t n m v db dt du ix back):euV t n m v db dt du ix e:=by
 refine⟨p.span,p.few,?_,?_⟩
 intro a b c d;rcases p.unit a b c d with v|⟨A,z,q⟩;left;linarith only[h,v];exact .inr ⟨A,by linarith only[h,z],by linarith only[h,q]⟩
 intro j l g r w s y x o k f
 obtain⟨a,b⟩ := p.work j l g r w s y x o k (by linarith only[f,h]);refine⟨?_,by linarith only[b,h]⟩;rcases a with u|u|u|u|u|u;left;linarith only[u,h];right;left;linarith only[u,h];right;right;left;linarith only[u,h];right;right;right;left;linarith only[u,h];right;right;right;right;left;linarith only[u,h];right;right;right;right;right;linarith only[u,h]
end
end ProximityPrize.SubmissionBinaryLower.ucl
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open jZ jZ.jY BetaKernel.Table
set_option maxHeartbeats 15000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
def aft(t n m v back:ℚ):ℚ:=max 0 (max (max (-2735471360+10240*t+3328*back-183040*n-129184*m-26050*v) (-3069205040+11110*t+4642*back-255310*n-186901*m-32751*v)) (-2113646640+5510*t+8322*back-608636*n-365541*m-42437*v))
def acx(t n m v db dt du ix back j:ℚ):ℚ:=max 0 (max (-3069205040+11110*t+4642*back-255310*n-186901*m-32751*v-415800*db+318472*dt-15752*du+371360*ix-38236*j) (max (-1063244160+440*t+9768*back-537240*n-441804*m-43001*v-783200*db+693088*dt-10208*du+781440*ix-31944*j) (max (924501760-8840*t+11752*back-646360*n-551356*m-41149*v-904800*db+843232*dt-2912*du+904800*ix-18616*j) (max (max (max (4352913360-24490*t+14322*back-787710*n-700941*m-34652*v-1047800*db+1041352*dt+10168*du+1047800*ix+6324*j) (max (-30687216288+37157*max 0 (m-j)+11363*max 0 v+99039*t+6592*back+30210*n-89872*m-141128*v-132159*db-422369*dt-105632*du-264000*ix+162930*j) (max (-60701337813+88697*max 0 (m-j)+49359*max 0 v+189578*t+14884*back+34417*n-274880*m-280145*v-230313*db-851538*dt-204463*du-528000*ix+406046*j) (max (-71413689226+111753*max 0 (m-j)+71163*max 0 v+219951*t+18409*back+28149*n-370689*m-330064*v-255807*db-1009639*dt-238362*du-666775*ix+518500*j) (max (max (-84627276169+144353*max 0 (m-j)+105417*max 0 v+255684*t+23263*back+13481*n-515447*m-391907*v-278740*db-1209053*dt-278948*du-867479*ix+680137*j) (max (-52592103268+73007*max 0 (m-j)+35972*max 0 v+165851*t+12429*back+36223*n-213620*m-242471*v-207405*db-733720*dt-178281*du-456000*ix+330636*j) (-79366785852+130780*max 0 (m-j)+90728*max 0 v+241706*t+21258*back+20311*n-454018*m-367248*v-270827*db-1129035*dt-262966*du-783720*ix+612511*j))) (-44423403463+58588*max 0 (m-j)+24938*max 0 v+141373*t+10125*back+35731*n-160765*m-204611*v-181493*db-616502*dt-151499*du-384000*ix+262310*j)))))) (max (-2113646640+5510*t+8322*back-457710*n-365541*m-42437*v-687800*db+585352*dt-13832*du+665760*ix-38076*j) (2855718160-17690*t+13282*back-730510*n-639421*m-37809*v-991800*db+960712*dt+4408*du+991800*ix-4756*j))) (-2786557440+8960*t+6912*back-380160*n-294336*m-40199*v-588800*db+481792*dt-15872*du+552960*ix-40896*j)))))
lemma aMY{db dt n ix:ℚ}(b:0<=db)(c:0<=dt)
 (a:150*db+230*dt+90*n+183*ix<=1640000):
 139*db+187*dt+90*n+183*ix<=1640000:=by
 linarith only[a,b,c]
structure Price72 (t n m v db dt du ix back:ℚ)(lI:ℚ:=0):Prop where
 span:139*db+187*dt+90*n+183*ix<=1640000
 few:n<=15000
 unit:db=0->dt=0->du=0->ix=0->347492028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-aft t n m v back<=0\/(n+m+v<=16500/\347492028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-aft t n m v back-1200000*max 0 (n-851)+8000*(n+m+v)<=237000000+90*back/\347492028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-aft t n m v back-1200000*max 0 (n-851)+8000*(n+m+v)<=283000000)
 work:∀j l g:ℚ,0<=j->j<=dt->j<=m->0<=l->l<=n->0<=g->g<=db->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   (1407907670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 \/
    1304065009476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 \/
    1407908966649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 \/
    1218400189236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 \/
    1126429950107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 \/
    1335600777190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0 \/
    1143611108699520-3561182000*t-98640400*(back+lI)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 \/
    1164022000809984-3629052800*t-97132160*(back+lI)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0 \/
    1218393266844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*lI<0 \/
    1304048806696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*lI<0 \/
    1218386156110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*lI<0 \/
    526863593303040-1628633200*t+61409425*n-1230508682*m+1937284255*v-4876281552*db-2112856640*dt+1681330240*du-4215763200*ix-52697040*back-8015924353*j-7500000000*l+11112000000*g-48381776*lI<0 \/
    1027619107978880-3167550800*t+1981769449*n-2207040468*m+3750798825*v-10500196192*db-4456980160*dt+3274938560*du-8591020800*ix-107387760*back-15709058375*j-18000000000*l+26668000000*g-95567344*lI<0 \/
    1195381090277760-3731865200*t-1093745621*n-3807355912*m+4628814687*v-8546057240*db-3002303040*dt+3826712640*du-7587795200*ix-94847440*back-17373005441*j-14000000000*l+20744000000*g-103091536*lI<0 \/
    275889038442560-856694000*t+291101415*n-735468945*m+1076094601*v-2456394780*db-947188800*dt+882100800*du-2032544000*ix-25406800*back-4146153143*j-4300000000*l+6371000000*g-24755920*lI<0 \/
    293325192091520-914902400*t+814440239*n-900470219*m+1137862664*v-2409836555*db-797140480*dt+939015680*du-1929062400*ix-24113280*back-4303349527*j-5250000000*l+7778000000*g-25532032*lI<0 \/
    1103600611334272-3426772400*t-664058329*n-2941879720*m+4304389483*v-9156942448*db-3788764480*dt+3528399680*du-8130182400*ix-101627280*back-16584600013*j-14000000000*l+20744000000*g-99023632*lI<0 \/
    1258329222900864-3935358800*t-2480464779*n-4384165840*m+4844725165*v-7605930548*db-2477741760*dt+4025684160*du-7226028800*ix-90325360*back-17727519511*j-12000000000*l+17780000000*g-105804784*lI<0 \/
    629136559958272-1967681200*t+248883105*n-2192080778*m+2422356859*v-4366440162*db-1238866240*dt+2012843840*du-3613011200*ix-45162640*back-8863771061*j-8600000000*l+12742000000*g-52902416*lI<0 \/
    1307395804758144-4090648400*t-3562281163*n-4824471116*m+4985371337*v-8687447780*db-2077439680*dt+4177522880*du-6949958400*ix-86874480*back-17889401111*j-10400000000*l+31996000000*g-107875312*lI<0 \/
    1253317887820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*lI<0) /\
   -1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0
lemma Price72.monoBack{t n m v db dt du ix back h lI:ℚ}
    (e:back<=h)(p:Price72 t n m v db dt du ix back lI):Price72 t n m v db dt du ix h lI:=by
 refine⟨p.span,p.few,?_,?_⟩
 have k:aft t n m v back<=aft t n m v h:=by
  apply max_le_max le_rfl
  apply max_le_max
  ·apply max_le_max<;>linarith only[e]
  linarith only[e]
 intro a b c d;rcases p.unit a b c d with v|⟨C,B,s⟩;left;linarith only[k,e,v];exact .inr ⟨C,by linarith only[k,e,B],by linarith only[k,e,s]⟩
 intro j l g w y x A z r q f
 have o:acx t n m v db dt du ix back j<=acx t n m v db dt du ix h j:=by
  apply max_le_max le_rfl
  apply max_le_max
  ·linarith only[e]
  apply max_le_max
  ·linarith only[e]
  apply max_le_max
  ·linarith only[e]
  apply max_le_max
  ·apply max_le_max
   ·apply max_le_max
    ·linarith only[e]
    repeat' first | apply max_le_max | linarith only[e]
   apply max_le_max<;>linarith only[e]
  ·linarith only[e]
 obtain⟨a,b⟩ := p.work j l g w y x A z r q (by linarith only[f,o,e]);refine⟨?_,by linarith only[b,e]⟩;rcases a with u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u;left;linarith only[u,e];right;left;linarith only[u,e];right;right;left;linarith only[u,e];right;right;right;left;linarith only[u,e];right;right;right;right;left;linarith only[u,e];right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;linarith only[u,e]
lemma Price72.fmA{t n m v db dt du ix back lI:ℚ}
  (e:0<=lI)(p:Price72 t n m v db dt du ix back):Price72 t n m v db dt du ix back lI:=by
 refine⟨p.span,p.few,?_,?_⟩
 intro a b c d;rcases p.unit a b c d with v|⟨z,y,o⟩;left;linarith only[e,v];exact .inr ⟨z,by linarith only[e,y],by linarith only[e,o]⟩
 intro j l g q s r x w k h f
 obtain⟨a,b⟩ := p.work j l g q s r x w k h (by linarith only[f,e]);refine⟨?_,by linarith only[b,e]⟩;rcases a with u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u;left;linarith only[u,e];right;left;linarith only[u,e];right;right;left;linarith only[u,e];right;right;right;left;linarith only[u,e];right;right;right;right;left;linarith only[u,e];right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;linarith only[u,e]
private lemma hU2{n db c:ℚ}
 (b: ∃ l g:ℚ,0<=l/\l<=n/\0<=g/\g<=db/\c-8100000*l+12000000*g<=0):
 ∃ L G:ℚ,0<=L/\L<=n/\0<=G/\G<=db/\c-8100000*L+12000000*G<=0 /\
 ∀ l g:ℚ,0<=l->l<=n->g<=db->c-8100000*l+12000000*g<=0 ->
 g<=G/\8100000*L+12000000*g<=8100000*l+12000000*G:=by
 by_cases h:0<=n/\0<=db/\c<=8100000*n
 ·obtain⟨hn,hd,hc⟩ := h
  let G:=min db ((8100000*n-c)/12000000)
  let L:=max 0 ((c+12000000*G)/8100000)
  have j:G<=db:=min_le_left _ _
  have e:G<=(8100000*n-c)/12000000:=min_le_right _ _
  have k:0<=G:=le_min hd (by linarith only[hc])
  have p:0<=L:=le_max_left _ _
  have m:(c+12000000*G)/8100000<=L:=le_max_right _ _
  have o:L<=n:=max_le hn (by linarith only[e])
  have a (l g:ℚ)(hl:0<=l)(hm:l<=n)(hg:g<=db)
    (f:c-8100000*l+12000000*g<=0):
    g<=G/\8100000*L+12000000*g<=8100000*l+12000000*G:=by
   have d:g<=G:=le_min hg (by linarith only[f,hm])
   refine⟨d,?_⟩
   obtain h|h:=le_total 0 ((c+12000000*G)/8100000)
   ·rw[show L=_ from max_eq_right h]
    linarith only[f]
   rw[show L=_ from max_eq_left h]
   linarith only[d,hl]
  exact⟨L,G,p,o,k,j,by linarith only[m],a⟩
 obtain⟨l,g,hl,hm,h0,hg,f⟩ := b
 exact False.elim (h ⟨hl.trans hm,h0.trans hg,by linarith only[f,hm,h0]⟩)
lemma Price72.hVj{t n m v db dt du ix back lI:ℚ}
 (p:Price72 t n m v db dt du ix back lI)(j:ℚ)
 (o:0<=j)(s:j<=dt)(r:j<=m):
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1407907670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1304065009476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1407908966649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1218400189236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1126429950107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1335600777190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1143611108699520-3561182000*t-98640400*(back+lI)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1164022000809984-3629052800*t-97132160*(back+lI)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1218393266844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1304048806696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1218386156110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   526863593303040-1628633200*t+61409425*n-1230508682*m+1937284255*v-4876281552*db-2112856640*dt+1681330240*du-4215763200*ix-52697040*back-8015924353*j-7500000000*l+11112000000*g-48381776*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1027619107978880-3167550800*t+1981769449*n-2207040468*m+3750798825*v-10500196192*db-4456980160*dt+3274938560*du-8591020800*ix-107387760*back-15709058375*j-18000000000*l+26668000000*g-95567344*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1195381090277760-3731865200*t-1093745621*n-3807355912*m+4628814687*v-8546057240*db-3002303040*dt+3826712640*du-7587795200*ix-94847440*back-17373005441*j-14000000000*l+20744000000*g-103091536*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   275889038442560-856694000*t+291101415*n-735468945*m+1076094601*v-2456394780*db-947188800*dt+882100800*du-2032544000*ix-25406800*back-4146153143*j-4300000000*l+6371000000*g-24755920*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   293325192091520-914902400*t+814440239*n-900470219*m+1137862664*v-2409836555*db-797140480*dt+939015680*du-1929062400*ix-24113280*back-4303349527*j-5250000000*l+7778000000*g-25532032*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1103600611334272-3426772400*t-664058329*n-2941879720*m+4304389483*v-9156942448*db-3788764480*dt+3528399680*du-8130182400*ix-101627280*back-16584600013*j-14000000000*l+20744000000*g-99023632*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1258329222900864-3935358800*t-2480464779*n-4384165840*m+4844725165*v-7605930548*db-2477741760*dt+4025684160*du-7226028800*ix-90325360*back-17727519511*j-12000000000*l+17780000000*g-105804784*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   629136559958272-1967681200*t+248883105*n-2192080778*m+2422356859*v-4366440162*db-1238866240*dt+2012843840*du-3613011200*ix-45162640*back-8863771061*j-8600000000*l+12742000000*g-52902416*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1307395804758144-4090648400*t-3562281163*n-4824471116*m+4985371337*v-8687447780*db-2077439680*dt+4177522880*du-6949958400*ix-86874480*back-17889401111*j-10400000000*l+31996000000*g-107875312*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j-8100000*l+12000000*g<=0 ->
   1253317887820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*lI<0):=by
 let c:ℚ:= -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx t n m v db dt du ix back j;by_cases h: ∃ l g:ℚ,0<=l/\l<=n/\0<=g/\g<=db/\c-8100000*l+12000000*g<=0
 obtain⟨L,G,ln,lm,gn,gm,e,best⟩:=hU2 h;rcases(p.work j L G o s r ln lm gn gm e).1 with q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q;left
 intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];left
 intro l g b d k a f;exact False.elim (h ⟨l,g,b,d,k,a,f⟩)
set_option maxHeartbeats 15000000
def aNx(t n m v db dt du ix back j heavy:ℚ):ℚ:=max 0 (max (-3069205040+11110*t+4642*back-255310*n-186901*m-32751*v-415800*db+318472*dt-15752*du+371360*ix-38236*j) (max (-1063244160+440*t+9768*back-537240*n-441804*m-43001*v-783200*db+693088*dt-10208*du+781440*ix-31944*j) (max (924501760-8840*t+11752*back-646360*n-551356*m-41149*v-904800*db+843232*dt-2912*du+904800*ix-18616*j) (max (max (max (4352913360-24490*t+14322*back-787710*n-700941*m-34652*v-1047800*db+1041352*dt+10168*du+1047800*ix+6324*j) (max (-30687216288+37157*max 0 (m-j)+11363*max 0 v+102181*max 0 heavy+185785*heavy+99039*t+6592*back+30210*n-89872*m-141128*v-132159*db-422369*dt-105632*du-264000*ix+162930*j) (max (-60701337813+88697*max 0 (m-j)+49359*max 0 v+243918*max 0 heavy+443489*heavy+189578*t+14884*back+34417*n-274880*m-280145*v-230313*db-851538*dt-204463*du-528000*ix+406046*j) (max (-71413689226+111753*max 0 (m-j)+71163*max 0 v+307323*max 0 heavy+558769*heavy+219951*t+18409*back+28149*n-370689*m-330064*v-255807*db-1009639*dt-238362*du-666775*ix+518500*j) (max (max (-84627276169+144353*max 0 (m-j)+105417*max 0 v+396971*max 0 heavy+721765*heavy+255684*t+23263*back+13481*n-515447*m-391907*v-278740*db-1209053*dt-278948*du-867479*ix+680137*j) (max (-52592103268+73007*max 0 (m-j)+35972*max 0 v+200771*max 0 heavy+365039*heavy+165851*t+12429*back+36223*n-213620*m-242471*v-207405*db-733720*dt-178281*du-456000*ix+330636*j) (-79366785852+130780*max 0 (m-j)+90728*max 0 v+359646*max 0 heavy+653902*heavy+241706*t+21258*back+20311*n-454018*m-367248*v-270827*db-1129035*dt-262966*du-783720*ix+612511*j))) (-44423403463+58588*max 0 (m-j)+24938*max 0 v+161118*max 0 heavy+292943*heavy+141373*t+10125*back+35731*n-160765*m-204611*v-181493*db-616502*dt-151499*du-384000*ix+262310*j)))))) (max (-2113646640+5510*t+8322*back-457710*n-365541*m-42437*v-687800*db+585352*dt-13832*du+665760*ix-38076*j) (2855718160-17690*t+13282*back-730510*n-639421*m-37809*v-991800*db+960712*dt+4408*du+991800*ix-4756*j))) (-2786557440+8960*t+6912*back-380160*n-294336*m-40199*v-588800*db+481792*dt-15872*du+552960*ix-40896*j)))))
structure aS2 (t n m v db dt du ix back:ℚ)(lI heavy:ℚ):Prop where
 span:139*db+187*dt+90*n+183*ix<=1640000
 few:n<=15000
 unit:db=0->dt=0->du=0->ix=0->347492028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-aft t n m v back<=0\/(n+m+v<=16500/\347492028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-aft t n m v back-1200000*max 0 (n-851)+8000*(n+m+v)<=237000000+90*back/\347492028000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v-aft t n m v back-1200000*max 0 (n-851)+8000*(n+m+v)<=283000000)
 work:∀j l g:ℚ,0<=j->j<=dt->j<=m->0<=l->l<=n->0<=g->g<=db->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   (1407907670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 \/
    1304065009476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 \/
    1407908966649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 \/
    1218400189236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 \/
    1126429950107264-3503538800*t-99921360*(back+14*heavy)-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 \/
    1335600777190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0 \/
    1143611108699520-3561182000*t-98640400*(back+lI)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 \/
    1164022000809984-3629052800*t-97132160*(back+lI)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0 \/
    1218393266844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*lI<0 \/
    1304048806696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*lI<0 \/
    1218386156110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*lI<0 \/
    526863593303040-1628633200*t+61409425*n-1230508682*m+1937284255*v-4876281552*db-2112856640*dt+1681330240*du-4215763200*ix-52697040*back-8015924353*j-7500000000*l+11112000000*g-48381776*lI<0 \/
    1027619107978880-3167550800*t+1981769449*n-2207040468*m+3750798825*v-10500196192*db-4456980160*dt+3274938560*du-8591020800*ix-107387760*back-15709058375*j-18000000000*l+26668000000*g-95567344*lI<0 \/
    1195381090277760-3731865200*t-1093745621*n-3807355912*m+4628814687*v-8546057240*db-3002303040*dt+3826712640*du-7587795200*ix-94847440*back-17373005441*j-14000000000*l+20744000000*g-103091536*lI<0 \/
    275889038442560-856694000*t+291101415*n-735468945*m+1076094601*v-2456394780*db-947188800*dt+882100800*du-2032544000*ix-25406800*back-4146153143*j-4300000000*l+6371000000*g-24755920*lI<0 \/
    293325192091520-914902400*t+814440239*n-900470219*m+1137862664*v-2409836555*db-797140480*dt+939015680*du-1929062400*ix-24113280*back-4303349527*j-5250000000*l+7778000000*g-25532032*lI<0 \/
    1103600611334272-3426772400*t-664058329*n-2941879720*m+4304389483*v-9156942448*db-3788764480*dt+3528399680*du-8130182400*ix-101627280*back-16584600013*j-14000000000*l+20744000000*g-99023632*lI<0 \/
    1258329222900864-3935358800*t-2480464779*n-4384165840*m+4844725165*v-7605930548*db-2477741760*dt+4025684160*du-7226028800*ix-90325360*back-17727519511*j-12000000000*l+17780000000*g-105804784*lI<0 \/
    629136559958272-1967681200*t+248883105*n-2192080778*m+2422356859*v-4366440162*db-1238866240*dt+2012843840*du-3613011200*ix-45162640*back-8863771061*j-8600000000*l+12742000000*g-52902416*lI<0 \/
    1307395804758144-4090648400*t-3562281163*n-4824471116*m+4985371337*v-8687447780*db-2077439680*dt+4177522880*du-6949958400*ix-86874480*back-17889401111*j-10400000000*l+31996000000*g-107875312*lI<0 \/
    1253317887820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*lI<0) /\
   -1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0
lemma aS2.monoBack{t n m v db dt du ix back h lI heavy:ℚ}
    (e:back<=h)(p:aS2 t n m v db dt du ix back lI heavy):aS2 t n m v db dt du ix h lI heavy:=by
 refine⟨p.span,p.few,?_,?_⟩
 have k:aft t n m v back<=aft t n m v h:=by
  apply max_le_max le_rfl
  apply max_le_max
  ·apply max_le_max<;>linarith only[e]
  linarith only[e]
 intro a b c d;rcases p.unit a b c d with v|⟨C,B,s⟩;left;linarith only[k,e,v];exact .inr ⟨C,by linarith only[k,e,B],by linarith only[k,e,s]⟩
 intro j l g w y x A z r q f
 have o:aNx t n m v db dt du ix back j heavy<=aNx t n m v db dt du ix h j heavy:=by
  apply max_le_max le_rfl
  apply max_le_max
  ·linarith only[e]
  apply max_le_max
  ·linarith only[e]
  apply max_le_max
  ·linarith only[e]
  apply max_le_max
  ·apply max_le_max
   ·apply max_le_max
    ·linarith only[e]
    repeat' first | apply max_le_max | linarith only[e]
   apply max_le_max<;>linarith only[e]
  ·linarith only[e]
 obtain⟨a,b⟩ := p.work j l g w y x A z r q (by linarith only[f,o,e]);refine⟨?_,by linarith only[b,e]⟩;rcases a with u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u;left;linarith only[u,e];right;left;linarith only[u,e];right;right;left;linarith only[u,e];right;right;right;left;linarith only[u,e];right;right;right;right;left;linarith only[u,e];right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,e];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;linarith only[u,e]
lemma aS2.hVj{t n m v db dt du ix back lI heavy:ℚ}
 (p:aS2 t n m v db dt du ix back lI heavy)(j:ℚ)
 (o:0<=j)(s:j<=dt)(r:j<=m):
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1407907670649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1304065009476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1407908966649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1218400189236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1126429950107264-3503538800*t-99921360*(back+14*heavy)-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1335600777190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1143611108699520-3561182000*t-98640400*(back+lI)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1164022000809984-3629052800*t-97132160*(back+lI)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1218393266844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1304048806696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1218386156110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   526863593303040-1628633200*t+61409425*n-1230508682*m+1937284255*v-4876281552*db-2112856640*dt+1681330240*du-4215763200*ix-52697040*back-8015924353*j-7500000000*l+11112000000*g-48381776*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1027619107978880-3167550800*t+1981769449*n-2207040468*m+3750798825*v-10500196192*db-4456980160*dt+3274938560*du-8591020800*ix-107387760*back-15709058375*j-18000000000*l+26668000000*g-95567344*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1195381090277760-3731865200*t-1093745621*n-3807355912*m+4628814687*v-8546057240*db-3002303040*dt+3826712640*du-7587795200*ix-94847440*back-17373005441*j-14000000000*l+20744000000*g-103091536*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   275889038442560-856694000*t+291101415*n-735468945*m+1076094601*v-2456394780*db-947188800*dt+882100800*du-2032544000*ix-25406800*back-4146153143*j-4300000000*l+6371000000*g-24755920*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   293325192091520-914902400*t+814440239*n-900470219*m+1137862664*v-2409836555*db-797140480*dt+939015680*du-1929062400*ix-24113280*back-4303349527*j-5250000000*l+7778000000*g-25532032*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1103600611334272-3426772400*t-664058329*n-2941879720*m+4304389483*v-9156942448*db-3788764480*dt+3528399680*du-8130182400*ix-101627280*back-16584600013*j-14000000000*l+20744000000*g-99023632*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1258329222900864-3935358800*t-2480464779*n-4384165840*m+4844725165*v-7605930548*db-2477741760*dt+4025684160*du-7226028800*ix-90325360*back-17727519511*j-12000000000*l+17780000000*g-105804784*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   629136559958272-1967681200*t+248883105*n-2192080778*m+2422356859*v-4366440162*db-1238866240*dt+2012843840*du-3613011200*ix-45162640*back-8863771061*j-8600000000*l+12742000000*g-52902416*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1307395804758144-4090648400*t-3562281163*n-4824471116*m+4985371337*v-8687447780*db-2077439680*dt+4177522880*du-6949958400*ix-86874480*back-17889401111*j-10400000000*l+31996000000*g-107875312*lI<0) \/
 (∀ l g:ℚ,0<=l->l<=n->0<=g->g<=db ->
   -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy-8100000*l+12000000*g<=0 ->
   1253317887820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*lI<0):=by
 let c:ℚ:= -346642028000+1100000*t+20000*(back+lI)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+aNx t n m v db dt du ix back j heavy;by_cases h: ∃ l g:ℚ,0<=l/\l<=n/\0<=g/\g<=db/\c-8100000*l+12000000*g<=0
 obtain⟨L,G,ln,lm,gn,gm,e,best⟩:=hU2 h;rcases(p.work j L G o s r ln lm gn gm e).1 with q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q;left
 intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;intro l g b d _ a f
 obtain⟨x,y⟩:=best l g b d a f;linarith only[q,x,y];left
 intro l g b d k a f;exact False.elim (h ⟨l,g,b,d,k,a,f⟩)
lemma bY5{t n m v db dt du ix back j heavy:ℚ}(a:0<=heavy):
 acx t n m v db dt du ix back j<=aNx t n m v db dt du ix back j heavy:=by
  unfold aNx
  rw[max_eq_right a]
  apply max_le_max le_rfl
  apply max_le_max
  ·linarith only[a]
  apply max_le_max
  ·linarith only[a]
  apply max_le_max
  ·linarith only[a]
  apply max_le_max
  ·apply max_le_max
   ·apply max_le_max
    ·linarith only[a]
    repeat' first | apply max_le_max | linarith only[a]
   apply max_le_max<;>linarith only[a]
  ·linarith only[a]
lemma Price72.aq4{t n m v db dt du ix back lI heavy:ℚ}(c:0<=heavy)
 (p:Price72 t n m v db dt du ix back lI):aS2 t n m v db dt du ix back lI heavy:=by
 refine⟨p.span,p.few,p.unit,?_⟩
 intro j l g k q o s r h e f
 have d:acx t n m v db dt du ix back j<=aNx t n m v db dt du ix back j heavy:=bY5 c
 obtain⟨a,b⟩ := p.work j l g k q o s r h e (by linarith only[f,d,c]);refine⟨?_,by linarith only[b,c]⟩;rcases a with u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u|u;left;linarith only[u,c];right;left;linarith only[u,c];right;right;left;linarith only[u,c];right;right;right;left;linarith only[u,c];right;right;right;right;left;linarith only[u,c];right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[u,c];right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;linarith only[u,c]
