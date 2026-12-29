import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false
set_option linter.all false
noncomputable section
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
 unit:db=0->dt=0->du=0->ix=0->344260128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v<=0\/(n+m+v<=16500/\344260128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)<=237000000+90*back/\344260128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v+8000*(n+m+v)<=283000000)
 work:∀j l g:ℚ,0<= j-> j<=dt-> j<=m-> 0<= l-> l<=n-> 0<= g-> g<=db->
   -343460128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g<=0->
   (0x4f4ba1b947000-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0\/
    0x497f3b1035b80-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0\/
    0x4f4ba68d3d400-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0\/
    0x44b46277e7980-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0\/
    0x3f8cfe355e280-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0\/
    0x4b4284cedd880-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0)/\
   -0x608c392799400+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j<=0
theorem Price71.qzO {t n m v db dt du ix back back':ℚ}
    (hl:back <= back') (p:Price71 t n m v db dt du ix back):Price71 t n m v db dt du ix back':=by
 refine ⟨p.span,p.few,?_,?_⟩
 intro a b c d;rcases p.unit a b c d with v|⟨sz,lo,hi⟩;left;linarith only[hl,v];exact .inr ⟨sz,by linarith only[hl,lo],by linarith only[hl,hi]⟩
 intro j l g jn jt jo ln lm gn gm f
 obtain ⟨a,b⟩:=p.work j l g jn jt jo ln lm gn gm (by linarith only[f,hl]);refine ⟨?_,by linarith only[b,hl]⟩;rcases a with u|u|u|u|u|u;left;linarith only[u,hl];right;left;linarith only[u,hl];right;right;left;linarith only[u,hl];right;right;right;left;linarith only[u,hl];right;right;right;right;left;linarith only[u,hl];right;right;right;right;right;linarith only[u,hl]
end
end ProximityPrize.SubmissionBinaryLower.ucl
