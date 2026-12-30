import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
section ProofsFourTight69
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
lemma uCPO {w W WF s q T H J JB:ℕ}(hw:1< w)(hs:1<= s)(hH:H<= T)(aB:W/(w-1)<= JB\/J+s<= JB)(x:I-> K)(y:I-> K[X])(hy:∀ i,(y i).natDegree<= q)(k f:I->ℕ)(n:R-> I)(m:B-> I)(ac ab:R->ℕ)(aa:B->ℕ)(c:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(am:F=∑ e,cC (c e)*ucS e.1)(height:mixed q F<= H)(al:Irreducible F)(ak:F.natDegree=1)(ao:contactDeriv F=0)(aw:Irreducible (liftCRat F))(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(az:∀ j,(F.coeff j).natDegree<=5)(aC:∀ i,twOrdGE (localized (x i) (y i) c) (k i))(ar:∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) c) a b≠0)(a L:B-> Fibre K)(db:B->ℕ)(hd:∀ i,db i<= JB)(aA:∀ i,L i≠0)(ha:∀ i,Bounds (a i) 0 5 0)(hL:∀ i,Bounds (L i) 0 (db i) H)(au:(∑ i,Fintype.card (Seeds (f i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (ab r) s (ac r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H aa)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (f i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H aa db)) :
  ∃ (u:Global K w W s q T)(v:Aux K f k s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) c*multiplier (decode (localWidth q (T-H)) (v i))) (f i)) /\
   (∀ r:R,∀ l< ac r,∀ j,2*ab r+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (n r)) (y (n r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (m r)) (y (m r)) c) (a r) (L r) (aa r)
    (localSource (x (m r)) (y (m r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)-> K;let V:=Aux K f k s 1 q T H;let C:=ExceptionalColumns B s JB T H aa db-> K;let bx:=x ∘ m;let ad:=y ∘ m;let bf (r:B):=localized (bx r) (ad r) c
 let ax : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let af:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let aq:=(primary f k x y c).comp
  (ax.comp (LinearMap.fst K (U×V) C))
 let ai : ((U×V)×C)→ₗ[K]((r:R)-> ubo.TightTests (ab r) s (ac r) J q (T+s*H)-> K) :=
  LinearMap.pi (fun i =>
   (ubo.uACT F (x (n i)) (y (n i)) (ab i) (ac i) J (T+s*H)).comp af)
 let ae (i:B) : C→ₗ[K] ACols K s JB T H (db i) (aa i) :=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let aj (i:B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (aa i) :=
  (ug8.tests (bf i) (a i) (L i) (localSource (bx i) (ad i))).comp
   (af.prod ((ae i).comp (LinearMap.snd K (U×V) C)))
 let ag : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H aa-> K) :=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (aj r.1))
 let rows:=aq.prod (ai.prod ag)
 have bz (uvz:(U×V)×C) (h:ag uvz=0) (i:B):aj i uvz=0:=by
  funext j t;exact congrFun h ⟨i,j,t⟩
 let ap:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C);have ah:0< w:=by omega
 have an:=am ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
  uAHy (by omega) _ _ (hy (m r)) c F am height az j
 have unique:∀ u,rows u=0 -> ap u=0 -> u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary f k x y c (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu;have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux f k x y c ah hs hH hy an aC ar
   (gradedNative d w W s q T J u,v) p uu
  have ez:ag ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩;let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (ad i);have e:af ((u,v),z)=0:=uu;have et:=bz ((u,v),z) ez i
   change ug8.tests (bf i) (a i) (L i) g
    (af ((u,v),z),ae i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero];exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.unique_aux (bf i) (a i) (L i) g (0,ae i z)
    hH (hd i) (aA i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K f s q T ×
    (((r:R)-> ubo.TightTests (ab r) s (ac r) J q (T+s*H)-> K)×(ExceptionalRows B s JB T H aa-> K)))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)-> K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using au
 obtain ⟨co,inj⟩:=uAFj dn dp w W s q T J hw F al.ne_zero ak ao cap;obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAEv rows ap _ co inj unique sz;let o:=gradedNative d w W s q T J u;have hp:primary f k x y c (o,v)=0:=congrArg Prod.fst zero;have av:=uAFk dn dp w W s q T J hw F al aw ak ao u notBad;have ay:=(u4c dn dp w W s q T J hw u).2.2.2.2;have r:=u8S dn dp w W s q T J hw u;refine ⟨o,v,r.symm ▸ av,r.symm ▸ ay,?_,?_,?_⟩
 .exact uyy f k x y c ah hs hH hy an (o,v) hp
 .have er:ai ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.uACT F (x (n i)) (y (n i)) (ab i) (ac i) J (T+s*H) o=0 :=
   congrFun er i
  exact ubo.uAms F (x (n i)) (y (n i)) (ab i) (ac i) J H ah
   (hy (n i)) height o eo l j hl lo hi
 .have eb:ag ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i;have e:=bz ((u,v),z) eb i;let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (ad i);change ug8.tests (bf i) (a i) (L i) g (o,ae i z)=0 at e
  have gr j:Bounds ((g o).coeff j) (s+3*j) JB T:=by
   rcases aB with h | h
   .exact (uAW8 hw (bx i) (ad i) (hy (m i)) o j).mono le_rfl h le_rfl
   .exact (uBGB dn dp hw (bx i) (ad i) (hy (m i)) u j).mono le_rfl h le_rfl
  exact ug8.detects (bf i) (a i) (L i) g (o,ae i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
lemma uCPS {w W WF s q T H J JB:ℕ}(hw:1< w)(hs:1<= s)(hH:H<= T)(ad:W/(w-1)<= JB\/J+s<= JB)(x:I-> K)(y:I-> K[X])(hy:∀ i,(y i).natDegree<= q)(h c:I->ℕ)(f:R-> I)(k:B-> I)(n:R->ℕ)(m:B->ℕ)(g:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(ae:F=∑ e,cC (g e)*ucS e.1)(height:mixed q F<= H)(ac:Irreducible F)(z:F.natDegree=1)(af:contactDeriv F=0)(t:Irreducible (liftCRat F))(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(aa:∀ j,(F.coeff j).natDegree<=5)(ag:∀ i,twOrdGE (localized (x i) (y i) g) (h i))(o:∀ i,∃ a b,a+b=h i/\twCoeff (localized (x i) (y i) g) a b≠0)(a L:B-> Fibre K)(db:B->ℕ)(hd:∀ i,db i<= JB)(ab:∀ i,L i≠0)(ha:∀ i,Bounds (a i) 0 5 0)(hL:∀ i,Bounds (L i) 0 (db i) H)(p:(∑ i,Fintype.card (Seeds (c i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (c (f r)) s (n r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H m)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (c i-h i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H m db)) :
  ∃ (u:Global K w W s q T)(v:Aux K c h s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) g*multiplier (decode (localWidth q (T-H)) (v i))) (c i)) /\
   (∀ r:R,∀ l< n r,∀ j,2*c (f r)+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (f r)) (y (f r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (k r)) (y (k r)) g) (a r) (L r) (m r)
    (localSource (x (k r)) (y (k r)) u)) :=
 uCPO hw hs hH ad x y hy h c f k n
  (fun r=>c (f r)) m g F ae height ac z af t d dn dp
  cap aa ag o a L db hd ab ha hL p
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
section
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private lemma uCIZ (n:ℕ)(h:n<=5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0;change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b;rw[<-map_pow,coeff_C_zero] at b;exact b.mono (by simp) (by simpa using h) (by simp)
lemma u7V {w W WF s q T H J JB:ℕ}(p:1< w)(hs:1<= s)(hH:H<= T)(aq:W/(w-1)<= JB\/J+s<= JB)(x:I↪K)(y:I-> K[X])(c:R-> I)(ex:E-> I)(n:Finset I)(depth:ℕ)(k m b:I->ℕ)(h:R->ℕ)(g l:E->ℕ)(ai: ∀ i∈n,∃ r,c r=i/\h r=depth)(an: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\h r=b i)\/(∃ r:E,ex r=i/\g r=b i))(f:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(t:F=∑ e,cC (f e)*ucS e.1)(height:mixed q F<= H)(ab:Irreducible F)(o:F.natDegree=1)(aa:contactDeriv F=0)(ae:wdeg w F<= WF)(ar:w-1<= WF)(af:(F.coeff 1).natDegree=4)(ac: ∀ i,twOrdGE (localized (x i) (y i) f) (k i))(ak: ∀ j,(F.coeff j).natDegree<=5)(aj:Irreducible (liftCRat F))(ad: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) f) a b≠0)(hy: ∀ i,(y i).natDegree<= q)(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(am: ∀ r,k (c r)=2)(ao: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(L:E-> Fibre K)(db:E->ℕ)(hd: ∀ i,db i<= JB)(al: ∀ i,L i≠0)(ap: ∀ i,l i<=5)(hL: ∀ i,Bounds (L i) 0 (db i) H)(ah: ∀ r,(localized (x (ex r)) (y (ex r)) f).coeff 0=
   (X:Fibre K)^(l r)*L r)(ag:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.TightTests (m (c r)) s (h r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows E s JB T H g)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E s JB T H g db)):
  ∃ (Q':BiPoly (Polynomial K))(excluded:Finset K),Q'≠0/\Q'.natDegree<= J+4*s /\
   excluded.card<= Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q' w+2*depth*n.card<= W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=
    lineOrd Q' (x i) (y i)+(if i∈n then 2*depth else 0)) /\
   ∀ z∉excluded,∀ (P:K[X])(fits:Finset I),P.natDegree<= w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=uCPS p hs hH aq x y hy k m c ex h g
  f F t height ab o aa aj d dn dp cap ak ac ad (fun i=> (X:Fibre K)^l i) L db hd al
  (fun i=> uCIZ (l i) (ap i)) hL ag
 have gs:=(unI ((by decide:0<1).trans p) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<= J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J o gs cap.le capG
 exact urR p hs x y c ex n depth k m b h g l ai an
  f F t height ab o aa ae ar af ac am ao u v proper bound primary rtests L ah etests
end
end ProximityPrize.SubmissionBinaryLower.uda
end ProofsFourTight69
section ProofsPureBudget65
section UnitCrossExtra66
namespace ProximityPrize.SubmissionBinaryLower.uAC2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma uDcP:affineMoments 1048575 2750 15221 2751 = ![3785376,6939856000,0,7276956035272000,0xd05027910075b370,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2750 15221 15221 = ![38084111,315131142460,0,0x495f424eb283018,0xb77de5551bbf55a893,0,0,0]:=udB_m uDcP (by decide +kernel)
private lemma ulY:affineMoments 1048575 2750 15221 15222 = ![38086861,315173000210,0,0x4961c1015cfd01f,0xb7872ac66adfd368c6,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2750 15221 17972 = ![41868111,376195442460,3468036000,0x5796f897404daf8,0xef98daef88a38b7cc3,0x3458e09ef7bfa1bd0,57556391992000,4769416036000]:=udB_t ulY (by decide +kernel)
private lemma uBfB:affineMoments 1048575 2749 15217 2750 = ![3782625,6932290750,0,7269023307035875,0xd002a6efe4c57c6a,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2749 15217 15218 = ![38063391,314893555228,0,0x49511904a09ad5b,0xb75117780f8f8d5c46,0,0,0]:=udB_m uBfB (by decide +kernel)
private lemma ulT:affineMoments 1048575 2749 15217 17966 = ![41841891,375855244478,3464254750,0x5782b1965d11c41,0xef50a2869c24736177,0x3446a2fa05b4f0fab,57478048276000,4762483745250]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2749 15217 17967 = ![41841891,375855244478,3464254750,0x5782b1965d11c41,0xef50a2869c24736177,0x3446a2fa05b4f0fab,57478048276000,4762483745250]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,878,11049803827,163,145,427940,9022473435,(if q=1 then 20070180110 else 35630225756),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5133 26221 28142581563 229653824 q (657840594*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA5F:rankKerD 5133 2750=56533368161/\localMoment 5133 2750=0xe3ba9e28eed6:=
 ubt.ubs' (by decide +kernel)
lemma uA5E:rankKerD 5133 2749=56517351214/\localMoment 5133 2749=0xe3a4d0e25444:=
 ubt.ubs' (by decide +kernel)
lemma uA5G:rankKerD 5134 2750=56557827670/\localMoment 5134 2750=0xe3dc5f159995:=
 ubt.ubs' (by decide +kernel)
lemma uA5D:rankKerD 5132 2749=56492904722/\localMoment 5132 2749=0xe3831677542d:=
 ubt.ubs' (by decide +kernel)
lemma uA6d:rankKerD 6430 2750=92880699790/\localMoment 6430 2750=489881631096565:=
 ubt.ubs' (by decide +kernel)
lemma uA6c:rankKerD 6428 2749=92790099194/\localMoment 6428 2749=489246341901517:=
 ubt.ubs' (by decide +kernel)
lemma uA6p:rankKerD 6533 2750=96163810061/\localMoment 6533 2750=513685424090718:=
 ubt.ubs' (by decide +kernel)
lemma uA6o:rankKerD 6530 2749=96038890535/\localMoment 6530 2749=512792276262385:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAC2
namespace ProximityPrize.SubmissionBinaryLower.uAC2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def _cfg:UgZCore.Cfg :=
  ⟨5133,2750,1297,1400,1,15221,26221,28142581563,229653824,657725094,657840594,0x52619e72dbac8000,false,0,3,
   ⟨true,878,11049803827,163,145,427940,9022473435,20070180110,0,0⟩,⟨true,878,11049803827,163,145,427940,9022473435,35630225756,0,0⟩,
   41868111,376195442460,3468036000,0x5796f897404daf8,0xef98daef88a38b7cc3,0x3458e09ef7bfa1bd0,57556391992000,4769416036000,
   41841891,375855244478,3464254750,0x5782b1965d11c41,0xef50a2869c24736177,0x3446a2fa05b4f0fab,57478048276000,4762483745250,
   56533368161,0xe3ba9e28eed6,56517351214,0xe3a4d0e25444,56492904722,0xe3831677542d,56557827670,0xe3dc5f159995,56492904722,0xe3831677542d,92880699790,489881631096565,92790099194,489246341901517,96163810061,513685424090718,96038890535,512792276262385⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA5F,uA5E,uA5D,uA5G,uA5D,uA6d,uA6c,uA6p,uA6o⟩
private lemma _aw : _cfg.checkAW 18843941325 2750 18838698450 2749 20599403847 (-2594) 206 (-2592) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x1af87b0c96ebf98c94a) 0x61c55f427594e8 0xe4789a64a85680 0x723934e0f5cb3e (-0x6cebde0d907e5e) 3323540907972 (-0x8d5e0f62a0bc4) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1af90a8e57fe72827ce) 0x61c55ee62eb019 0xe478ee1ee2635a 0x72398907039c30 (-0x6cea41fb51696e) 3684394268508 (-0x8d5fece22591a) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x1af97ccb33e3ad633eb) 0x61c5410e3662c3 0xe479429e697a2e 0x7239dd868ab304 (-0x6cea48b12a33fa) 4047031268508 (-0x8d5c315daf1a4) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x35f0f6187dc03c6cc08) 0xc38abe826cb4ed 0x1c8f134c37cbf86 0xe47269bf01b53a (-0xd9d7bc1859b610) 6647081811540 (-4973923982271750) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x35f2151bffe52e58910) 0xc38abdc9deeb4f 0x1c8f1dc37f0d93a 0xe473120b1d571e (-0xd9d483f3db8c30) 7368788532612 (-4974180337123250) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x35f2f995b7afa41a14a) 0xc38a8219ee50a3 0x1c8f28536ff06e2 0xe473bb0a2b84c6 (-0xd9d4915f8d2148) 8094062532612 (-4973667347607750) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:289299*1000000<=1000000*t+2336795*n₀+1168273*n₁-1114047*n₃-90374*tau+119*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end ProximityPrize.SubmissionBinaryLower.uAC2
end UnitCrossExtra66
section UnitPureBudget65
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uAog
open Polynomial ubl ubY uu7
open ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "ι" => planeMap
local notation "δ" => rationalDerivative
local notation "d" => spatialDegree
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):ι p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma plus {a b:E}(e:b≠0)(h:d a<d b):
  a+b≠0 /\ d (a+b)=d b:=by by_cases c:a=0;{simpa only[c,zero_add] using And.intro e (rfl:d b=d b)};exact usV c e h
private lemma smallPlus (a b:E)(l:ℤ)(c:0<=l)(e:d a<=l)(f:d b<=l):d (a+b)<=l:=by by_cases h:a+b=0;{rw[h,show d (0:E)=0 by simp[spatialDegree]];exact c};exact (ukm h).trans (max_le e f)
private lemma smallMul (a b:E)(l:ℤ)(z:0<=l)(c:d a+d b<=l):d (a*b)<=l:=by by_cases h:a=0;{rw[h,zero_mul,show d (0:E)=0 by simp[spatialDegree]];exact z};by_cases u:b=0;{rw[u,mul_zero,show d (0:E)=0 by simp[spatialDegree]];exact z};rwa[uc8 h u]
private lemma trunc (lam:E)(b:lam=ι (C (Ndom.coeff 1))):
  ∃ L:E,L≠0 /\ d L=1048576 /\ d (δ L)<=0 /\ ι Ndom=L^2+lam*ι X:=by
 obtain ⟨c₀,c₁,ν,_,form,_,_,mn,md,_,_,_⟩:=Ndom_decomp;have e:Ndom.coeff 1=c₀:=C_injective (ue4.1.symm.trans md);let μ:K:=(frobeniusEquiv K 2).symm c₁;have f:μ^2=c₁:=frobeniusEquiv_symm_pow_p _ _ _;let L:E:=(ι ν)^2+ι (C μ)*ι X
 have ff:ι Ndom=L^2+lam*ι X:=by
  rw[b,e,form];dsimp only[L];rw[add_pow_char _ _ 2,mul_pow,<-map_pow planeMap (C μ),<-C_pow,f];simp only[map_add,map_mul,map_pow];ring
 have i:d (ι Ndom)=2097152:=by rw[spatialDegree_algebraMap,udu];rfl
 have j:d (lam*ι X)=1:=by
  rw[b,uc8 (nz _ (C_ne_zero.mpr ue4.2.1)) (nz _ X_ne_zero),
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,natDegree_X]
  norm_num
 have a:=plus (nz _ mn) (show d (lam*ι X)<d (ι Ndom) by omega)
 have g:lam*ι X+ι Ndom=L^2:=by rw[ff,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 rw[g] at a;have c:L≠0:=fun h=>a.1 (by rw[h,zero_pow (by decide)])
 rw[udA c] at a;refine ⟨L,c,by omega,?_,ff⟩
 dsimp only[L]
 rw[ufR,uhJ,ugO,
  ufU,ufU,derivative_C,derivative_X,
  map_zero,map_one,zero_mul,mul_one,zero_add,zero_add,spatialDegree_algebraMap,natDegree_C]
 simp
private lemma uBUA (A B C₀ V M R:E)(a t k:ℤ)(c:A≠0)(l:B≠0)(f:M≠0)(i:R≠0)(j:d A=a)(y:d M=2097152)(v:d B<=2097150+t)(g:d C₀<=4194300+t)(z:k=a+2*d R)(r:0<=a)(s:a<=80000)(th:t<=275000)(x: -51000<=k)(w:k<=25000)(e:C₀=A*V^4+B*V^2+A*M^3*R^4):
  V≠0 /\ 4*d V=6291456+2*k-2*a:=by
 have n:=mul_ne_zero (mul_ne_zero c (pow_ne_zero 3 f)) (pow_ne_zero 4 i)
 have p:d (A*M^3*R^4)=6291456+2*k-a:=by
  rw[uc8 (mul_ne_zero c (pow_ne_zero 3 f)) (pow_ne_zero 4 i),
   uc8 c (pow_ne_zero 3 f),udA f,udA i]
  omega
 have b:V≠0:=by
  intro h;rw[h,zero_pow (by decide),zero_pow (by decide),mul_zero,mul_zero,zero_add,zero_add] at e
  rw[e] at g;omega
 have q:d (A*V^4)=a+4*d V:=by rw[uc8 c (pow_ne_zero 4 b),udA b,j];rfl
 have o:d (B*V^2)<=2097150+t+2*d V:=by
  rw[uc8 l (pow_ne_zero 2 b),udA b];omega
 refine ⟨b,?_⟩;rcases lt_trichotomy (4*d V) (6291456+2*k-2*a) with h|h|h
 .have m:=smallPlus (A*V^4) (B*V^2) (6291456+2*k-a-1) (by omega) (by omega) (by omega)
  have u:=(plus n (show d (A*V^4+B*V^2)<d (A*M^3*R^4) by omega)).2
  rw[e] at g;omega
 .exact h
 .have m:=smallPlus (B*V^2) (A*M^3*R^4) (a+4*d V-1) (by omega) (by omega) (by omega)
  have u:=(plus (mul_ne_zero c (pow_ne_zero 4 b))
   (show d (B*V^2+A*M^3*R^4)<d (A*V^4) by omega)).2
  rw[e,add_assoc,add_comm (A*V^4)] at g;omega
private lemma first (A P V H C₀:E)(a t k:ℤ)(o:A≠0)(b:P≠0)(c:V≠0)(l:d A=a)(r:d P=2097152+k)(w:1507000<=d V)(p:d C₀<=4194300+t)(h0:d H<=5242874+t)(s:t<=275000)(v:190000<=t)(m:a<=80000)(q: -51000<=k)(n:0<=a)(wr:P^2*V=A*H+C₀*δ (A*V)):
  δ (A*V)≠0 /\ 4+2*k+d V-t<=d (δ (A*V)):=by
 have g:d (P^2*V)=4194304+2*k+d V:=by
  rw[uc8 (pow_ne_zero 2 b) c,udA b];omega
 have j:=smallMul A H (a+5242874+t) (by omega) (by omega)
 have i:δ (A*V)≠0:=by
  intro h;rw[h,mul_zero,add_zero] at wr;rw[wr] at g;omega
 have f:=smallMul C₀ (δ (A*V)) (4194300+t+max 0 (d (δ (A*V)))) (by omega) (by omega)
 have e:=ukm (wr ▸ mul_ne_zero (pow_ne_zero 2 b) c);rw[<-wr] at e;refine ⟨i,?_⟩;omega
private lemma uCNq (U Q M W L g lam:E)(a k:ℤ)(un:U≠0)(h:Q≠0)(f:L≠0)(c:δ U≠0)(ud:1507000<=d U)(qd:0<=d Q)(qh:d Q<=180000)(s: -51000<=a+k)(w:1048576+a+k<d (δ U))(x:d (δ U)<=1324000)(wd:d W=a+k)(t:a<=80000)(kh:k<=25000)(ld:d L=1048576)(sd:d (δ L)<=0)(m:δ M=lam)(lc:d lam=0)(r:d (M*W+Q*U)<=(2097152+k+a))(i:δ W=0)(l:δ g=0)(n:δ Q≠0->0<=d (δ Q)):
  let B:=g*U^2+L*(M*W+Q*U)
  δ B≠0 /\ 1048576+d (δ U)<=d (δ B):=by
 intro B
 have j:δ Q*U+Q*δ U≠0 /\ d (δ U)<=d (δ Q*U+Q*δ U):=by
  have o:=mul_ne_zero h c;have y:=uc8 h c
  by_cases b:δ Q=0
  .rw[b,zero_mul,zero_add]
   exact ⟨o,by omega⟩
  have p:=n b;have z:=uc8 b un;have v:=plus (mul_ne_zero b un) (show d (Q*δ U)<d (δ Q*U) by omega)
  rw[add_comm];exact ⟨v.1,by omega⟩
 have lo:=smallMul lam W 105000 (by omega) (by omega)
 have e:=plus j.1 (show d (lam*W)<d (δ Q*U+Q*δ U) by omega)
 have hw:=uc8 f e.1;have q:=smallMul (δ L) (M*W+Q*U) (2097152+k+a) (by omega) (by omega)
 have v:=plus (mul_ne_zero f e.1)
  (show d (δ L*(M*W+Q*U))<d (L*(lam*W+(δ Q*U+Q*δ U))) by omega)
 unfold B
 rw[ufR,ugO,l,uhJ,zero_mul,mul_zero,zero_add,zero_add,
  ugO,ufR,ugO,m,i,mul_zero,add_zero,
  ugO]
 exact ⟨v.1,by omega⟩
private lemma last (U Q M W L g lam A C₀:E)(a t k v:ℤ)(un:U≠0)(y:Q≠0)(q:L≠0)(m:δ U≠0)(ud:1507000<=d U)(w:0<=d Q)(x:d Q<=180000)(dd:4+2*k+v-t<=d (δ U))(j:d (δ U)<=1324000)(wd:d W=a+k)(e:a<=80000)(o:k<=25000)(kl: -51000<=k)(p:d L=1048576)(sd:d (δ L)<=0)(r:δ M=lam)(lc:d lam=0)(ab:d (M*W+Q*U)=2097152+k+a)(b:δ W=0)(n:δ g=0)(s:δ Q≠0->0<=d (δ Q))(ad:d A=a)(ac:0<=a)(f:A≠0)(cc:d C₀<=4194300+t)(th:t<=275000)(tl:190000<=t)(vd:1507000<=v)(ve:4*v=6291456+2*k-2*a)(sq:(g*U^2+L*(M*W+Q*U))^2=lam*A^3*C₀+lam*ι X*(M*W+Q*U)^2):
  1048576<=3*t+4*a-5*k:=by
 let B:=g*U^2+L*(M*W+Q*U)
 obtain ⟨dn,dh'⟩:=uCNq U Q M W L g lam a k un y q m ud w x (by omega)
  (by omega) j wd e o p sd r lc (by omega) b n s
 have i:B≠0:=by
  intro h;apply dn;change δ B=0;rw[h,show (0:E)=0^2 by simp,uhJ]
  simp
 have aa:=ujh B dn;have l:=smallMul lam (A^3) (3*a) (by omega) (by rw[udA f];omega)
 have ll:=smallMul (lam*A^3) C₀ (3*a+4194300+t) (by omega) (by omega)
 have lx:=smallMul lam (ι X) 1 (by omega)
  (by rw[spatialDegree_algebraMap,natDegree_X];omega)
 have hi:d ((M*W+Q*U)^2)<=2*(2097152+k+a):=by
  rw[pow_two];exact smallMul _ _ _ (by omega) (by omega)
 have z:=smallMul (lam*ι X) ((M*W+Q*U)^2) (3*a+4194300+t) (by omega) (by omega)
 have c:=smallPlus _ _ (3*a+4194300+t) (by omega) ll z
 rw[<-sq,udA i] at c;change 1048576+d (δ U)<=d (δ B) at dh';omega
private lemma folded (A B C₀ V M R Q W L g lam:E)
  (ff:M=L^2+lam*ι X) (gl:g^2=lam) (form:C₀=A*V^4+B*V^2+A*M^3*R^4)
  (w:W^2=A^4*lam*R^4) (q:Q^2*M=lam*(A*B)):
  (g*(A*V)^2+L*(M*W+Q*(A*V)))^2=
    lam*A^3*C₀+lam*ι X*(M*W+Q*(A*V))^2:=by
 have l:L^2=M+lam*ι X:=by rw[ff,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have aux:M*(M*W+Q*(A*V))^2=lam*A^3*(B*V^2+A*M^3*R^4):=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,w]
  linear_combination (A*V)^2*q
 rw[add_pow_char _ _ 2,mul_pow,gl,mul_pow L,l,add_mul,aux,form]
 ring
lemma bound {D:ubN} {s:ubh D} {p q r:K[X]}
  (data:NativePureSquareData s p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (a t k:ℤ) (ad:((D.gj 2).natDegree:ℤ)=a) (td:(D.W_F:ℤ)-5242874=t) (kd:d data.rootK=k)
  (ah:a<=80000) (tl:190000<=t) (th:t<=275000) (kl: -51000<=k) (kh:k<=25000):
  1048576<=3*t+4*a-5*k:=by
 let A:=ι (D.gj 2)
 let B:=ι (D.gj 1)
 let C₀:=ι (D.gj 0)
 let M:=ι Ndom
 let P:=ι p
 let Q:=ι q
 let V:=planeValue s
 let U:=A*V
 let W:=A*data.rootK
 let lam:=ι (C (Ndom.coeff 1))
 have ac:0<=a:=by omega
 have an:A≠0:=nz _ D.ucc
 have mn:M≠0:=nz _ (fun h=>by have e:=udu;rw[h,natDegree_zero] at e;omega)
 have md:d M=2097152:=by dsimp only[M];rw[spatialDegree_algebraMap,udu];rfl
 have mm:δ M=lam:=by dsimp only[M,lam];rw[ufU,ue4.1]
 have ld:d lam=0:=by dsimp only[lam];rw[spatialDegree_algebraMap,natDegree_C];rfl
 have Ad:d A=a:=by dsimp only[A];rw[spatialDegree_algebraMap,ad]
 have bc:d B<=2097150+t:=by
  dsimp only[B];rw[spatialDegree_algebraMap]
  have f:=D.uh3 1
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at f
  omega
 have cc:d C₀<=4194300+t:=by
  dsimp only[C₀];rw[spatialDegree_algebraMap]
  have f:=D.uh3 0
  change (D.gj 0).natDegree<=D.W_F+1-1048575 at f
  omega
 have Qn:Q≠0:=nz _ qn
 have qd:0<=d Q:=by dsimp only[Q];rw[spatialDegree_algebraMap];positivity
 have qh:d Q<=180000:=by
  have h:=data.q_degree bn qn
  dsimp only[B] at bc
  dsimp only[Q]
  rw[spatialDegree_algebraMap] at bc ⊢
  omega
 obtain ⟨γ,hγ,kform⟩:=data.root_form
 let G:=ι (C γ)
 have gn:G≠0:=nz _ (C_ne_zero.mpr (fun z=>ue4.2.1 (by rw[<-hγ,z,zero_pow (by decide)])))
 have ge:G^4=lam:=by dsimp only[G,lam];rw[<-map_pow,<-C_pow,hγ]
 have rd:k=a+2*d data.R:=by
  change data.rootK=A*(G*data.R)^2 at kform
  rw[<-kd,kform,uc8 an (pow_ne_zero _ (mul_ne_zero gn data.R_ne)),
    udA (mul_ne_zero gn data.R_ne),uc8 gn data.R_ne,Ad,
    show d G=0 by dsimp only[G];rw[spatialDegree_algebraMap,natDegree_C];rfl]
  ring
 obtain ⟨vn,ve⟩:=uBUA A B C₀ V M data.R a t k an (nz _ bn) mn data.R_ne Ad md
   bc cc rd ac ah th kl kh data.quartic
 have vd:1507000<=d V:=by omega
 have un:U≠0:=mul_ne_zero an vn
 have ud:d U=a+d V:=by dsimp only[U];rw[uc8 an vn,Ad]
 have wd:d W=a+k:=by dsimp only[W];rw[uc8 an data.rootK_ne,Ad,kd]
 have pEq:P=M*data.rootK+Q*V:=by
  have h:P^2+Q*(Q*V^2)=M^2*data.rootK^2:=by
   have e:=data.det
   rw[data.centre] at e
   exact e
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show P^2=(M*data.rootK+Q*V)^2 from ?_)).elim id
   (fun e=>e.trans (CharTwo.neg_eq _))
  rw[add_pow_char _ _ 2,mul_pow,mul_pow]
  linear_combination h-Q^2*V^2*CharTwo.two_eq_zero (R:=E)
 have high:=uc8 mn data.rootK_ne
 have low:=uc8 Qn vn
 have pp:=plus (mul_ne_zero mn data.rootK_ne) (show d (Q*V)<d (M*data.rootK) by omega)
 rw[add_comm,<-pEq] at pp
 have pd:d P=2097152+k:=by omega
 have hr:d (ι ((D.Pj 0).comp (X^2)))<=5242874+t:=by
  rw[spatialDegree_algebraMap,ujX]
  have z:=D.ulA 0
  change 2*(D.Pj 0).natDegree<=D.W_F-0 at z
  omega
 have wr:P^2*V=A*ι ((D.Pj 0).comp (X^2))+C₀*δ U:=by
  have h:=uy7 s 2 0
  rw[<-p2,map_pow,map_add,map_mul,map_mul] at h
  dsimp only[U,A]
  rw[us8 s 2]
  exact h
 obtain ⟨du,dd⟩:=first A P V _ C₀ a t k an pp.1 vn Ad pd vd cc hr th tl ah kl ac wr
 have dh:d (δ U)<=1324000:=by
  dsimp only[U,A]
  rw[us8 s 2,spatialDegree_algebraMap,ujX]
  have z:=D.ulA 2
  change 2*(D.Pj 2).natDegree<=D.W_F-4194300 at z
  omega
 have sum:d (M*W+Q*U)=2097152+k+a:=by
  rw[show M*W+Q*U=P*A by rw[pEq];unfold W U;ring,uc8 pp.1 an,pd,Ad]
 have ws:W=(A*(G*data.R))^2:=by
  change data.rootK=A*(G*data.R)^2 at kform
  dsimp only[W];rw[kform];ring
 have flat:δ W=0:=by rw[ws,uhJ]
 have prod:Q^2*M=lam*(A*B):=by
  have h:=data.q_form
  unfold udN at h
  rw[map_mul] at h
  change Q^2=lam*(A*B/M) at h
  rw[h,mul_assoc,div_mul_cancel₀ _ mn]
 obtain ⟨L,ln,Ld,Ls,ff⟩:=trunc lam rfl
 have pq:δ Q≠0->0<=d (δ Q):=by
  intro _
  dsimp only[Q];rw[ufU,spatialDegree_algebraMap];positivity
 apply last U Q M W L (G^2) lam A C₀ a t k (d V) un Qn ln du (by omega) qd qh dd dh wd ah kh
  kl Ld Ls mm ld sum flat (uhJ _) pq Ad ac an cc th tl vd ve
 apply folded A B C₀ V M data.R Q W L _ lam ff (by rw[<-pow_mul];exact ge) data.quartic _ prod
 rw[ws,<-ge]
 ring
end ProximityPrize.SubmissionBinaryLower.ubQ.uAog
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY ucP uby
open ubQ ucB ucb ucZ
open ucg uea
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
def uBCV (t n m v z exc:ℤ):Prop:=
 ∀ e₂ f₁:ℤ,0<=z->0<=e₂->e₂=exc->e₂<=289413->0<=f₁->(241132<=f₁\/e₂-z<=f₁)->
 2730*z+2158*(n+m+e₂)+972*v<=1017832990+14*f₁ /\
 1076029767918+761999*z<=4000000*t+7374062*n+3669377*m-3862504*v+7115*f₁-33241*e₂
structure PureSquareRows (t n m v z exc:ℤ) where
  k : ℤ
  a : ℤ
  apos : 0<=a
  res : 10*k-2*a<=8*t-2097176
  lower : exc-n<=k
  finite : 3*a<=10*k+9*(n+m)+4*n-27*v
  parity : 3*a<=11*k+6*(n+m)+8*n-27*v
  joint : 3*a+2*z<=11*k+8*(n+m)+8*n-27*v
  den : z<=k+2*n
  cross : 1000*t+1200*(n+m)<=297500000+1090*v+68*z
  short41b : 1000*t+1278*(2*n+m)<=317877000+1210*v
  degree : a<=80000->190000<=t→t<=275000-> -51000<=k->k<=25000->1048576<=3*t+4*a-5*k
def uAQ9 (D:ubN):Prop:=
  uBCV ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (uby.denominator (D.gj 2)).natDegree (ujU D).card /\
  Nonempty (PureSquareRows ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (uby.denominator (D.gj 2)).natDegree (ujU D).card)
private lemma uDAs {D:ubN} {s:ubh D} {p q r:K[X]}(data:NativePureSquareData s p q r):
  10*spatialDegree data.rootK-2*((D.gj 2).natDegree:ℤ)<=8*((D.W_F:ℤ)-5242874)-2097176:=by
 have b (P:K[X]) (pn:P≠0):planeMap P≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
 have f:Ndom≠0:=fun z=> by have h:=udu;rw[z,natDegree_zero] at h;omega
 have a:=b _ D.ucc;have g:=b _ D.ResY_ne_zero;have lam:=b _ (C_ne_zero.mpr ue4.2.1);have e:=congrArg spatialDegree data.resultant_eq
 rw[uc8 (mul_ne_zero g a) lam,uc8 g a,
  uc8 (pow_ne_zero 11 (b _ f)) (pow_ne_zero 10 data.rootK_ne),
  udA (b _ f),udA data.rootK_ne,
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  spatialDegree_algebraMap,natDegree_C,udu] at e
 have d:=D.hWF_lo;have c:=D.uAGZ;change 5242875<= D.W_F+1 at d;change D.ResY.natDegree<=8*D.W_F-20971500+4+(D.gj 2).natDegree at c;clear*-e c d;omega
private lemma uDAj (k a t n m v z exc:ℤ)(x:0<=t)(w:0<= n)(s:0<= m)(y:0<= v)(p:0<=a)(f:10*k-2*a<=8*t-2097176)(l:exc-n<=k)(j:3*a<=10*k+9*(n+m)+4*n-27*v)(g:3*a<=11*k+6*(n+m)+8*n-27*v)(i:3*a+2*z<=11*k+8*(n+m)+8*n-27*v)(q:z<= k+2*n)(o:1000*t+1300*(2*n+m)<=318958000+1197*v)(r:1000*t+1200*(n+m)<=297500000+1090*v+68*z)(b:a<=80000->190000<=t→t<=275000-> -51000<=k->k<=25000->1048576<=3*t+4*a-5*k):
  uBCV t n m v z exc:=by
 intro c f₁ sz nn eq high nf cash;subst c;rcases cash with fee|fee <;> constructor
 all_goals
  first
  | linarith
  | (by_contra! bad
     have hi:a<=80000:=by linarith
     have lo:190000<=t:=by linarith
     have th:t<=275000:=by linarith
     have e: -51000<=k:=by linarith
     have d:k<=25000:=by linarith
     have h:=b hi lo th e d;linarith)
lemma uDAn {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I}(d:NativeAt f z P Az)(c:LowRepresentative d)(l:ujF.Geometry f)(s:ubh d.D)(p0:s.P0=0)(e:d.D.gj 1≠0)(ae:rationalDerivative (udN d.D)=0)(j:upf d.D):
  uAQ9 d.D:=by
 obtain ⟨p,Q,r,data,qn,_,p2,q2,r2,_,finite⟩:=
  uCWM d c l s p0 e ae j
 have x:=data.uDIL e qn p2 q2 r2 c.orderCap d.primitiveFibre;have g:=data.uCDU e qn p2 q2 r2 c.orderCap d.primitiveFibre;rw[Nat.cast_add] at g;have i:=data.uCDT e qn p2 q2 r2 c.orderCap d.primitiveFibre;rw[Nat.cast_add] at i;have o:=data.uCcB e qn p2 q2 r2 c.orderCap d.primitiveFibre;rw[Nat.cast_add] at finite;have aa:=d.D.hWF_lo;norm_num[wY] at aa;have b:=ueQ d (d.orders ▸ c.orderCap);let t:ℤ:=(d.D.W_F:ℤ)-5242874;let a:ℤ:=(d.D.gj 2).natDegree;let k:=spatialDegree data.rootK;let n:ℤ:=d.D.n0;let m:ℤ:=d.D.n1;let v:ℤ:=d.D.n3;let z:ℤ:=(uby.denominator (d.D.gj 2)).natDegree;let exc:ℤ:=(ujU d.D).card;have y:0<=a:=Int.natCast_nonneg _;have res:10*k-2*a<=8*t-2097176:=uDAs data
 have ab:1000*t+1177*(n+m)<=292500000+1094*v+83*z:=by
  unfold upf at j;unfold t n m v z;clear*-aa j;omega
 have sh:1000*t+1300*(2*n+m)<=318958000+1197*v:=by
  unfold t n m v;rw[d.weight,b.1,b.2.1,b.2.2.2];have h:=l.short39;clear*-h;omega
 have ah:1000*t+1278*(2*n+m)<=317877000+1210*v:=by
  unfold t n m v;rw[d.weight,b.1,b.2.1,b.2.2.2];have h:=l.short41b;clear*-h;omega
 have hc:1000*t+1200*(n+m)<=297500000+1090*v+68*z:=by
  have ad:3*a<=11*k+6*(n+m)+8*n-27*v:=g;have ac:z<=k+2*n:=o;have ag:0<=n:=Int.natCast_nonneg _;have af:0<=m:=Int.natCast_nonneg _;linarith only[ab,res,ad,ac,sh,ag,af]
 have w:=uAog.bound data e qn p2 r2 a t k rfl rfl rfl
 refine ⟨uDAj k a t n m v z exc (by unfold t;omega) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) y res x finite g i o sh hc w,?_⟩
 exact ⟨⟨k,a,y,res,x,finite,g,i,o,hc,ah,w⟩⟩
end ProximityPrize.SubmissionBinaryLower.uxZ
end UnitPureBudget65
end ProofsPureBudget65
namespace ProximityPrize.SubmissionBinaryLower.UgZ7VCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz udC ueF ueS ucb udR ucF uby uda ubY udo
open udH (udb feeRows)
open udj (regular three)
open ucg (count)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount)
open UgZCore
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma ugZ {c:Cfg}(a:Cert c)(o:c.isTight = true)(ad:c.excStep = 3)
    {u₀ u₁:I -> K} {q:ℕ}(x:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(p:ResidualWindow f)(v : ∀ i,f.k i <= 3)(w:f.WF <= 5671510)(_n3 : (three f).card <= 96471)(d:K[X][X])(g:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(ab : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(ag : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(af:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)):=by
  classical
  have ok:=of_decide_eq_true a.hok
  have ah : 1 <= c.s:=by omega
  have t : 2 <= c.J + c.s:=by omega
  let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1 * q
  obtain ⟨hT,hbud⟩:=setup_budget a x f p v w d g af
  simp only[o,↓reduceIte] at hbud
  have rr:=rr_tight a o q H
  have n:=(tail_debt_upP c ad t (excTwo f).card T H hT).trans_eq (by rw[ud4])
  have aa :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) +
       Fintype.card (ExceptionalRows (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ExceptionalColumns (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;push_cast;rw[rr];dsimp only[T,H,h] at hbud n ⊢;push_cast at hbud n ⊢;linarith only[hbud,n]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
  choose L Ln Lb Lf using fun i=>exc_tail c f le_rfl (e i) (emem i)
  have l (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have y :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (∑ j,Fintype.card (ubo.TightTests (c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H))) +
       Fintype.card (ExceptionalRows (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ExceptionalColumns (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)):=by
    have tc:=ugxTight (fun j=>c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H) (fun j=>(l j).2.2.1)
    have gc:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s - 1) q (T - H) (c.J - 4) d.natDegree h
    rw[tc,gc];exact aa
  have ac (i:I) (hi' : i ∈ regular f) : ∃ j,r j = i /\ c.r = c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
  have ae (i:I) (non:c.missDepth f i ≠ 0) :
      (∃ j,r j = i /\ c.r = c.missDepth f i) \/ (∃ j,e j = i /\ c.e = c.missDepth f i):=by
    by_cases hr:i ∈ regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    by_cases m:i ∈ excTwo f
    . obtain ⟨j,hj⟩:=eonto i m;exact Or.inr ⟨j,hj,(exc_site c f i m).2.2.symm⟩
    . simp[Cfg.missDepth,hr,m] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d g).1
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=u7V
    (J:=c.J) (JB:=c.J + c.s) (by decide : 1 < wY) ah hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.primaryDepth f) (c.missDepth f)
    (fun _=>c.r) (fun _=>c.e) (fun _=>3) ac ae f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d g.1 g.2.1 cd (fun j=>(l j).1) (fun j=>(l j).2.1)
    L (fun _=>2) (fun _=>t) Ln (fun _=>by decide) Lb Lf y
  exact finish_ugZ a x f p v w S P Az ab ag Q E proper qcap ec sc wt ordQ capQ
lemma ugZ_zero {c:Cfg}(a:Cert c)(n:c.isTight = true)(m:c.e = 0)
    {u₀ u₁:I -> K} {q:ℕ}(v:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(o:ResidualWindow f)(p : ∀ i,f.k i <= 3)(t:f.WF <= 5671510)(_n3 : (three f).card <= 96471)(d:K[X][X])(g:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(y : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(af : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(ac:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)):=by
  classical
  have ok:=of_decide_eq_true a.hok
  have ag : 1 <= c.s:=by omega
  let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1 * q
  obtain ⟨hT,hbud⟩:=setup_budget a v f o p t d g ac
  have ah:c.ufrV = 0:=by unfold Cfg.ufrV;rw[m];simp
  have ai:c.uf7V = 0:=by unfold Cfg.uf7V;rw[m];simp
  simp only[n,↓reduceIte,ah,ai,mul_zero,zero_mul,add_zero] at hbud
  have rr:=rr_tight a n q H
  have ae:Fintype.card (ExceptionalRows (Fin 0) c.s (c.J + c.s) T H (fun _=>1)) = 0:=by simp[ExceptionalRows]
  have ad:Fintype.card (ExceptionalColumns (Fin 0) c.s (c.J + c.s) T H (fun _=>1) (fun _=>2)) = 0:=by simp[ExceptionalColumns]
  have x :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) +
       Fintype.card (ExceptionalRows (Fin 0) c.s (c.J + c.s) T H (fun _=>1)) +
       Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ExceptionalColumns (Fin 0) c.s (c.J + c.s) T H (fun _=>1) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;rw[ae,ad];push_cast;rw[rr];dsimp only[T,H,h] at hbud ⊢;push_cast at hbud ⊢;linarith only[hbud]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  have l (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have w :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (∑ j,Fintype.card (ubo.TightTests (c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H))) +
       Fintype.card (ExceptionalRows (Fin 0) c.s (c.J + c.s) T H (fun _=>1)) +
       Fintype.card (GradedSlots wY (c.weight f - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ExceptionalColumns (Fin 0) c.s (c.J + c.s) T H (fun _=>1) (fun _=>2)):=by
    have tc:=ugxTight (fun j=>c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H) (fun j=>(l j).2.2.1)
    have gc:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s - 1) q (T - H) (c.J - 4) d.natDegree h
    rw[tc,gc];exact x
  have aa (i:I) (hi' : i ∈ regular f) : ∃ j,r j = i /\ c.r = c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
  have ab (i:I) (non:c.missDepth f i ≠ 0) :
      (∃ j,r j = i /\ c.r = c.missDepth f i) \/ (∃ j:Fin 0,Fin.elim0 j = i /\ 1 = c.missDepth f i):=by
    by_cases hr:i ∈ regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    . simp[Cfg.missDepth,hr,m] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d g).1
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=u7V
    (J:=c.J) (JB:=c.J + c.s) (by decide : 1 < wY) ag hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r (Fin.elim0:Fin 0 -> I) (regular f) c.r f.k
    (c.primaryDepth f) (c.missDepth f) (fun _=>c.r) (fun _=>1) (fun _=>3) aa ab
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d g.1 g.2.1 cd (fun j=>(l j).1) (fun j=>(l j).2.1)
    (Fin.elim0:Fin 0 -> Fibre K) (fun _=>2) (fun i=>i.elim0) (fun i=>i.elim0)
    (fun i=>i.elim0) (fun i=>i.elim0) (fun i=>i.elim0) w
  exact finish_ugZ a v f o p t S P Az y af Q E proper qcap ec sc wt ordQ capQ
