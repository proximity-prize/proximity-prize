import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
section ProofsThinTotal69
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH uda
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
section
open ucK uck ucz ubo ujb
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
end
end ProximityPrize.SubmissionBinaryLower.udj
end ProofsThinTotal69
section ProofsThinGraded69
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
section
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
lemma uCPP {w W WF s q T H J JB:ℕ}(hw:1< w)(hs:1<= s)(hH:H<= T)(aC:W/(w-1)<= JB\/J+s<= JB)(x:I-> K)(y:I-> K[X])(hy:∀ i,(y i).natDegree<= q)(k f:I->ℕ)(n:R-> I)(m:B-> I)(ac ab:R->ℕ)(aa:B->ℕ)(c:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(am:F=∑ e,cC (c e)*ucS e.1)(height:mixed q F<= H)(al:Irreducible F)(ah:F.natDegree=1)(ao:contactDeriv F=0)(aw:Irreducible (liftCRat F))(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(aA:∀ j,(F.coeff j).natDegree<=5)(aD:∀ i,twOrdGE (localized (x i) (y i) c) (k i))(ar:∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) c) a b≠0)(a L:B-> Fibre K)(db:B->ℕ)(hd:∀ i,db i<= JB)(aB:∀ i,L i≠0)(ha:∀ i,Bounds (a i) 0 5 0)(hL:∀ i,Bounds (L i) 0 (db i) H)(ay:∀j,evalXAt (F.coeff 1) (x (m j))=0)(au:(∑ i,Fintype.card (Seeds (f i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (ab r) s (ac r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H aa)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (f i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H aa db)) :
  ∃ (u:Global K w W s q T)(v:Aux K f k s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) c*multiplier (decode (localWidth q (T-H)) (v i))) (f i)) /\
   (∀ r:R,∀ l< ac r,∀ j,2*ab r+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (n r)) (y (n r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (m r)) (y (m r)) c) (a r) (L r) (aa r)
    (localSource (x (m r)) (y (m r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)-> K;let V:=Aux K f k s 1 q T H;let C:=ud7 B s JB T H aa db-> K;let bx:=x ∘ m;let ad:=y ∘ m;let bf (r:B):=localized (bx r) (ad r) c
 let ax : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let af:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let aq:=(primary f k x y c).comp
  (ax.comp (LinearMap.fst K (U×V) C))
 let aj : ((U×V)×C)→ₗ[K]((r:R)-> ubo.TightTests (ab r) s (ac r) J q (T+s*H)-> K) :=
  LinearMap.pi (fun i =>
   (ubo.uACT F (x (n i)) (y (n i)) (ab i) (ac i) J (T+s*H)).comp af)
 let ae (i:B) : C→ₗ[K] ut0 K s JB T H (db i) (aa i) :=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let ak (i:B) : ((U×V)×C)→ₗ[K] Eqs49 K s JB T H (aa i) :=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (ad i))).comp
   (af.prod ((ae i).comp (LinearMap.snd K (U×V) C)))
 let ag : ((U×V)×C)→ₗ[K](ud2 B s JB T H aa-> K) :=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (ak r.1))
 let rows:=aq.prod (aj.prod ag)
 have bz (uvz:(U×V)×C) (h:ag uvz=0) (i:B):ak i uvz=0:=by
  funext j t;exact congrFun h ⟨i,j,t⟩
 let ap:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C);have ai:0< w:=by omega
 have an:=am ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  umH.Sharp.uAHz (by omega) _ _ (hy (m r)) c F am height aA ah (ay r) j
 have unique:∀ u,rows u=0 -> ap u=0 -> u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary f k x y c (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu;have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux f k x y c ai hs hH hy an aD ar
   (gradedNative d w W s q T J u,v) p uu
  have ez:ag ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩;let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (ad i);have e:af ((u,v),z)=0:=uu;have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (af ((u,v),z),ae i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero];exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.uAP6 (bf i) (a i) (L i) g (0,ae i z)
    hH (hd i) (aB i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K f s q T ×
    (((r:R)-> ubo.TightTests (ab r) s (ac r) J q (T+s*H)-> K)×(ud2 B s JB T H aa-> K)))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)-> K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using au
 obtain ⟨co,inj⟩:=uAFj dn dp w W s q T J hw F al.ne_zero ah ao cap;obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAEv rows ap _ co inj unique sz;let o:=gradedNative d w W s q T J u;have hp:primary f k x y c (o,v)=0:=congrArg Prod.fst zero;have av:=uAFk dn dp w W s q T J hw F al aw ah ao u notBad;have az:=(u4c dn dp w W s q T J hw u).2.2.2.2;have r:=u8S dn dp w W s q T J hw u;refine ⟨o,v,r.symm ▸ av,r.symm ▸ az,?_,?_,?_⟩
 .exact uyy f k x y c ai hs hH hy an (o,v) hp
 .have er:aj ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.uACT F (x (n i)) (y (n i)) (ab i) (ac i) J (T+s*H) o=0 :=
   congrFun er i
  exact ubo.uAms F (x (n i)) (y (n i)) (ab i) (ac i) J H ai
   (hy (n i)) height o eo l j hl lo hi
 .have eb:ag ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i;have e:=bz ((u,v),z) eb i;let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (ad i);change ug8.urh (bf i) (a i) (L i) g (o,ae i z)=0 at e
  have gr j:Bounds ((g o).coeff j) (s+2*j) JB T:=by
   rcases aC with h | h
   .exact (uAW9 hw (bx i) (ad i) (hy (m i)) o j).mono le_rfl h le_rfl
   .exact (uAlw dn dp hw (bx i) (ad i) (hy (m i)) u j).mono le_rfl h le_rfl
  exact ug8.uAS7 (bf i) (a i) (L i) g (o,ae i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
lemma uCPT {w W WF s q T H J JB:ℕ}(hw:1< w)(hs:1<= s)(hH:H<= T)(ae:W/(w-1)<= JB\/J+s<= JB)(x:I-> K)(y:I-> K[X])(hy:∀ i,(y i).natDegree<= q)(k c:I->ℕ)(g:R-> I)(f:B-> I)(n:R->ℕ)(m:B->ℕ)(h:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(af:F=∑ e,cC (h e)*ucS e.1)(height:mixed q F<= H)(ad:Irreducible F)(z:F.natDegree=1)(ag:contactDeriv F=0)(t:Irreducible (liftCRat F))(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(ab:∀ j,(F.coeff j).natDegree<=5)(ah:∀ i,twOrdGE (localized (x i) (y i) h) (k i))(o:∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) h) a b≠0)(a L:B-> Fibre K)(db:B->ℕ)(hd:∀ i,db i<= JB)(ac:∀ i,L i≠0)(ha:∀ i,Bounds (a i) 0 5 0)(hL:∀ i,Bounds (L i) 0 (db i) H)(aa:∀j,evalXAt (F.coeff 1) (x (f j))=0)(p:(∑ i,Fintype.card (Seeds (c i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (c (g r)) s (n r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H m)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (c i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H m db)) :
  ∃ (u:Global K w W s q T)(v:Aux K c k s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) h*multiplier (decode (localWidth q (T-H)) (v i))) (c i)) /\
   (∀ r:R,∀ l< n r,∀ j,2*c (g r)+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (g r)) (y (g r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (f r)) (y (f r)) h) (a r) (L r) (m r)
    (localSource (x (f r)) (y (f r)) u)) :=
 uCPP hw hs hH ae x y hy k c g f n
  (fun r=>c (g r)) m h F af height ad z ag t d dn dp
  cap ab ah o a L db hd ac ha hL aa p
end
section
open ucK uck ucz ubo ujb
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private lemma uCIb (n:ℕ)(h:n<=5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0;change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b;rw[<-map_pow,coeff_C_zero] at b;exact b.mono (by simp) (by simpa using h) (by simp)
lemma uAFu {w W WF s q T H J JB:ℕ}(p:1< w)(hs:1<= s)(hH:H<= T)(ar:W/(w-1)<= JB\/J+s<= JB)(x:I↪K)(y:I-> K[X])(c:R-> I)(ex:E-> I)(n:Finset I)(depth:ℕ)(k m b:I->ℕ)(h:R->ℕ)(g l:E->ℕ)(ai: ∀ i∈n,∃ r,c r=i/\h r=depth)(ao: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\h r=b i)\/(∃ r:E,ex r=i/\g r=b i))(f:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(t:F=∑ e,cC (f e)*ucS e.1)(height:mixed q F<= H)(ab:Irreducible F)(o:F.natDegree=1)(aa:contactDeriv F=0)(ae:wdeg w F<= WF)(au:w-1<= WF)(af:(F.coeff 1).natDegree=4)(ac: ∀ i,twOrdGE (localized (x i) (y i) f) (k i))(al: ∀ j,(F.coeff j).natDegree<=5)(aj:Irreducible (liftCRat F))(ad: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) f) a b≠0)(hy: ∀ i,(y i).natDegree<= q)(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(an: ∀ r,k (c r)=2)(ap: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(L:E-> Fibre K)(db:E->ℕ)(hd: ∀ i,db i<= JB)(am: ∀ i,L i≠0)(aq: ∀ i,l i<=5)(hL: ∀ i,Bounds (L i) 0 (db i) H)(ah: ∀ r,(localized (x (ex r)) (y (ex r)) f).coeff 0=
   (X:Fibre K)^(l r)*L r)(ak: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)(ag:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.TightTests (m (c r)) s (h r) J q (T+s*H)))+
    Fintype.card (ud2 E s JB T H g)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H g db)):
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
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=uCPT p hs hH ar x y hy k m c ex h g
  f F t height ab o aa aj d dn dp cap al ac ad (fun i=> (X:Fibre K)^l i) L db hd am
  (fun i=> uCIb (l i) (aq i)) hL ak ag
 have gs:=(unI ((by decide:0<1).trans p) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<= J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J o gs cap.le capG
 exact urR p hs x y c ex n depth k m b h g l ai ao
  f F t height ab o aa ae au af ac an ap u v proper bound primary rtests L ah etests
end
end ProximityPrize.SubmissionBinaryLower.uda
end ProofsThinGraded69
section ProofsPlainPayer49
namespace ProximityPrize.SubmissionBinaryLower.uAYW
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private lemma u8s:affineMoments 1048575 2800 10855 2801 = ![3924201,7325175200,0,7680991922752400,0xdfe063847333dc24,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDbZ:affineMoments 1048575 2800 10855 10855 = ![26479428,161320989556,0,0x258f78173a4cabc,0x43920ff177aae257a4,0,0,0]:=udB_m u8s (by decide +kernel)
private lemma uDba:affineMoments 1048575 2800 10855 10856 = ![26482228,161351383556,0,0x259147dda993924,0x4396dd03e93157d37c,0,0,0]:=udB_s uDbZ (by decide +kernel)
lemma ufc:affineMoments 1048575 2800 10855 13656 = ![30402228,207563609756,3660626200,0x3053bdb2d7cf564,0x62a76989595e7dbb08,0x28cd35f4a76a2a9cc,44861888747200,5125791346200]:=udB_t uDba (by decide +kernel)
private lemma u6V:affineMoments 1048575 2799 10851 2800 = ![3921400,7317332400,0,7672768162663800,0xdf8e95030e90b5a4,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBeL:affineMoments 1048575 2799 10851 10852 = ![26462974,161174847750,0,0x2586c2257862928,0x437d91e91d3d0691fe,0,0,0]:=udB_m u6V (by decide +kernel)
private lemma uBeR:affineMoments 1048575 2799 10851 13650 = ![30380174,207337091150,3656706200,0x30463d4d8dc2e40,0x62829917c6ee1cdb62,0x28be31b698ffc611c,44797392990000,5118474013800]:=udB_t uBeL (by decide +kernel)
lemma ufa:affineMoments 1048575 2799 10851 13651 = ![30380174,207337091150,3656706200,0x30463d4d8dc2e40,0x62829917c6ee1cdb62,0x28be31b698ffc611c,44797392990000,5118474013800]:=udB_s uBeR (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,894,10857015823,140,140,427945,9185636534,(if q=1 then 20040555205 else 35489386018),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 3600 22055 23749818803 233818824 q (646169984*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA4L:rankKerD 3600 2800=25846188000/\localMoment 3600 2800=89680099325700:=
 ubt.ubs' (by decide +kernel)
lemma uA4K:rankKerD 3600 2799=25839385800/\localMoment 3600 2799=89645330500500:=
 ubt.ubs' (by decide +kernel)
lemma uA4M:rankKerD 3601 2800=25862435801/\localMoment 3601 2800=89752712370700:=
 ubt.ubs' (by decide +kernel)
lemma uA4J:rankKerD 3599 2799=25823148000/\localMoment 3599 2799=89572783698300:=
 ubt.ubs' (by decide +kernel)
lemma uA49:rankKerD 4880 2800=51228127840/\localMoment 4880 2800=0xc7ae10351804:=
 ubt.ubs' (by decide +kernel)
lemma uA48:rankKerD 4878 2799=51167250519/\localMoment 4878 2799=0xc75d1aabd686:=
 ubt.ubs' (by decide +kernel)
lemma uA4p:rankKerD 4500 2800=42735093450/\localMoment 4500 2800=0x9d138a47def8:=
 ubt.ubs' (by decide +kernel)
lemma uA4o:rankKerD 4497 2799=42659706447/\localMoment 4497 2799=0x9cb565a4248c:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨3600,2800,1280,900,1,10855,22055,23749818803,233818824,646052384,646169984,0x52619e72dbac8000,false,0,3,
   ⟨true,894,10857015823,140,140,427945,9185636534,20040555205,0,0⟩,⟨true,894,10857015823,140,140,427945,9185636534,35489386018,0,0⟩,
   30402228,207563609756,3660626200,0x3053bdb2d7cf564,0x62a76989595e7dbb08,0x28cd35f4a76a2a9cc,44861888747200,5125791346200,
   30380174,207337091150,3656706200,0x30463d4d8dc2e40,0x62829917c6ee1cdb62,0x28be31b698ffc611c,44797392990000,5118474013800,
   25846188000,89680099325700,25839385800,89645330500500,25823148000,89572783698300,25862435801,89752712370700,25823148000,89572783698300,51228127840,0xc7ae10351804,51167250519,0xc75d1aabd686,42735093450,0x9d138a47def8,42659706447,0x9cb565a4248c⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA4L,uA4K,uA4J,uA4M,uA4J,uA49,uA48,uA4p,uA4o⟩
private lemma _aw : _cfg.checkAW 14318291625 2800 14313048750 2799 16000661119 (-2560) (-760) (-2558) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x12932b5493a4b0926d4) 0x45baa18b2b8b3a 0x950d877a194f9c 0x4a839bcdc1d10c (-0x4aab076eb9e448) 1394699704562 (-0x8ff46bf5c43e8) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1293ef6cdeda2cf0f6a) 0x45baa1482ba6b4 0x950ddd6cd68af2 0x4a83f2081df772 (-0x4aa9fc32dd7bc8) 1764463608820 (-0x8ff663fc1e1e0) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x129464a064fe7977c32) 0x45ba81c7c608bc 0x950e33e02f8af2 0x4a84487b76f772 (-0x4aa9e2889f0fc8) 2135475928820 (-0x8ff2736518370) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x252656a8abd1152a9a2) 0x8b7543148785e6 83909294035285846 0x95073799944406 (-0x95560edb8360dc) 2789399407420 (-5064958270027600) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x2527ded9423c0de7ace) 0x8b75428e87bcda 83910032324701698 0x9507e40e4c90d2 (-0x9553f863ca8fdc) 3528927215936 (-5065228866286400) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x2528c9404e84a6f545e) 0x8b75038dbc80ea 83910774929501698 0x950890f4fe90d2 (-0x9553c50f4db7dc) 4270951855936 (-5064687383688800) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:279401*1000000<=1000000*t+2137647*n₀+1068663*n₁-1070781*n₃-129025*tau+104*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end
end ProximityPrize.SubmissionBinaryLower.uAYW
end ProofsPlainPayer49
namespace ProximityPrize.SubmissionBinaryLower.UgZAFuCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz udC ueF ueS ucb udR ucF uby uda ubY udo
open udH (udb feeRows)
open udj (regular three)
open ucg (count)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount)
open UgZCore UgZUtiCore
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma ugZ {c:Cfg}(a:Cert c)(o:c.isTight = true)(ad:c.excStep = 2)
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
  have n:=(tail_debt_uti c ad t (excTwo f).card T H hT).trans_eq (by rw[ud4])
  have aa :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;push_cast;rw[rr];dsimp only[T,H,h] at hbud n ⊢;push_cast at hbud n ⊢;linarith only[hbud,n]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
  choose L Ln Lb Lf using fun i=>exc_tail c f le_rfl (e i) (emem i)
  have l (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have y :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (∑ j,Fintype.card (ubo.TightTests (c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H))) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)):=by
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
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uAFu
    (J:=c.J) (JB:=c.J + c.s) (by decide : 1 < wY) ah hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.primaryDepth f) (c.missDepth f)
    (fun _=>c.r) (fun _=>c.e) (fun _=>3) ac ae f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d g.1 g.2.1 cd (fun j=>(l j).1) (fun j=>(l j).2.1)
    L (fun _=>2) (fun _=>t) Ln (fun _=>by decide) Lb Lf (fun j=>(exc_site c f (e j) (emem j)).2.1) y
  exact finish_ugZ a x f p v w S P Az ab ag Q E proper qcap ec sc wt ordQ capQ
private lemma ugZ78WithGap {c:Cfg}(a:Cert c)(o:c.isTight = true)(ag:c.excStep = 2)
    {u₀ u₁:I -> K} {q:ℕ}(hq:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(p:ResidualWindow f)(x : ∀ i,f.k i <= 3)(y:f.WF <= 5671510)(_n3 : (three f).card <= 96471)(d:K[X][X])(g:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(ad : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(ak : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(W D l:ℕ)(v:CapWitness)(ai:uhe.allowance c.b c.pDeg W D q (c.pSeed1 * q) (l * q) v = true)(ac : 2 * ((c.b:ℤ) * 1476660 + c.t * (count f.k 3:ℤ) + c.e * (exceptionalCount f:ℤ)) - 1 +
      c.s * ((f.WF:ℤ) - 1048574) <= W)(af : (2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * ((f.WF:ℤ) - 5242874 +
      4 * (count f.k 0:ℤ) + 2 * (count f.k 1:ℤ) - 2 * (count f.k 3:ℤ) - 235680) <= (D:ℤ) + 1) ∨
      (2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * 83300 <= (D:ℤ) + 1))(aj:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (l * q + 2097152 * (42 * q)):=by
  classical
  have ok:=of_decide_eq_true a.hok
  have al : 1 <= c.s:=by omega
  have w : 2 <= c.J + c.s:=by omega
  let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1 * q
  obtain ⟨hT,hbud⟩:=setup_budget a hq f p x y d g aj
  simp only[o,↓reduceIte] at hbud
  have rr:=rr_tight a o q H
  have n:=(tail_debt_uti c ag w (excTwo f).card T H hT).trans_eq (by rw[ud4])
  have ab :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;push_cast;rw[rr];dsimp only[T,H,h] at hbud n ⊢;push_cast at hbud n ⊢;linarith only[hbud,n]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
  choose L Ln Lb Lf using fun i=>exc_tail c f le_rfl (e i) (emem i)
  have m (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have aa :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (∑ j,Fintype.card (ubo.TightTests (c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H))) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)):=by
    have tc:=ugxTight (fun j=>c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H) (fun j=>(m j).2.2.1)
    have gc:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s - 1) q (T - H) (c.J - 4) d.natDegree h
    rw[tc,gc];exact ab
  have ae (i:I) (hi' : i ∈ regular f) : ∃ j,r j = i /\ c.r = c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
  have ah (i:I) (non:c.missDepth f i ≠ 0) :
      (∃ j,r j = i /\ c.r = c.missDepth f i) \/ (∃ j,e j = i /\ c.e = c.missDepth f i):=by
    by_cases hr:i ∈ regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    by_cases he:i ∈ excTwo f
    . obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site c f i he).2.2.symm⟩
    . simp[Cfg.missDepth,hr,he] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d g).1
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uAFu
    (J:=c.J) (JB:=c.J + c.s) (by decide : 1 < wY) al hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.primaryDepth f) (c.missDepth f)
    (fun _=>c.r) (fun _=>c.e) (fun _=>3) ae ah f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d g.1 g.2.1 cd (fun j=>(m j).1) (fun j=>(m j).2.1)
    L (fun _=>2) (fun _=>w) Ln (fun _=>by decide) Lb Lf (fun j=>(exc_site c f (e j) (emem j)).2.1) aa
  exact finish78WithGap a hq f p x y S P Az ad ak W D l v ai ac af Q E proper qcap ec sc wt ordQ capQ

lemma ugZ78 {c:Cfg}(p:Cert c)(j:c.isTight = true)(o:c.excStep = 2)
    {u₀ u₁:I -> K} {q:ℕ}(hq:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(m:ResidualWindow f)(r : ∀ i,f.k i <= 3)(hi:f.WF <= 5671510)(_n3 : (three f).card <= 96471)(d:K[X][X])(y:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(l : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(x : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(W D a:ℕ)(g:CapWitness)(v:uhe.allowance c.b c.pDeg W D q (c.pSeed1 * q) (a * q) g = true)(h : 2 * ((c.b:ℤ) * 1476660 + c.t * (count f.k 3:ℤ) + c.e * (exceptionalCount f:ℤ)) - 1 +
      c.s * ((f.WF:ℤ) - 1048574) <= W)(n : 2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * ((f.WF:ℤ) - 5242874 +
      4 * ((count f.k 0:ℤ) + count f.k 1) - 2 * (count f.k 3:ℤ) - 235680) <= (D:ℤ) + 1)(w:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (a * q + 2097152 * (42 * q)) :=
  ugZ78WithGap p j o hq f m r hi _n3 d y S P Az l x W D a g v h (.inl (sharpGapOfCoarse78 c f D n)) w


lemma ugZ78P {c:Cfg}(p:Cert c)(j:c.isTight = true)(o:c.excStep = 2)
    {u₀ u₁:I -> K} {q:ℕ}(hq:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(m:ResidualWindow f)(r : ∀ i,f.k i <= 3)(hi:f.WF <= 5671510)(_n3 : (three f).card <= 96471)(d:K[X][X])(y:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(l : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(x : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(W D a:ℕ)(g:CapWitness)(v:uhe.allowance c.b c.pDeg W D q (c.pSeed1 * q) (a * q) g = true)(h : 2 * ((c.b:ℤ) * 1476660 + c.t * (count f.k 3:ℤ) + c.e * (exceptionalCount f:ℤ)) - 1 +
      c.s * ((f.WF:ℤ) - 1048574) <= W)(n : 2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * ((f.WF:ℤ) - 5242874 +
      4 * (count f.k 0:ℤ) + 2 * (count f.k 1:ℤ) - 2 * (count f.k 3:ℤ) - 235680) <= (D:ℤ) + 1)(w:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (a * q + 2097152 * (42 * q)) :=
  ugZ78WithGap p j o hq f m r hi _n3 d y S P Az l x W D a g v h (.inl n) w


lemma ugZ78G {c:Cfg}(p:Cert c)(j:c.isTight = true)(o:c.excStep = 2)
    {u₀ u₁:I -> K} {q:ℕ}(hq:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(m:ResidualWindow f)(r : ∀ i,f.k i <= 3)(hi:f.WF <= 5671510)(_n3 : (three f).card <= 96471)(d:K[X][X])(y:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(l : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(x : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(W D a:ℕ)(g:CapWitness)(v:uhe.allowance c.b c.pDeg W D q (c.pSeed1 * q) (a * q) g = true)(h : 2 * ((c.b:ℤ) * 1476660 + c.t * (count f.k 3:ℤ) + c.e * (exceptionalCount f:ℤ)) - 1 +
      c.s * ((f.WF:ℤ) - 1048574) <= W)(n : 2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * 83300 <= (D:ℤ) + 1)(w:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (a * q + 2097152 * (42 * q)) :=
  ugZ78WithGap p j o hq f m r hi _n3 d y S P Az l x W D a g v h (.inr n) w

