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
open udH (Eqd)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem SMj {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv regularPrimary:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (lY:∀j,yN (F.coeff 1) (x (KG j))=0)
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H AWH)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(BAr (A3Q d) (source q T u)).natDegree<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*regularPrimary r+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u)):=by
 classical
 let U:=AJh w W s q T J d.natDegree (AND d)->K
 let V:=Aux K AJg orders s 1 q T H
 let C:=ud7 B s JB T H AWH db->K
 let bx:=x ∘ KG
 let byv:=y ∘ KG
 let bf (r:B):=localized (bx r) (byv r) fc
 let At7:(U×V)→ₗ[K](Ajn K w W s q T×V):=
  ((BJn d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let BAt:=(BJn d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let CWS:=(ABd AJg orders x y fc).comp
  (At7.comp (LinearMap.fst K (U×V) C))
 let Boy:((U×V)×C)→ₗ[K]((r:R)->ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)->K):=
  LinearMap.pi (fun i=>
   (ubo.Dtj F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H)).comp BAt)
 let zread (i:B):C→ₗ[K] ut0 K s JB T H (db i) (AWH i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] EsU K s JB T H (AWH i):=
  (ug8.urh (bf i) (a i) (L i) (A4t (bx i) (byv i))).comp
   (BAt.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BDt:((U×V)×C)→ₗ[K](ud2 B s JB T H AWH->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=CWS.prod (Boy.prod BDt)
 have bz (uvz:(U×V)×C) (h:BDt uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0<w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.Sharp.FW3 (by omega) _ _ (hy (KG r)) fc F heq height AY6 slope (lY r) j
 have unique:∀ u,rows u=0 ->out u=0 ->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:ABd AJg orders x y fc (BJn d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:BJn d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=D0n AJg orders x y fc hw0 hs hH hy hfc ord ATb
   (BJn d w W s q T J u,v) p uu
  have ez:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:BAt ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (BAt ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (B5D _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.FW4 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (A6n i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K AJg s q T ×
    (((r:R)->ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)->K)×(ud2 B s JB T H AWH->K)))+
    Module.finrank K (AJh w (W-AAE w F) (s-1) q (T-UT q F)
     (J-4) d.natDegree (AND d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using AN3
 obtain ⟨co,inj⟩:=FWx dn dp w W s q T J hw F ADE.ne_zero slope inv Kw
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=FWt rows out _ co inj unique sz
 let U':=BJn d w W s q T J u
 have hp:ABd AJg orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=FWy dn dp w W s q T J hw F ADE Ai0 slope inv u notBad
 have Bbg:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ Bbg,?_,?_,?_⟩
 .exact uyy AJg orders x y fc hw0 hs hH hy hfc (U',v) hp
 .have er:Boy ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.Dtj F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.GBp F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 .have eb:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   .exact (GBc hw (bx i) (byv i) (hy (KG i)) U' j).mono le_rfl h le_rfl
   .exact (HDN dn dp hw (bx i) (byv i) (hy (KG i)) u j).mono le_rfl h le_rfl
  exact ug8.GBQ (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem SMn {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (lY:∀j,yN (F.coeff 1) (x (KG j))=0)
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ARz (AJg (reg r)) s (AJv r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H AWH)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(BAr (A3Q d) (source q T u)).natDegree<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*AJg (reg r)+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u)):=
 SMj hw hs hH hJB x y hy orders AJg reg KG AJv
  (fun r=>AJg (reg r)) AWH fc F heq height ADE slope inv Ai0 d dn dp
  Kw AY6 ord ATb a L db hd A6n ha hL lY AN3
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
private theorem K2 (n:ℕ) (h:n<=5):
  Bounds ((X:AEG K)^n) 0 5 0:=by
 have o:ukd.BQl (Ahq:AHu (Polynomial K)) 0 1 0:=
  ukd.Cck
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:AEG K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem G2n {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (AZg:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (Ai0:Irreducible (AZy F))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (hy:∀ i,(y i).natDegree<=q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (L:E->AEG K) (db:E->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (er5:∀ i,er i<=5) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (lY:∀j,yN (F.coeff 1) (x (ex j))=0)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.ARz (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ud2 E s JB T H be)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H be db)):
  ∃ (Q':Nd (Polynomial K)) (AkO:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z∉AkO,∀ (P:K[X]) (AGy:Finset I),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈AGy then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,Bkh,ABd,rtests,etests⟩:=SMn hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv Ai0 d dn dp Kw AY6 ord ATb (fun i=>(X:AEG K)^er i) L db hd A6n
  (fun i=>K2 (er i) (er5 i)) hL lY AN3
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  udR.FW0 (R:=K[X][X]) (F:=FractionRing K[X][X])
   (A3Q d) F (source q T u) s J slope gs Kw.le Bkh
 exact urR hw hs x y reg ex AZg depth k m b br be er cover Ya
  fc F heq height irr slope inv A5d hwf Uu ord AsU AsA u v proper bound ABd rtests L BTn etests
end
end ProximityPrize.SubmissionBinaryLower.uda
end ProofsThinGraded69
namespace ProximityPrize.SubmissionBinaryLower.UgZAFuCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz udC ueF ueS ucb udR ucF uby uda ubY udo
open udH (udb AEF)
open udj (regular three)
open ucg (count)
open ubx (A Tg)
open udD (VJ)
open ucu (VF)
open UgZCore UgZUtiCore
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ugZ {c:SG} (cert:Cert c) (Bo9:c.DEl=true) (A96:c.C6T=2)
    {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (Wv:ANY f)
    (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (_n3:(three f).card<=96471)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I)
    (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
    (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
    (pass:c.udx q ((f.WF:ℤ) -5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
    AFe Kc Kl q S P Az (c.CHX*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true cert.RI
  have hs1:1<=c.s:=by omega
  have DSv:2<=c.J+c.s:=by omega
  let H:=UT q f.F;let h:=AND d;let T:=c.aux1*q
  obtain ⟨hT,Bsu⟩:=GSG cert hq f Wv US hi d red pass
  simp only [Bo9,↓reduceIte] at Bsu
  have rr:=HUv cert Bo9 q H
  have td:=(Iai c A96 DSv (AH6 f).card T H hT).trans_eq (by rw [ud4])
  have Bco:
      (∑ i,Fintype.card (sS (c.lH f i) c.s q T))+
       (regular f).card*Fintype.card (ubo.ARz (c.b+c.r) c.s c.r c.J q (T+c.s*H))+
       Fintype.card (ud2 (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e))+
       Fintype.card (AJh wY (c.weight f -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h)<
      Fintype.card (AJh wY (c.weight f) c.s q T c.J d.natDegree h)+
       (∑ i,Fintype.card (sS (c.lH f i -f.k i) (c.s -1) q (T -H)))+
       Fintype.card (ud7 (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;push_cast;rw [rr];dsimp only [T,H,h] at Bsu td ⊢;push_cast at Bsu td ⊢;linarith only [Bsu,td]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  obtain ⟨e,emem,eonto⟩:=uex (AH6 f)
  choose L Ln Lb Lf using fun i=>EWg c f le_rfl (e i) (emem i)
  have facts (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have Bcn:
      (∑ i,Fintype.card (sS (c.lH f i) c.s q T))+
       (∑ j,Fintype.card (ubo.ARz (c.lH f (r j)) c.s c.r c.J q (T+c.s*H)))+
       Fintype.card (ud2 (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e))+
       Fintype.card (AJh wY (c.weight f -AAE wY f.F) (c.s -1) q (T -UT q f.F) (c.J -4) d.natDegree h)<
      Fintype.card (AJh wY (c.weight f) c.s q T c.J d.natDegree h)+
       (∑ i,Fintype.card (sS (c.lH f i -f.k i) (c.s -1) q (T -H)))+
       Fintype.card (ud7 (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
    have tc:=HU0 (fun j=>c.lH f (r j)) c.s c.r c.J q (T+c.s*H) (fun j=>(facts j).2.2.1)
    have gc:=ugk (congrArg (c.weight f -·) f.fw) wY (c.s -1) q (T -H) (c.J -4) d.natDegree h
    rw [tc,gc];exact Bco
  have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\ c.r=c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
  have Ya (i:I) (non:c.AOV f i ≠ 0):
      (∃ j,r j=i/\ c.r=c.AOV f i) \/(∃ j,e j=i/\ c.e=c.AOV f i):=by
    by_cases hr:i∈regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    by_cases he:i∈AH6 f
    . obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 c f i he).2.2.symm⟩
    . simp [SG.AOV,hr,he] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
  obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=G2n
    (J:=c.J) (JB:=c.J+c.s) (by decide:1<wY) hs1 hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) c.r f.k (c.lH f) (c.AOV f)
    (fun _=>c.r) (fun _=>c.e) (fun _=>3) cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
    d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
    L (fun _=>2) (fun _=>DSv) Ln (fun _=>by decide) Lb Lf (fun j=>(BK2 c f (e j) (emem j)).2.1) Bcn
  exact GSv cert hq f Wv US hi S P Az native O1 Q E proper AjB ec sc wt A0b BRB
end ProximityPrize.SubmissionBinaryLower.UgZAFuCore

section ProofsPlainPayer49
namespace ProximityPrize.SubmissionBinaryLower.uAYW
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem u8s:PU 1048575 2800 10855 2801=![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 AGC (by decide+kernel)
private theorem Jt6:PU 1048575 2800 10855 10855=![26479428,161320989556,0,169157121389415100,1246456749288998459300,0,0,0]:=AGB u8s (by decide+kernel)
private theorem Jt7:PU 1048575 2800 10855 10856=![26482228,161351383556,0,169188991774046500,1246802702314172306300,0,0,0]:=AG9 Jt6 (by decide+kernel)
theorem ufc:PU 1048575 2800 10855 13656=![30402228,207563609756,3660626200,217645969544377700,1819844243317355035400,47041047306237553100,44861888747200,5125791346200]:=AI6 Jt7 (by decide+kernel)
private theorem u6V:PU 1048575 2799 10851 2800=![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 AGC (by decide+kernel)
private theorem Jtd:PU 1048575 2799 10851 10852=![26462974,161174847750,0,169003880779491624,1244980122376691159550,0,0,0]:=AGB u6V (by decide+kernel)
private theorem Jte:PU 1048575 2799 10851 13650=![30380174,207337091150,3656706200,217408447843151424,1817191498263069252450,46973418678605603100,44797392990000,5118474013800]:=AI6 Jtd (by decide+kernel)
theorem ufa:PU 1048575 2799 10851 13651=![30380174,207337091150,3656706200,217408447843151424,1817191498263069252450,46973418678605603100,44797392990000,5118474013800]:=AG9 Jte (by decide+kernel)
theorem RTp:Qc 3600 2800=25846188000/\Sv 3600 2800=89680099325700:=
 ubt.O3 (by decide+kernel)
theorem RTo:Qc 3600 2799=25839385800/\Sv 3600 2799=89645330500500:=
 ubt.O3 (by decide+kernel)
theorem RTq:Qc 3601 2800=25862435801/\Sv 3601 2800=89752712370700:=
 ubt.O3 (by decide+kernel)
theorem MqF:Qc 3599 2799=25823148000/\Sv 3599 2799=89572783698300:=
 ubt.O3 (by decide+kernel)
theorem RTk:Qc 4880 2800=51228127840/\Sv 4880 2800=219550410151940:=
 ubt.O3 (by decide+kernel)
theorem RTj:Qc 4878 2799=51167250519/\Sv 4878 2799=219202693355142:=
 ubt.O3 (by decide+kernel)
theorem RT3:Qc 4500 2800=42735093450/\Sv 4500 2800=172707249905400:=
 ubt.O3 (by decide+kernel)
theorem RT2:Qc 4497 2799=42659706447/\Sv 4497 2799=172302908269708:=
 ubt.O3 (by decide+kernel)
end
section
private def SI:UgZCore.SG:=
  ⟨3600,2800,1280,900,1,10855,22055,23749930803,232962023,648408960,648526560,5936200000000000000,true,128606506880,3,
   ⟨true,832,10857015823,140,150,427935,9152260201,20007178872,0,0⟩,⟨true,832,10857015823,140,150,427935,9152260201,35439321519,0,0⟩,
   30402228,207563609756,3660626200,217645969544377700,1819844243317355035400,47041047306237553100,44861888747200,5125791346200,
   30380174,207337091150,3656706200,217408447843151424,1817191498263069252450,46973418678605603100,44797392990000,5118474013800,
   25846188000,89680099325700,25839385800,89645330500500,25823148000,89572783698300,25862435801,89752712370700,25823148000,89572783698300,51228127840,219550410151940,51167250519,219202693355142,42735093450,172707249905400,42659706447,172302908269708⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RTp,RTo,MqF,RTq,MqF,RTk,RTj,RT3,RT2⟩
private theorem _aw:SI.checkAW 14318291625 2800 14313048750 2799 16000661119 (-2560) (-760) (-2558)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-5501792529025378445076) 19698569569347194 42107425887252316 21050101089383116 (-21094118982888136) 1141502296306 (-2541716914893800)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-5502675661933126373290) 19698568445280756 42107795031960242 21050471435688242 (-21092971222319688) 1511266200564 (-2541852213023200)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-5503203489509170789490) 19698433147151356 42108166334360242 21050842738088242 (-21092860991919688) 1882278520564 (-2541581471724400)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-11003585049565969328674) 39397139108314214 84214851709564630 42100202146301830 (-42188237933243868) 2283004590908 (-5083433825867600)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-11005351315381465185102) 39397136860181338 84215589998980482 42100942838912082 (-42185942412106972) 3022532399424 (-5083704422126400)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-11006406970533554017502) 39396866263922538 84216332603780482 42101685443712082 (-42185721951306972) 3764557039424 (-5083162939528800)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (row:279377*1000000<=1000000*t+2137647*n₀+1068663*LG-1070781*Lc-129025*MW+104*E):
  udx q t n₀ LG Lc E MW:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.AVy _aw;linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk]
 . apply UgZCore.AVz _aw;linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKD];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKG];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKE];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKH];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKF];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKI];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
theorem ugZ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ ASK rfl rfl hq f Wv US hi n3 d red S P Az native O1 pass
end
end ProximityPrize.SubmissionBinaryLower.uAYW
end ProofsPlainPayer49
