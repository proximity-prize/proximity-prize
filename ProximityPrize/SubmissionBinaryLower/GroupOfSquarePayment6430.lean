import ProximityPrize.SubmissionBinaryLower.LowRidge74
import ProximityPrize.SubmissionBinaryLower.FlatSquare69
import ProximityPrize.SubmissionBinaryLower.SharpThin69
import ProximityPrize.SubmissionBinaryLower.TopBand70
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossExtra65
import ProximityPrize.SubmissionBinaryLower.CrossEighth64
import ProximityPrize.SubmissionBinaryLower.CrossResidue64
import ProximityPrize.SubmissionBinaryLower.CrossLo63
import ProximityPrize.SubmissionBinaryLower.CrossMu63
import ProximityPrize.SubmissionBinaryLower.CrossPb63
import ProximityPrize.SubmissionBinaryLower.CrossNq63
import ProximityPrize.SubmissionBinaryLower.CrossNr63
import ProximityPrize.SubmissionBinaryLower.TightPolar51
import ProximityPrize.SubmissionBinaryLower.SquarePlaces6430
import ProximityPrize.SubmissionBinaryLower.SquarePure64
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.EvenPayer61
import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.BetaKOne42
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK ubw uf8 udH
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => Wa (Polynomial K)
private theorem N6 {f:P} {h:B} {w W s q T H b M N J D:ℕ}
 (hw:0<w)
 (hs:f.natDegree=1) (hi:ADM f=0) (Kw:∀i,(f.coeff i).natDegree<=5)
 (hc:(f.coeff 1).natDegree=4) (ht:UT q f<=H)
 (hwf:AAE w f<=D+5*w) (gate:Gate f h H)
 (lm:W+(J-4)*D<2*M) (ln:T+(J-4)*H<N)
 (u:Bmd w W s q T->K) (ut:totalDegree (source q T u)<=J)
 (eu:Flz f h w W s q T H b M N J u=0):
 B1n f (source q T u) h b:=by
 constructor;intro z hl p hr
 rcases gate.top with e|e
 .simp[e,BG3]
 have hf:DQt f:=⟨hi,hs.le,e,fun i j hj=>coeff_eq_zero_of_natDegree_lt ((Kw i).trans_lt hj),hc.le⟩
 have hg:Cap (source q T u) (J-4+4):=by
  intro r y hy
  exact (upw.mp ut) r y (by omega)
 have UZ:batch h s b M N H (reduce f (J-4) (source q T u))=0:=by
  unfold Flz filterMap at eu
  rw[dif_pos hf] at eu
  exact eu
 obtain ⟨inv,sl,fw,fm⟩:=unI hw u
 exact LG5 z p (LIf hf (HW4 hwf ht) (HW4 fw fm) gate.ht gate.all sl hg inv lm ln UZ) hl hr
end
end ProximityPrize.SubmissionBinaryLower.uiU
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
theorem O5T {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv regularPrimary:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5) (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (lY:∀j,yN (F.coeff 1) (x (KG j))=0)
  {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:uiU.Gate F hE H)
  (Egh:AAE w F<=Dw+5*w) (lm:W+(JB-4)*Dw<2*Mx) (ln:T+(JB-4)*H<Nz)
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H AWH)+
    Module.finrank K (uiU.Batch hE s bd Mx Nz H)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   uiU.B1n F (source q T u) hE bd/\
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
 let GZp:=(uiU.Flz F hE w W s q T H bd Mx Nz JB).comp BAt
 let rows:=CWS.prod (Boy.prod (BDt.prod GZp))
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
  have ez:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2.1) eq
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
    (((r:R)->ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)->K)×((ud2 B s JB T H AWH->K)×uiU.Batch hE s bd Mx Nz H)))+
    Module.finrank K (AJh w (W-AAE w F) (s-1) q (T-UT q F)
     (J-4) d.natDegree (AND d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id,Module.finrank_pi,Module.finrank_pi_fintype,Finset.card_univ,nsmul_eq_mul] using AN3
 obtain ⟨co,inj⟩:=FWx dn dp w W s q T J hw F ADE.ne_zero slope inv Kw
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=FWt rows out _ co inj unique sz
 let U':=BJn d w W s q T J u
 have hp:ABd AJg orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=FWy dn dp w W s q T J hw F ADE Ai0 slope inv u notBad
 have Bbg:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 have N7:udH.totalDegree (source q T U')<=JB:=by
  rcases hJB with Inh | jBound
  .let restricted:=udH.restrict w W s q T JB U'
   have enlarge:udH.extend w W s q T JB restricted=U':=by
    funext i
    change (if h:uck.ABY i.1.val<=JB then U' i else 0)=U' i
    rw [dif_pos ((unw.u7P w W s hw i.1).trans Inh)]
   simpa only [enlarge] using udH.u5o hw0 restricted
  .change udH.totalDegree (source q T (BJn d w W s q T J u))<=JB
   rw [r]
   apply udH.upw.mpr
   intro k j ZU
   change ((∑ g:DPo w W s q T J d.natDegree (AND d),
     BAs d d.derivative ^ ucF.MG J g.val.val*CWQ d w W s q T J u g).coeff k).coeff j=0
   simp only [finsetSum_coeff]
   apply Finset.sum_eq_zero
   intro g _
   apply GSz d w W s q T J hw0 u g
   have h:=g.property.2.1
   unfold ucF.MG at h
   omega
 have UZ:GZp ((u,v),z)=0:=congrArg (fun p=>p.2.2.2) zero
 have KX:=uiU.N6 (b:=bd) (M:=Mx) (N:=Nz) (w:=w) (W:=W) (s:=s)
  (q:=q) (T:=T) hw0 slope inv AY6 Uu height Egh gate lm ln U' N7 UZ
 refine ⟨U',v,KX,r.symm ▸ proper,r.symm ▸ Bbg,?_,?_,?_⟩
 .exact uyy AJg orders x y fc hw0 hs hH hy hfc (U',v) hp
 .have er:Boy ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.Dtj F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.GBp F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 .have eb:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2.1) zero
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
theorem O5U {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5) (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (lY:∀j,yN (F.coeff 1) (x (KG j))=0)
  {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:uiU.Gate F hE H)
  (Egh:AAE w F<=Dw+5*w) (lm:W+(JB-4)*Dw<2*Mx) (ln:T+(JB-4)*H<Nz)
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ARz (AJg (reg r)) s (AJv r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H AWH)+
    Module.finrank K (uiU.Batch hE s bd Mx Nz H)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   uiU.B1n F (source q T u) hE bd/\
   resultant F (source q T u) 1 s≠0/\(BAr (A3Q d) (source q T u)).natDegree<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*AJg (reg r)+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u)):=
 O5T hw hs hH hJB x y hy orders AJg reg KG AJv
  (fun r=>AJg (reg r)) AWH fc F heq height ADE slope inv Ai0 d dn dp
  Kw AY6 Uu ord ATb a L db hd A6n ha hL lY gate Egh lm ln AN3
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
private theorem P5 (n:ℕ) (h:n<=5):
  Bounds ((X:AEG K)^n) 0 5 0:=by
 have o:ukd.BQl (Ahq:AHu (Polynomial K)) 0 1 0:=
  ukd.Cck
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:AEG K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem GZT {w W WF s q T H J JB:ℕ}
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
  {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:uiU.Gate F hE H)
  (Egh:AAE w F<=Dw+5*w) (lm:W+(JB-4)*Dw<2*Mx) (ln:T+(JB-4)*H<Nz)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.ARz (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ud2 E s JB T H be)+
    Module.finrank K (uiU.Batch hE s bd Mx Nz H)+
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
   ∀ z∉AkO,uiU.Clear x F hE z->∀ (P:K[X]) (AGy:Finset I),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (x i)=(y i).eval z) ->
    W<2*bd*hE.natDegree+(∑ i,if i∈AGy then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,KX,proper,Bkh,ABd,rtests,etests⟩:=O5U hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv Ai0 d dn dp Kw AY6 Uu ord ATb (fun i=>(X:AEG K)^er i) L db hd A6n
  (fun i=>P5 (er i) (er5 i)) hL lY gate Egh lm ln AN3
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  udR.FW0 (R:=K[X][X]) (F:=FractionRing K[X][X])
   (A3Q d) F (source q T u) s J slope gs Kw.le Bkh
 have regular (r:R):∀ l<br r,∀ j,ALw (m (reg r)) (k (reg r)) s<=2*l+j ->
   j<=J+4*s ->((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0:=by
  intro l hl j low high
  apply rtests r l hl j _ high
  simpa only [ALw,AsU r,show (2:ℕ)≠0 by decide,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using low
 exact M7R hw hs x y reg ex AZg depth k m b br be er cover Ya
  fc F heq height irr slope inv A5d hwf Uu ord (fun r=>Or.inl (AsU r)) AsA
  u v KX proper bound ABd regular L BTn etests
end
end ProximityPrize.SubmissionBinaryLower.uda
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem Eao {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  (de:ℕ) (K5:de<=428676) (mix:2702*(oX f).card+600*de<=270000000)
  (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (wt:Vi Q wY+2*1293*(regular f).card<=weight f+600*de+2820*(f.WF-(wY-1))):
  Vi Q wY<=30223410708:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 have up:f.WF-1048574<=4622976:=Nat.sub_le_sub_right hi 1048574
 have top:Vi Q wY+2*1293*(regular f).card<=
   2*(5552*1476660+1293*(regular f).card+2694*(three f).card+1351*(oX f).card)+
   600*de+2820*4622976:=
  wt.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 2820 up))
 linarith only[top,mix,n3]
theorem Ean {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {Az:Finset I} (de:ℕ) (K5:de<=428676) (mix:2702*(oX f).card+600*de<=270000000)
  (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az)
  (wt:Vi Q wY+2*1293*(regular f).card<=weight f+600*de+2820*(f.WF-(wY-1)))
  (A0b:∀ i,ALw (lH f i) (f.k i) 2820<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 2586 else 0))
  (BbC:VJ f.WF f.k Az<82995):
  (Vi Q wY:ℤ) -
   (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(5552:ℤ)*((Az.card:ℤ)-(A:ℤ))<=504043080:=by
 classical
 have site (i:I):
   (11104:ℤ)+(if i∈three f then (5388:ℤ) else 0)+(if i∈oX f then (2702:ℤ) else 0)+2820*(2*(f.k i:ℤ)-1)<=
    YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
  have h:=BfO (f.k i) (if i∈regular f then 1293 else 0) (if i∈three f then 2694 else 0)
   (if i∈oX f then 1351 else 0)
   (YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) (US i)
   (by simpa only [lH,mul_ite,mul_zero] using A0b i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have A0e:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ACC,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A0e
 simp only[nsmul_eq_mul] at A0e
 have cg:VJ f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) -∑ i∈Az,ucU.charge (f.k i):=
  (CWV f.WF f.k Az).symm
 have B6E:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (US i)]
 rw[B6E] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(Vi Q wY:ℤ)+2586*((regular f).card:ℤ)<=
   2*(5552*1476660+1293*((regular f).card:ℤ)+2694*((three f).card:ℤ)+1351*((oX f).card:ℤ))-1+600*(de:ℤ)+2820*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have AGG:1<=2*(5552*1476660+1293*(regular f).card+2694*(three f).card+1351*(oX f).card):=
   (fun r t e=>(by lia:1<=2*(5552*1476660+1293*r+2694*t+1351*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5552*1476660+1293*((regular f).card:ℤ)+2694*((three f).card:ℤ)+1351*((oX f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [AGG]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82994:=by omega
 have hEC:2702*((oX f).card:ℤ)+600*(de:ℤ)<=270000000:=by exact_mod_cast mix
 have Bx5:(0:ℤ)<=((Az ∩ oX f).card:ℤ):=by positivity
 change _-_+2*(5552:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(504043080:ℕ)
 push_cast at A0e hG ⊢;linarith only[wI,A0e,hG,hEC,Bx5]
def DO3 (q:ℕ):AQc:=
 ⟨true,1836,10806120471,179,82,428003,18889103304,(if q=1 then 29693126623 else 49942807816),0,0⟩
theorem EXJ (q:ℕ) (hq:q=1\/q=2):
 uhe.A1e 5552 27783 30223410708 504043080 q (314192007*q)
   (5936200000000000000*q) (DO3 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.u1U
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def Bxr (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=314073567*q
 (W+1)*((T+1)*46549532-q*449726663972-h*3739615630) -
  (T+1)*471572071051235100+q*5696263094940615633040+h*70242635883645069815 -
  MW*((T+1)*3739615630-q*66988669186720-h*5273792444830)
def Bxq (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=314073567*q
 (W-WF+2)*((T-H+1)*46521750-q*449341950750-h*3735639430) -
  (T-H+1)*471168670446903000+q*5689947675951385365750+h*70150322454190932215 -
  MW*((T-H+1)*3735639430-q*66900632145340-h*5266317189770)
def CGz (q H:ℕ) (n₀ LG Lc ABk E N:ℤ):ℤ:=
 let T:ℕ:=314073567*q
 n₀*tW q T H 5552 0+
 LG*tW q T H 5552 1+
 (E-N)*tW q T H 5552 2+
 N*tW q T H 6903 2+
 ABk*tW q T H 6845 2+
 Lc*tW q T H 8246 3+
 ABk*((AEF 6845 2820 1293 16503)*((T:ℤ)+2820*H+1)-217437528175*q)+
 N*(5635021*((T:ℤ)+1)+134178826054*H)
def Bjk (q:ℕ) (de:ℤ):ℤ:=3420*5*(300*de*(314893567*q+1)+15500000000*(600*42*q))
def AyF (q H h:ℕ) (t n₀ LG Lc E MW N de:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E N+600*de
 Bxr q h W MW-Bxq q H h W (t+5242874) MW -
  2*CGz q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E N -2*Bjk q de
def Cjf (q:ℕ) (t n₀ LG Lc E MW N de:ℤ):Prop:=
 1048575*19323+2820*MW<=AA7 n₀ LG Lc E N+600*de/\
 1048575*19318+2819*MW<=AA7 n₀ LG Lc E N+600*de-(t+5242874)/\
 0<AyF q (5*q) 0 t n₀ LG Lc E MW N de/\
 0<AyF q (42*q) 0 t n₀ LG Lc E MW N de/\
 0<AyF q (42*q) (37*q) t n₀ LG Lc E MW N de
attribute [local irreducible] Qc Sv in
theorem EVs (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N de:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW) (ht:0<=t)
  (ec:E+3*Lc<=289412) (small:0<=N) (nt:N<=80000) (dn:0<=de)
  (vK:0<=(801762586:ℤ)-t-2820*MW+2702*N-2576*n₀-2576*LG+10540*Lc)
  (row:291915297844<=1000000*t+2349900*n₀+1174830*LG-1187820*Lc-85480*MW+155800*N+137100*de):
  Cjf q t n₀ LG Lc E MW N de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7;linarith only[dn,vK,ec,ht,he,hv,hz,nt]
 .unfold AA7;linarith only[dn,vK,ec,hz,he,hv,ht,nt]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[AyF,Bjk,AA7,Bxr,Bxq,CGz,tW,AEF,
    DKG.1,DKG.2,DKE.1,DKE.2,DKF.1,DKF.2,DKD.1,DKD.2,DKK.1,DKK.2,DKJ.1,DKJ.2,DKI.1,DKI.2,DKH.1,DKH.2,DKM.1,DKM.2,DKL.1,DKL.2]<;>
   linarith only[dn,small,nt,row,Sf,TI,hv,he,hz,ht,vK,ec]
theorem Eas (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
  (t n₀ LG Lc E MW N de:ℤ) (pass:Cjf q t n₀ LG Lc E MW N de):
  0<AyF q H h t n₀ LG Lc E MW N de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0<AyF q (5*q) 0 t n₀ LG Lc E MW N de:=c0
 have p1:0<AyF q (42*q) 0 t n₀ LG Lc E MW N de:=c1
 have p2:0<AyF q (42*q) (37*q) t n₀ LG Lc E MW N de:=c2
 have eq:37*(q:ℤ)*AyF q H h t n₀ LG Lc E MW N de=
   (42*(q:ℤ)-H)*AyF q (5*q) 0 t n₀ LG Lc E MW N de+
   ((H:ℤ)-5*q-h)*AyF q (42*q) 0 t n₀ LG Lc E MW N de+
   (h:ℤ)*AyF q (42*q) (37*q) t n₀ LG Lc E MW N de:=by
  unfold AyF Bjk Bxr Bxq CGz tW;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end ProximityPrize.SubmissionBinaryLower.u1U
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem EW1 {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=314073567*q:=by
 rcases hq with rfl | rfl<;>omega
theorem Eav {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(16503+2820)+h*2820<=314073567*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eau {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(16503+2820-5)+h*2819<=314073567*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eaq {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=10890):
  q*(2820+2*pd)<=314073567*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Ear {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=10890):
  q*(2819+2*(pd-k))<=314073567*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eat {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=314073567*q+2820*H):d<=314192007*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem K4 (r t m d:ℕ)
 (hx:2702*m+600*d<=270000000) (hy:t<=96471) (hz:r<=2097152):
 2*(5552*1476660+1293*r+2694*t+1351*m)-1+600*d+(19323-4)*428676<2*15500000000:=by lia
theorem Eap {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (BBB:(oX f).card<=80000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (UT q f.F))
  (deg:hE.natDegree<=428676) (mix:2702*(oX f).card+600*hE.natDegree<=270000000)
  (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:Cjf q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree (oX f).card hE.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=UT q f.F
 let h:=AND d
 let T:=314073567*q
 have height:H<=42*q:=Wv.height
 have hT:H<=T:=EW1 hq height
 have AYG:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
 obtain ⟨part,h3⟩:=ugn f US
 have A1n:(weight f:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f) (oX f).card:=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+600*hE.natDegree
 have weq:(W:ℤ)=(weight f:ℤ)+600*hE.natDegree:=by unfold W;push_cast;rfl
 have BXQ:1048575*(16503+2820)+2820*d.natDegree<=W:=by
  have:=pass.1;rw[<-A1n,<-weq] at this;exact_mod_cast this
 have BSF:f.WF<=W:=by
  apply le_trans (b:=weight f) _ (Nat.le_add_right _ _)
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have Bfk:1048575*(16503+2820-5)+2819*d.natDegree<=W-f.WF:=by
  have:=pass.2.1;rw[<-A1n,<-weq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub BSF];linarith only[this]
 have sr:q*(16503+2820)+h*2820<=T+1:=Eav hq height AYG
 have cr:q*(16503+2820-5)+h*2819<=T-H+1:=Eau hq height AYG
 have A15:AhM 1048575 (W) 2820 q T 16503 d.natDegree h 1<=
   2*(Fintype.card (AJh wY (W) 2820 q T 16503 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W) 2820 q T 16503 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using BXQ) sr).1
 have ByK:2*(Fintype.card (AJh wY (W-f.WF) 2819 q (T-H) 16499 d.natDegree h):ℤ)<=
   AhM 1048575 (W-f.WF) 2819 q (T-H) 16499 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W-f.WF) 2819 q (T-H) 16499 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using Bfk) cr).2
 have se:AhM 1048575 (W) 2820 q T 16503 d.natDegree h 1=Bxr q h (W) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[Bxr,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:AhM 1048575 (W-f.WF) 2819 q (T-H) 16499 d.natDegree h 2=Bxq q H h (W) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub BSF,Nat.cast_sub hT]
  dsimp only[Bxq,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=Eas q H h hq hlo height AYG _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(VF f:ℤ):=
  CiO part
 have BXD (i:I):tW q T H (lH f i) (f.k i)=
   (Fintype.card (sS (lH f i) 2820 q T):ℤ) -
    Fintype.card (sS (lH f i-f.k i) 2819 q (T-H)):=by
  have hd:=B09 f i
  have r1:q*(2820+2*lH f i)<=T+1:=Eaq hq hd
  have r2:q*(2819+2*(lH f i-f.k i))<=T-H+1:=Ear hq height hd
  have a:=udb (lH f i) 2820 q T r1
  have b:=udb (lH f i-f.k i) 2819 q (T-H) r2
  unfold tW;zify [hT] at a b;linarith only[a,b]
 have budget:AhM 1048575 (W-f.WF) 2819 q (T-H) 16499 d.natDegree h 2+
   2*Bjk q hE.natDegree+
   2*((∑ i,tW q T H (lH f i) (f.k i))+
    ((regular f).card:ℤ)*((AEF 6845 2820 1293 16503)*((T:ℤ)+2820*H+1)-217437528175*q)+
    ((oX f).card:ℤ)*(5635021*((T:ℤ)+1)+134178826054*H))<
   AhM 1048575 (W) 2820 q T 16503 d.natDegree h 1:=by
  rw[se,ce,ugm f T H US]
  unfold AyF CGz at pos;rw[<-A1n,<-weq,<-hnr] at pos
  have Bx6:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[Bx6] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[BXD] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.ARz 6845 2820 1293 16503 q (T+2820*H)):ℤ)=
   (AEF 6845 2820 1293 16503:ℤ)*((T:ℤ)+2820*H+1)-217437528175*q:=by
  have hc:q*(16503+4*2820)<=T+2820*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 6845 2820 1293 16503 q (T+2820*H) (by decide) (by decide) hc
  have tm:ubo.usd 6845 2820 1293 16503=1304625169050:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.ARz 6845 2820 1293 16503 q (T+2820*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [AEF] at ct ⊢
  linarith only[ct]
 have td:=Bcj f T H hT
 have nr:Module.finrank K (uiU.Batch hE 2820 300 15500000000 (314893567*q+1) H)<=
   3420*5*(300*hE.natDegree*(314893567*q+1)+15500000000*(600*(42*q))):=by
  exact (uiU.Epn gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 600 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 2820 300 15500000000 (314893567*q+1) H):ℤ)<=Bjk q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold Bjk;push_cast at p;linarith only[p]
 have Bco:
   (∑ i,Fintype.card (sS (lH f i) 2820 q T))+
    (regular f).card*Fintype.card (ubo.ARz 6845 2820 1293 16503 q (T+2820*H))+
    Fintype.card (ud2 ↥(oX f) 2820 19323 T H (fun _=>1351))+
    Module.finrank K (uiU.Batch hE 2820 300 15500000000 (314893567*q+1) H)+
    Fintype.card (AJh wY (W-f.WF) 2819 q (T-H) 16499 d.natDegree h)<
   Fintype.card (AJh wY (W) 2820 q T 16503 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 2819 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 2820 19323 T H (fun _=>1351) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[A15,ByK,budget,td,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(oX f)->I:=Subtype.val
 have emem (i:↥(oX f)):e i∈oX f:=i.property
 have eonto (i:I) (hi:i∈oX f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have B6c (i:↥(oX f)):∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 1 H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
       (Polynomial.X:AEG K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using B6c
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have Bcn:
   (∑ i,Fintype.card (sS (lH f i) 2820 q T))+
    (∑ j,Fintype.card (ubo.ARz (lH f (r j)) 2820 1293 16503 q (T+2820*H)))+
    Fintype.card (ud2 ↥(oX f) 2820 19323 T H (fun _=>1351))+
    Module.finrank K (uiU.Batch hE 2820 300 15500000000 (314893567*q+1) H)+
    Fintype.card (AJh wY (W-AAE wY f.F) 2819 q (T-UT q f.F) 16499 d.natDegree h)<
   Fintype.card (AJh wY (W) 2820 q T 16503 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 2819 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 2820 19323 T H (fun _=>1351) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.ARz (lH f (r j)) 2820 1293 16503 q (T+2820*H)))=
    (regular f).card*Fintype.card (ubo.ARz 6845 2820 1293 16503 q (T+2820*H)):=by
   exact ugx (fun j=>lH f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (AJh wY (W-AAE wY f.F) 2819 q (T-UT q f.F) 16499 d.natDegree h)=
    Fintype.card (AJh wY (W-f.WF) 2819 q (T-H) 16499 d.natDegree h):=
   ugk (congrArg (W -·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact Bco
 have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\(1293:ℕ)=1293:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:AOV f i≠0):
   (∃ j,r j=i/\1293=AOV f i)\/(∃ j,e j=i/\1351=AOV f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈oX f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 f i he).2.2.symm⟩
  .simp[AOV,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 have CJh:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 have lm:W+(19323-4)*428676<2*15500000000:=by
  exact K4 _ _ _ _ mix n3 CJh
 have ln:T+(19323-4)*H<314893567*q+1:=by
  unfold T;clear * - height;omega
 have DFl:AAE wY f.F<=428676+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=GZT
  (J:=16503) (JB:=19323) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) 1293 f.k (lH f) (AOV f)
  (fun _=>1293) (fun _=>1351) er cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>1) (fun _=>by decide) Ln er5 Lb Lf (fun j=>(BK2 f (e j) (emem j)).2.1) gate DFl lm ln Bcn
 have ByS:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 rw[Fintype.card_fin] at ec
 have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=314192007*q:=fun j a=>
  Eat hq height (sc j a)
 have Bc0:(oX f).card<=80000/\ (three f).card<=96471:=⟨BBB,n3⟩
 have qw:Vi Q wY<=30223410708:=Eao hE.natDegree deg mix hi n3 wt
 have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<-dz.ARs];apply dz.BO1 i;rw[dz.orders];exact B89 f hi'
 have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  exact BRB z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root SP
   (by have t:=ugs f (Az z) many (ACC z hzS);unfold W;rw[Nat.add_comm (weight f)];exact Nat.add_lt_add_left t _)
 have AsM (z:K) (hz:z∈S \ E):
   (Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(5552:ℤ)*((Az z).card-(A:ℤ))<=504043080:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact Ean hE.natDegree deg mix US (ACC z hzS) wt A0b (O1 z hzS)
 let cost:=5936200000000000000*q
 have AOE:AaN Kc Kl q (S \ E) P Az cost:=
  AaN.lineOrder Q 5552 27783 (314192007*q) 30223410708 504043080
   (DO3 q) (EXJ q hq) proper AjB upper qw roots AsM
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
end ProximityPrize.SubmissionBinaryLower.u1U
end
section
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U.C216
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem FXV:PU 1048575 2850 16277 2851=![4065526,7724499400,0,8099713096105300,17315161671199105075,0,0,0]:=
 AGC (by decide+kernel)
private theorem FXT:PU 1048575 2850 16277 16277=![42336339,373727422882,0,391881174059900950,4290417498781629558250,0,0,0]:=AGB FXV (by decide+kernel)
private theorem FXU:PU 1048575 2850 16277 16278=![42339189,373773812332,0,391929816873374875,4291209257856544635475,0,0,0]:=AG9 FXT (by decide+kernel)
theorem ufc:PU 1048575 2850 16277 19128=![46400439,443738996232,3860217650,465293551864941900,5557004651603807100225,71653879289525998825,68334537386700,5501774697650]:=AI6 FXU (by decide+kernel)
private theorem FXP:PU 1048575 2849 16273 2850=![4062675,7716374050,0,8091193061291725,17290879571980416325,0,0,0]:=
 AGC (by decide+kernel)
private theorem FXN:PU 1048575 2849 16273 16274=![42314363,373459892218,0,391600648144334013,4286544138090155419093,0,0,0]:=AGB FXP (by decide+kernel)
private theorem FXO:PU 1048575 2849 16273 19122=![46372763,443358391818,3856156400,464894459654149613,5550814631001789616093,71560298212404938200,68245291420800,5494058323600]:=AI6 FXN (by decide+kernel)
theorem ufa:PU 1048575 2849 16273 19123=![46372763,443358391818,3856156400,464894459654149613,5550814631001789616093,71560298212404938200,68245291420800,5494058323600]:=AG9 FXO (by decide+kernel)
theorem DKG:Qc 5362 2850=64044258978/\Sv 5362 2850=295730076798072:=
 ubt.O3 (by decide+kernel)
theorem DKE:Qc 5361 2849=64000226234/\Sv 5361 2849=295459606292585:=
 ubt.O3 (by decide+kernel)
theorem DKF:Qc 5362 2849=64026724447/\Sv 5362 2849=295623431994128:=
 ubt.O3 (by decide+kernel)
theorem DKD:Qc 5360 2849=63973733720/\Sv 5360 2849=295295841695720:=
 ubt.O3 (by decide+kernel)
theorem DKK:Qc 6741 2850=106020711461/\Sv 6741 2850=584881330292735:=
 ubt.O3 (by decide+kernel)
theorem DKJ:Qc 6739 2849=105921707095/\Sv 6739 2849=584155452835715:=
 ubt.O3 (by decide+kernel)
theorem DKI:Qc 6741 2850=106020711461/\Sv 6741 2850=584881330292735:=
 ubt.O3 (by decide+kernel)
theorem DKH:Qc 6739 2849=105921707095/\Sv 6739 2849=584155452835715:=
 ubt.O3 (by decide+kernel)
theorem DKM:Qc 6719 2850=105265937540/\Sv 6719 2850=579200509793205:=
 ubt.O3 (by decide+kernel)
theorem DKL:Qc 6716 2849=105133197014/\Sv 6716 2849=578222906193640:=
 ubt.O3 (by decide+kernel)
def AA7 (n₀ LG Lc E N:ℤ):ℤ:=
 21619647055-2758*(n₀+LG)+-44*Lc-2758*E+2758*N
def tW (q T H m k:ℕ):ℤ:=
 (Qc m 2850:ℤ)*(T+1)-q*(Sv m 2850) -
  ((Qc (m-k) 2849:ℤ)*((T:ℤ)-H+1)-q*(Sv (m-k) 2849))
theorem Bcj {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(oX f) 2850 19127 T H (fun _=>1379)):ℤ) -
   Fintype.card (ud7 ↥(oX f) 2850 19127 T H (fun _=>1379) (fun _=>1))<=
   ((oX f).card:ℤ)*(5831791*((T:ℤ)+1)+138281483802*H):=by
 exact u82 2850 19127 (by decide) (oX f) T H ht 1379 _ _ (by norm_num) (by norm_num)
noncomputable def weight {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 2*(5362*A+1379*(regular f).card+1357*(three f).card+1379*(oX f).card)-1
noncomputable def lH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 5362+(if i∈regular f then 1379 else 0)+(if i∈three f then 1357 else 0)+(if i∈oX f then 1379 else 0)
noncomputable def AOV {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 (if i∈regular f then 1379 else 0)+(if i∈oX f then 1379 else 0)
theorem uf1 (nr n₀ LG Lc E N:ℕ) (part:n₀+LG+Lc+nr+E=2097152):
  ((2*(5362*1476660+1379*nr+1357*Lc+1379*N)-1:ℕ):ℤ)=
   AA7 n₀ LG Lc E N:=by
 have po:1<=2*(5362*1476660+1379*nr+1357*Lc+1379*N):=by omega
 zify [po];unfold AA7;omega
theorem ugs {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (Az:Finset I) (many:A<=Az.card) (ACC:three f ⊆ Az):
  weight f<∑ i:I,if i∈Az then 2*lH f i else 2*AOV f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*lH f i else 2*AOV f i)=
    (if i∈Az then 2*5362 else 0)+
    (if i∈regular f then 2*1379 else 0)+
    (if i∈three f then 2*1357 else 0)+
    (if i∈oX f then 2*1379 else 0):=by
  by_cases hA:i∈Az
  .by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈oX f<;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,lH]
  .have nt:i ∉ three f:=fun ht=>hA (ACC ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈oX f<;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,AOV]
 have ACa (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,ACa]
 unfold weight;have hA:A=1476660:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476660<=a)=>
  (by omega:2*(5362*1476660+1379*r+1357*t+1379*e)-1<
   a*(2*5362)+r*(2*1379)+t*(2*1357)+e*(2*1379)))
  Az.card (regular f).card (three f).card (oX f).card many
theorem BfO (k r t e l:ℕ) (hk:k<=3)
  (eq:ALw (5362+r+t+e) k 2850<=l+2*r):
  (2*5362:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2850*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[ALw] at eq<;>omega
theorem ugm {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
  (∑ i:I,tW q T H (lH f i) (f.k i))=
   (count f.k 0:ℤ)*tW q T H 5362 0+
   (count f.k 1:ℤ)*tW q T H 5362 1+
   ((VF f:ℤ)-(oX f).card)*tW q T H 5362 2+
   ((oX f).card:ℤ)*tW q T H 6741 2+
   ((regular f).card:ℤ)*tW q T H 6741 2+
   (count f.k 3:ℤ)*tW q T H 6719 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=AH6 f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   tW q T H (lH f i) (f.k i)=
   (if i∈s0 then tW q T H 5362 0 else 0)+
   (if i∈s1 then tW q T H 5362 1 else 0)+
   (if i∈s2e then tW q T H 5362 2 else 0)+
   (if i∈oX f then tW q T H 6741 2 -tW q T H 5362 2 else 0)+
   (if i∈s2r then tW q T H 6741 2 else 0)+
   (if i∈s3 then tW q T H 6719 3 else 0):=by
  intro i;have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ AH6 f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉AH6 f):i∉oX f:=fun hi=>ne (uoc f hi)
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,lH]
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,lH]
  .have nt:=notthree (by decide)
   by_cases hex:yY f i
   .have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈AH6 f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈oX f<;>simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,lH,hx]<;>ring
   .have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ AH6 f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,lH]
  .have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,lH]
 simp only[AoV,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];unfold count;ring
theorem ueH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈regular f):f.k i=2/\
  yN (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\lH f i=6741/\AOV f i=1379:=by
 have AQS:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (AQS.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ oX f:=fun he=>AQS.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine ⟨AQS.1,AQS.2,?_,?_⟩
 .simp[lH,h,nt,ne]
 .simp[AOV,h,ne]
theorem BK2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈oX f):f.k i=2/\yY f i/\AOV f i=1379:=by
 have AQS:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 AQS.2
 exact ⟨AQS.1,AQS.2,by simp[AOV,nr,h]⟩
theorem B09 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
  lH f i<=9477:=by
 unfold lH;split_ifs<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5671550):
  wf<=2*(5362*1476660+1379*r+1357*t+1379*e)-1:=by omega
end ProximityPrize.SubmissionBinaryLower.u1U.C216
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U.C216.Lo
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem Eao {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  (de:ℕ) (K5:de<=428676) (mix:2758*(oX f).card+0*de<=19000000)
  (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (wt:Vi Q wY+2*1379*(regular f).card<=weight f+0*de+2850*(f.WF-(wY-1))):
  Vi Q wY<=29292005734:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 have up:f.WF-1048574<=4622976:=Nat.sub_le_sub_right hi 1048574
 have top:Vi Q wY+2*1379*(regular f).card<=
   2*(5362*1476660+1379*(regular f).card+1357*(three f).card+1379*(oX f).card)+
   0*de+2850*4622976:=
  wt.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 2850 up))
 linarith only[top,mix,n3]
theorem Ean {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {Az:Finset I} (de:ℕ) (K5:de<=428676) (mix:2758*(oX f).card+0*de<=19000000)
  (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az)
  (wt:Vi Q wY+2*1379*(regular f).card<=weight f+0*de+2850*(f.WF-(wY-1)))
  (A0b:∀ i,ALw (lH f i) (f.k i) 2850<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 2758 else 0))
  (BbC:VJ f.WF f.k Az<82995):
  (Vi Q wY:ℤ) -
   (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(5362:ℤ)*((Az.card:ℤ)-(A:ℤ))<=255532900:=by
 classical
 have site (i:I):
   (10724:ℤ)+(if i∈three f then (2714:ℤ) else 0)+(if i∈oX f then (2758:ℤ) else 0)+2850*(2*(f.k i:ℤ)-1)<=
    YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
  have h:=BfO (f.k i) (if i∈regular f then 1379 else 0) (if i∈three f then 1357 else 0)
   (if i∈oX f then 1379 else 0)
   (YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) (US i)
   (by simpa only [lH,mul_ite,mul_zero] using A0b i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have A0e:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ACC,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A0e
 simp only[nsmul_eq_mul] at A0e
 have cg:VJ f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) -∑ i∈Az,ucU.charge (f.k i):=
  (CWV f.WF f.k Az).symm
 have B6E:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (US i)]
 rw[B6E] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(Vi Q wY:ℤ)+2758*((regular f).card:ℤ)<=
   2*(5362*1476660+1379*((regular f).card:ℤ)+1357*((three f).card:ℤ)+1379*((oX f).card:ℤ))-1+0*(de:ℤ)+2850*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have AGG:1<=2*(5362*1476660+1379*(regular f).card+1357*(three f).card+1379*(oX f).card):=
   (fun r t e=>(by lia:1<=2*(5362*1476660+1379*r+1357*t+1379*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5362*1476660+1379*((regular f).card:ℤ)+1357*((three f).card:ℤ)+1379*((oX f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [AGG]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82994:=by omega
 have hEC:2758*((oX f).card:ℤ)+0*(de:ℤ)<=19000000:=by exact_mod_cast mix
 have Bx5:(0:ℤ)<=((Az ∩ oX f).card:ℤ):=by positivity
 change _-_+2*(5362:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(255532900:ℕ)
 push_cast at A0e hG ⊢;linarith only[wI,A0e,hG,hEC,Bx5]
def DO3 (q:ℕ):AQc:=
 ⟨true,933,10836335930,173,139,427946,9586406019,(if q=1 then 20420644797 else 36049191031),0,0⟩
theorem EXJ (q:ℕ) (hq:q=1\/q=2):
 uhe.A1e 5362 27677 29292005734 255532900 q (619135384*q)
   (5936200000000000000*q) (DO3 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.u1U.C216.Lo
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U.C216.Lo
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def Bxr (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=619015684*q
 (W+1)*((T+1)*46400439-q*443738996232-h*3860217650) -
  (T+1)*465293551864941900+q*5557004651603807100225+h*71653879289525998825 -
  MW*((T+1)*3860217650-q*68334537386700-h*5501774697650)
def Bxq (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=619015684*q
 (W-WF+2)*((T-H+1)*46372763-q*443358391818-h*3856156400) -
  (T-H+1)*464894459654149613+q*5550814631001789616093+h*71560298212404938200 -
  MW*((T-H+1)*3856156400-q*68245291420800-h*5494058323600)
def CGz (q H:ℕ) (n₀ LG Lc ABk E N:ℤ):ℤ:=
 let T:ℕ:=619015684*q
 n₀*tW q T H 5362 0+
 LG*tW q T H 5362 1+
 (E-N)*tW q T H 5362 2+
 N*tW q T H 6741 2+
 ABk*tW q T H 6741 2+
 Lc*tW q T H 6719 3+
 ABk*((AEF 6741 2850 1379 16277)*((T:ℤ)+2850*H+1)-233632292628*q)+
 N*(5831791*((T:ℤ)+1)+138281483802*H)
def Bjk (q:ℕ) (de:ℤ):ℤ:=2850*5*(0*de*(619818850*q+1)+15049020251*(0*42*q))
def AyF (q H h:ℕ) (t n₀ LG Lc E MW N de:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E N+0*de
 Bxr q h W MW-Bxq q H h W (t+5242874) MW -
  2*CGz q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E N -2*Bjk q de
def Cjf (q:ℕ) (t n₀ LG Lc E MW N de:ℤ):Prop:=
 1048575*19127+2850*MW<=AA7 n₀ LG Lc E N+0*de/\
 1048575*19122+2849*MW<=AA7 n₀ LG Lc E N+0*de-(t+5242874)/\
 0<AyF q (5*q) 0 t n₀ LG Lc E MW N de/\
 0<AyF q (42*q) 0 t n₀ LG Lc E MW N de/\
 0<AyF q (42*q) (37*q) t n₀ LG Lc E MW N de
attribute [local irreducible] Qc Sv in
theorem EVs (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N de:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW) (ht:0<=t)
  (ec:E+3*Lc<=289412) (small:0<=N) (nt:N<=80000) (dn:0<=de)
  (vK:0<=(765354734:ℤ)-t-2850*MW+2758*N-2758*n₀-2758*LG+8230*Lc)
  (row:291215000000<=1000000*t+2285479*n₀+1142632*LG-1063450*Lc-87573*MW+165863*N+0*de):
  Cjf q t n₀ LG Lc E MW N de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7;linarith only[dn,vK,ec,ht,he,hv,hz,nt]
 .unfold AA7;linarith only[dn,vK,ec,hz,he,hv,ht,nt]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[AyF,Bjk,AA7,Bxr,Bxq,CGz,tW,AEF,
    DKG.1,DKG.2,DKE.1,DKE.2,DKF.1,DKF.2,DKD.1,DKD.2,DKK.1,DKK.2,DKJ.1,DKJ.2,DKI.1,DKI.2,DKH.1,DKH.2,DKM.1,DKM.2,DKL.1,DKL.2]<;>
   linarith only[dn,small,nt,row,Sf,TI,hv,he,hz,ht,vK,ec]
theorem Eas (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
  (t n₀ LG Lc E MW N de:ℤ) (pass:Cjf q t n₀ LG Lc E MW N de):
  0<AyF q H h t n₀ LG Lc E MW N de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0<AyF q (5*q) 0 t n₀ LG Lc E MW N de:=c0
 have p1:0<AyF q (42*q) 0 t n₀ LG Lc E MW N de:=c1
 have p2:0<AyF q (42*q) (37*q) t n₀ LG Lc E MW N de:=c2
 have eq:37*(q:ℤ)*AyF q H h t n₀ LG Lc E MW N de=
   (42*(q:ℤ)-H)*AyF q (5*q) 0 t n₀ LG Lc E MW N de+
   ((H:ℤ)-5*q-h)*AyF q (42*q) 0 t n₀ LG Lc E MW N de+
   (h:ℤ)*AyF q (42*q) (37*q) t n₀ LG Lc E MW N de:=by
  unfold AyF Bjk Bxr Bxq CGz tW;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end ProximityPrize.SubmissionBinaryLower.u1U.C216.Lo
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U.C216.Lo
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem EW1 {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=619015684*q:=by
 rcases hq with rfl | rfl<;>omega
theorem Eav {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(16277+2850)+h*2850<=619015684*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eau {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(16277+2850-5)+h*2849<=619015684*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eaq {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=9477):
  q*(2850+2*pd)<=619015684*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Ear {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=9477):
  q*(2849+2*(pd-k))<=619015684*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eat {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=619015684*q+2850*H):d<=619135384*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem Nn (r t m d:ℕ)
 (hx:2758*m<=19000000) (hy:t<=96471) (hz:r<=2097152):
 2*(5362*1476660+1379*r+1357*t+1379*m)-1+(19127-4)*428676<2*15049020251:=by
 have hm:m<=6889:=by omega
 apply lt_of_le_of_lt (b:=2*(5362*1476660+1379*2097152+1357*96471+1379*6889)-1+(19127-4)*428676)
 ·gcongr
 ·decide+kernel
private theorem K4 (r t m d:ℕ)
 (hx:2758*m+0*d<=19000000) (hy:t<=96471) (hz:r<=2097152):
 2*(5362*1476660+1379*r+1357*t+1379*m)-1+0*d+(19127-4)*428676<2*15049020251:=by
 simp only [Nat.zero_mul,Nat.add_zero] at hx ⊢
 exact Nn r t m d hx hy hz
theorem Eap {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (BBB:(oX f).card<=80000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (UT q f.F))
  (deg:hE.natDegree<=428676) (mix:2758*(oX f).card+0*hE.natDegree<=19000000)
  (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:Cjf q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree (oX f).card hE.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=UT q f.F
 let h:=AND d
 let T:=619015684*q
 have height:H<=42*q:=Wv.height
 have hT:H<=T:=EW1 hq height
 have AYG:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
 obtain ⟨part,h3⟩:=ugn f US
 have A1n:(weight f:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f) (oX f).card:=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+0*hE.natDegree
 have weq:(W:ℤ)=(weight f:ℤ)+0*hE.natDegree:=by unfold W;push_cast;rfl
 have BXQ:1048575*(16277+2850)+2850*d.natDegree<=W:=by
  have:=pass.1;rw[<-A1n,<-weq] at this;exact_mod_cast this
 have BSF:f.WF<=W:=by
  apply le_trans (b:=weight f) _ (Nat.le_add_right _ _)
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have Bfk:1048575*(16277+2850-5)+2849*d.natDegree<=W-f.WF:=by
  have:=pass.2.1;rw[<-A1n,<-weq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub BSF];linarith only[this]
 have sr:q*(16277+2850)+h*2850<=T+1:=Eav hq height AYG
 have cr:q*(16277+2850-5)+h*2849<=T-H+1:=Eau hq height AYG
 have A15:AhM 1048575 (W) 2850 q T 16277 d.natDegree h 1<=
   2*(Fintype.card (AJh wY (W) 2850 q T 16277 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W) 2850 q T 16277 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using BXQ) sr).1
 have ByK:2*(Fintype.card (AJh wY (W-f.WF) 2849 q (T-H) 16273 d.natDegree h):ℤ)<=
   AhM 1048575 (W-f.WF) 2849 q (T-H) 16273 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W-f.WF) 2849 q (T-H) 16273 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using Bfk) cr).2
 have se:AhM 1048575 (W) 2850 q T 16277 d.natDegree h 1=Bxr q h (W) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[Bxr,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:AhM 1048575 (W-f.WF) 2849 q (T-H) 16273 d.natDegree h 2=Bxq q H h (W) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub BSF,Nat.cast_sub hT]
  dsimp only[Bxq,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=Eas q H h hq hlo height AYG _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(VF f:ℤ):=
  CiO part
 have BXD (i:I):tW q T H (lH f i) (f.k i)=
   (Fintype.card (sS (lH f i) 2850 q T):ℤ) -
    Fintype.card (sS (lH f i-f.k i) 2849 q (T-H)):=by
  have hd:=B09 f i
  have r1:q*(2850+2*lH f i)<=T+1:=Eaq hq hd
  have r2:q*(2849+2*(lH f i-f.k i))<=T-H+1:=Ear hq height hd
  have a:=udb (lH f i) 2850 q T r1
  have b:=udb (lH f i-f.k i) 2849 q (T-H) r2
  unfold tW;zify [hT] at a b;linarith only[a,b]
 have budget:AhM 1048575 (W-f.WF) 2849 q (T-H) 16273 d.natDegree h 2+
   2*Bjk q hE.natDegree+
   2*((∑ i,tW q T H (lH f i) (f.k i))+
    ((regular f).card:ℤ)*((AEF 6741 2850 1379 16277)*((T:ℤ)+2850*H+1)-233632292628*q)+
    ((oX f).card:ℤ)*(5831791*((T:ℤ)+1)+138281483802*H))<
   AhM 1048575 (W) 2850 q T 16277 d.natDegree h 1:=by
  rw[se,ce,ugm f T H US]
  unfold AyF CGz at pos;rw[<-A1n,<-weq,<-hnr] at pos
  have Bx6:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[Bx6] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[BXD] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.ARz 6741 2850 1379 16277 q (T+2850*H)):ℤ)=
   (AEF 6741 2850 1379 16277:ℤ)*((T:ℤ)+2850*H+1)-233632292628*q:=by
  have hc:q*(16277+4*2850)<=T+2850*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 6741 2850 1379 16277 q (T+2850*H) (by decide) (by decide) hc
  have tm:ubo.usd 6741 2850 1379 16277=1401793755768:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.ARz 6741 2850 1379 16277 q (T+2850*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [AEF] at ct ⊢
  linarith only[ct]
 have td:=Bcj f T H hT
 have nr:Module.finrank K (uiU.Batch hE 2850 0 15049020251 (619818850*q+1) H)<=
   2850*5*(0*hE.natDegree*(619818850*q+1)+15049020251*(0*(42*q))):=by
  exact (uiU.Epn gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 0 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 2850 0 15049020251 (619818850*q+1) H):ℤ)<=Bjk q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold Bjk;push_cast at p;linarith only[p]
 have Bco:
   (∑ i,Fintype.card (sS (lH f i) 2850 q T))+
    (regular f).card*Fintype.card (ubo.ARz 6741 2850 1379 16277 q (T+2850*H))+
    Fintype.card (ud2 ↥(oX f) 2850 19127 T H (fun _=>1379))+
    Module.finrank K (uiU.Batch hE 2850 0 15049020251 (619818850*q+1) H)+
    Fintype.card (AJh wY (W-f.WF) 2849 q (T-H) 16273 d.natDegree h)<
   Fintype.card (AJh wY (W) 2850 q T 16277 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 2849 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 2850 19127 T H (fun _=>1379) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[A15,ByK,budget,td,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(oX f)->I:=Subtype.val
 have emem (i:↥(oX f)):e i∈oX f:=i.property
 have eonto (i:I) (hi:i∈oX f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have B6c (i:↥(oX f)):∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 1 H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
       (Polynomial.X:AEG K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using B6c
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have Bcn:
   (∑ i,Fintype.card (sS (lH f i) 2850 q T))+
    (∑ j,Fintype.card (ubo.ARz (lH f (r j)) 2850 1379 16277 q (T+2850*H)))+
    Fintype.card (ud2 ↥(oX f) 2850 19127 T H (fun _=>1379))+
    Module.finrank K (uiU.Batch hE 2850 0 15049020251 (619818850*q+1) H)+
    Fintype.card (AJh wY (W-AAE wY f.F) 2849 q (T-UT q f.F) 16273 d.natDegree h)<
   Fintype.card (AJh wY (W) 2850 q T 16277 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 2849 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 2850 19127 T H (fun _=>1379) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.ARz (lH f (r j)) 2850 1379 16277 q (T+2850*H)))=
    (regular f).card*Fintype.card (ubo.ARz 6741 2850 1379 16277 q (T+2850*H)):=by
   exact ugx (fun j=>lH f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (AJh wY (W-AAE wY f.F) 2849 q (T-UT q f.F) 16273 d.natDegree h)=
    Fintype.card (AJh wY (W-f.WF) 2849 q (T-H) 16273 d.natDegree h):=
   ugk (congrArg (W -·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact Bco
 have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\(1379:ℕ)=1379:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:AOV f i≠0):
   (∃ j,r j=i/\1379=AOV f i)\/(∃ j,e j=i/\1379=AOV f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈oX f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 f i he).2.2.symm⟩
  .simp[AOV,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 have CJh:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 have lm:W+(19127-4)*428676<2*15049020251:=by
  exact K4 _ _ _ _ mix n3 CJh
 have ln:T+(19127-4)*H<619818850*q+1:=by
  unfold T;clear * - height;omega
 have DFl:AAE wY f.F<=428676+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=GZT
  (J:=16277) (JB:=19127) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) 1379 f.k (lH f) (AOV f)
  (fun _=>1379) (fun _=>1379) er cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>1) (fun _=>by decide) Ln er5 Lb Lf (fun j=>(BK2 f (e j) (emem j)).2.1) gate DFl lm ln Bcn
 have ByS:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 rw[Fintype.card_fin] at ec
 have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=619135384*q:=fun j a=>
  Eat hq height (sc j a)
 have Bc0:(oX f).card<=80000/\ (three f).card<=96471:=⟨BBB,n3⟩
 have qw:Vi Q wY<=29292005734:=Eao hE.natDegree deg mix hi n3 wt
 have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<-dz.ARs];apply dz.BO1 i;rw[dz.orders];exact B89 f hi'
 have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  exact BRB z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root SP
   (by have t:=ugs f (Az z) many (ACC z hzS);unfold W;rw[Nat.add_comm (weight f)];exact Nat.add_lt_add_left t _)
 have AsM (z:K) (hz:z∈S \ E):
   (Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(5362:ℤ)*((Az z).card-(A:ℤ))<=255532900:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact Ean hE.natDegree deg mix US (ACC z hzS) wt A0b (O1 z hzS)
 let cost:=5936200000000000000*q
 have AOE:AaN Kc Kl q (S \ E) P Az cost:=
  AaN.lineOrder Q 5362 27677 (619135384*q) 29292005734 255532900
   (DO3 q) (EXJ q hq) proper AjB upper qw roots AsM
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
end ProximityPrize.SubmissionBinaryLower.u1U.C216.Lo
end
section
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U.C226
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem FXV:PU 1048575 1266 6951 1267=![803278,677966632,0,710898522166084,675175871427238279,0,0,0]:=
 AGC (by decide+kernel)
private theorem FXT:PU 1048575 1266 6951 6951=![8002064,30254180334,0,31723772249708182,148414471892458941001,0,0,0]:=AGB FXV (by decide+kernel)
private theorem FXU:PU 1048575 1266 6951 6952=![8003330,30262980300,0,31732999673255887,148478611713539038456,0,0,0]:=AG9 FXT (by decide+kernel)
theorem ufc:PU 1048575 1266 6951 8218=![8804708,36171940772,338581994,37928987223820044,194239546519313941844,2692625341803448081,2567890387664,214406947370]:=AI6 FXU (by decide+kernel)
private theorem FXP:PU 1048575 1265 6947 1266=![802011,676362610,0,709216585599445,673046539733873305,0,0,0]:=
 AGC (by decide+kernel)
private theorem FXN:PU 1048575 1265 6947 6948=![7992582,30204443842,0,31671619817204620,148105584949072039960,0,0,0]:=AGB FXP (by decide+kernel)
private theorem FXO:PU 1048575 1265 6947 8212=![8792694,36100602522,337780616,37854183730324500,193740514866559399860,2684658413043553540,2560292524112,213730584760]:=AI6 FXN (by decide+kernel)
theorem ufa:PU 1048575 1265 6947 8213=![8792694,36100602522,337780616,37854183730324500,193740514866559399860,2684658413043553540,2560292524112,213730584760]:=AG9 FXO (by decide+kernel)
theorem DKG:Qc 2306 1266=5226450482/\Sv 2306 1266=10462323784156:=
 ubt.O3 (by decide+kernel)
theorem DKE:Qc 2305 1265=5218213450/\Sv 2305 1265=10440354605685:=
 ubt.O3 (by decide+kernel)
theorem DKF:Qc 2306 1265=5223249191/\Sv 2306 1265=10453808506660:=
 ubt.O3 (by decide+kernel)
theorem DKD:Qc 2304 1265=5213180240/\Sv 2304 1265=10426912372620:=
 ubt.O3 (by decide+kernel)
theorem DKK:Qc 2317 1266=5282047617/\Sv 2317 1266=10611205785523:=
 ubt.O3 (by decide+kernel)
theorem DKJ:Qc 2315 1265=5268684755/\Sv 2315 1265=10575419506615:=
 ubt.O3 (by decide+kernel)
theorem DKI:Qc 2903 1266=8686933520/\Sv 2903 1266=20765610469977:=
 ubt.O3 (by decide+kernel)
theorem DKH:Qc 2901 1265=8668286696/\Sv 2901 1265=20706327809665:=
 ubt.O3 (by decide+kernel)
theorem DKM:Qc 2846 1266=8317552772/\Sv 2846 1266=19572541568476:=
 ubt.O3 (by decide+kernel)
theorem DKL:Qc 2843 1265=8293052651/\Sv 2843 1265=19495393988583:=
 ubt.O3 (by decide+kernel)
def AA7 (n₀ LG Lc E N:ℤ):ℤ:=
 9314355407-1194*(n₀+LG)+-114*Lc-1194*E+22*N
def tW (q T H m k:ℕ):ℤ:=
 (Qc m 1266:ℤ)*(T+1)-q*(Sv m 1266) -
  ((Qc (m-k) 1265:ℤ)*((T:ℤ)-H+1)-q*(Sv (m-k) 1265))
theorem Bcj {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(oX f) 1266 8217 T H (fun _=>11)):ℤ) -
   Fintype.card (ud7 ↥(oX f) 1266 8217 T H (fun _=>11) (fun _=>1))<=
   ((oX f).card:ℤ)*(14047*((T:ℤ)+1)+115860976*H):=by
 exact u82 1266 8217 (by decide) (oX f) T H ht 11 _ _ (by norm_num) (by norm_num)
noncomputable def weight {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 2*(2306*A+597*(regular f).card+540*(three f).card+11*(oX f).card)-1
noncomputable def lH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 2306+(if i∈regular f then 597 else 0)+(if i∈three f then 540 else 0)+(if i∈oX f then 11 else 0)
noncomputable def AOV {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 (if i∈regular f then 597 else 0)+(if i∈oX f then 11 else 0)
theorem uf1 (nr n₀ LG Lc E N:ℕ) (part:n₀+LG+Lc+nr+E=2097152):
  ((2*(2306*1476660+597*nr+540*Lc+11*N)-1:ℕ):ℤ)=
   AA7 n₀ LG Lc E N:=by
 have po:1<=2*(2306*1476660+597*nr+540*Lc+11*N):=by omega
 zify [po];unfold AA7;omega
theorem ugs {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (Az:Finset I) (many:A<=Az.card) (ACC:three f ⊆ Az):
  weight f<∑ i:I,if i∈Az then 2*lH f i else 2*AOV f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*lH f i else 2*AOV f i)=
    (if i∈Az then 2*2306 else 0)+
    (if i∈regular f then 2*597 else 0)+
    (if i∈three f then 2*540 else 0)+
    (if i∈oX f then 2*11 else 0):=by
  by_cases hA:i∈Az
  .by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈oX f<;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,lH]
  .have nt:i ∉ three f:=fun ht=>hA (ACC ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈oX f<;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,AOV]
 have ACa (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,ACa]
 unfold weight;have hA:A=1476660:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476660<=a)=>
  (by omega:2*(2306*1476660+597*r+540*t+11*e)-1<
   a*(2*2306)+r*(2*597)+t*(2*540)+e*(2*11)))
  Az.card (regular f).card (three f).card (oX f).card many
theorem BfO (k r t e l:ℕ) (hk:k<=3)
  (eq:ALw (2306+r+t+e) k 1266<=l+2*r):
  (2*2306:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1266*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[ALw] at eq<;>omega
theorem ugm {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
  (∑ i:I,tW q T H (lH f i) (f.k i))=
   (count f.k 0:ℤ)*tW q T H 2306 0+
   (count f.k 1:ℤ)*tW q T H 2306 1+
   ((VF f:ℤ)-(oX f).card)*tW q T H 2306 2+
   ((oX f).card:ℤ)*tW q T H 2317 2+
   ((regular f).card:ℤ)*tW q T H 2903 2+
   (count f.k 3:ℤ)*tW q T H 2846 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=AH6 f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   tW q T H (lH f i) (f.k i)=
   (if i∈s0 then tW q T H 2306 0 else 0)+
   (if i∈s1 then tW q T H 2306 1 else 0)+
   (if i∈s2e then tW q T H 2306 2 else 0)+
   (if i∈oX f then tW q T H 2317 2 -tW q T H 2306 2 else 0)+
   (if i∈s2r then tW q T H 2903 2 else 0)+
   (if i∈s3 then tW q T H 2846 3 else 0):=by
  intro i;have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ AH6 f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉AH6 f):i∉oX f:=fun hi=>ne (uoc f hi)
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,lH]
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,lH]
  .have nt:=notthree (by decide)
   by_cases hex:yY f i
   .have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈AH6 f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈oX f<;>simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,lH,hx]<;>ring
   .have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ AH6 f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,lH]
  .have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,lH]
 simp only[AoV,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];unfold count;ring
theorem ueH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈regular f):f.k i=2/\
  yN (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\lH f i=2903/\AOV f i=597:=by
 have AQS:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (AQS.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ oX f:=fun he=>AQS.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine ⟨AQS.1,AQS.2,?_,?_⟩
 .simp[lH,h,nt,ne]
 .simp[AOV,h,ne]
theorem BK2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈oX f):f.k i=2/\yY f i/\AOV f i=11:=by
 have AQS:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 AQS.2
 exact ⟨AQS.1,AQS.2,by simp[AOV,nr,h]⟩
theorem B09 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
  lH f i<=3454:=by
 unfold lH;split_ifs<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5671550):
  wf<=2*(2306*1476660+597*r+540*t+11*e)-1:=by omega
end ProximityPrize.SubmissionBinaryLower.u1U.C226
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U.C226.Lo
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem Eao {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  (de:ℕ) (K5:de<=428676) (mix:22*(oX f).card+250*de<=89600000)
  (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (wt:Vi Q wY+2*597*(regular f).card<=weight f+250*de+1266*(f.WF-(wY-1))):
  Vi Q wY<=12856832216:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 have up:f.WF-1048574<=4622976:=Nat.sub_le_sub_right hi 1048574
 have top:Vi Q wY+2*597*(regular f).card<=
   2*(2306*1476660+597*(regular f).card+540*(three f).card+11*(oX f).card)+
   250*de+1266*4622976:=
  wt.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 1266 up))
 linarith only[top,mix,n3]
theorem Ean {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {Az:Finset I} (de:ℕ) (K5:de<=428676) (mix:22*(oX f).card+250*de<=89600000)
  (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az)
  (wt:Vi Q wY+2*597*(regular f).card<=weight f+250*de+1266*(f.WF-(wY-1)))
  (A0b:∀ i,ALw (lH f i) (f.k i) 1266<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 1194 else 0))
  (BbC:VJ f.WF f.k Az<82995):
  (Vi Q wY:ℤ) -
   (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(2306:ℤ)*((Az.card:ℤ)-(A:ℤ))<=194670404:=by
 classical
 have site (i:I):
   (4612:ℤ)+(if i∈three f then (1080:ℤ) else 0)+(if i∈oX f then (22:ℤ) else 0)+1266*(2*(f.k i:ℤ)-1)<=
    YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
  have h:=BfO (f.k i) (if i∈regular f then 597 else 0) (if i∈three f then 540 else 0)
   (if i∈oX f then 11 else 0)
   (YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) (US i)
   (by simpa only [lH,mul_ite,mul_zero] using A0b i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have A0e:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ACC,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A0e
 simp only[nsmul_eq_mul] at A0e
 have cg:VJ f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) -∑ i∈Az,ucU.charge (f.k i):=
  (CWV f.WF f.k Az).symm
 have B6E:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (US i)]
 rw[B6E] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(Vi Q wY:ℤ)+1194*((regular f).card:ℤ)<=
   2*(2306*1476660+597*((regular f).card:ℤ)+540*((three f).card:ℤ)+11*((oX f).card:ℤ))-1+250*(de:ℤ)+1266*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have AGG:1<=2*(2306*1476660+597*(regular f).card+540*(three f).card+11*(oX f).card):=
   (fun r t e=>(by lia:1<=2*(2306*1476660+597*r+540*t+11*e))) _ _ _
  have hW:(weight f:ℤ)=2*(2306*1476660+597*((regular f).card:ℤ)+540*((three f).card:ℤ)+11*((oX f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [AGG]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82994:=by omega
 have hEC:22*((oX f).card:ℤ)+250*(de:ℤ)<=89600000:=by exact_mod_cast mix
 have Bx5:(0:ℤ)<=((Az ∩ oX f).card:ℤ):=by positivity
 change _-_+2*(2306:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(194670404:ℕ)
 push_cast at A0e hG ⊢;linarith only[wI,A0e,hG,hEC,Bx5]
def DO3 (q:ℕ):AQc:=
 ⟨true,711,11271531254,73,163,427922,7307819164,(if q=1 then 18577253266 else 33501670048),0,0⟩
theorem EXJ (q:ℕ) (hq:q=1\/q=2):
 uhe.A1e 2306 12015 12856832216 194670404 q (812258658*q)
   (5936200000000000000*q) (DO3 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.u1U.C226.Lo
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U.C226.Lo
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def Bxr (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=812205486*q
 (W+1)*((T+1)*8804708-q*36171940772-h*338581994) -
  (T+1)*37928987223820044+q*194239546519313941844+h*2692625341803448081 -
  MW*((T+1)*338581994-q*2567890387664-h*214406947370)
def Bxq (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=812205486*q
 (W-WF+2)*((T-H+1)*8792694-q*36100602522-h*337780616) -
  (T-H+1)*37854183730324500+q*193740514866559399860+h*2684658413043553540 -
  MW*((T-H+1)*337780616-q*2560292524112-h*213730584760)
def CGz (q H:ℕ) (n₀ LG Lc ABk E N:ℤ):ℤ:=
 let T:ℕ:=812205486*q
 n₀*tW q T H 2306 0+
 LG*tW q T H 2306 1+
 (E-N)*tW q T H 2306 2+
 N*tW q T H 2317 2+
 ABk*tW q T H 2903 2+
 Lc*tW q T H 2846 3+
 ABk*((AEF 2903 1266 597 6951)*((T:ℤ)+1266*H+1)-18840836828*q)+
 N*(14047*((T:ℤ)+1)+115860976*H)
def Bjk (q:ℕ) (de:ℤ):ℤ:=1516*5*(125*de*(812550432*q+1)+6514430040*(250*42*q))
def AyF (q H h:ℕ) (t n₀ LG Lc E MW N de:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E N+250*de
 Bxr q h W MW-Bxq q H h W (t+5242874) MW -
  2*CGz q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E N -2*Bjk q de
def Cjf (q:ℕ) (t n₀ LG Lc E MW N de:ℤ):Prop:=
 1048575*8217+1266*MW<=AA7 n₀ LG Lc E N+250*de/\
 1048575*8212+1265*MW<=AA7 n₀ LG Lc E N+250*de-(t+5242874)/\
 0<AyF q (5*q) 0 t n₀ LG Lc E MW N de/\
 0<AyF q (42*q) 0 t n₀ LG Lc E MW N de/\
 0<AyF q (42*q) (37*q) t n₀ LG Lc E MW N de
attribute [local irreducible] Qc Sv in
theorem EVs (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N de:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW) (ht:0<=t)
  (ec:E+3*Lc<=289412) (small:0<=N) (nt:N<=80000) (dn:0<=de)
  (vK:0<=(352656704:ℤ)-t-1266*MW+22*N-1194*n₀-1194*LG+3468*Lc+250*de)
  (row:289542000000<=1000000*t+2290298*n₀+1144856*LG-1078707*Lc-91150*MW+5786*N+125969*de):
  Cjf q t n₀ LG Lc E MW N de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7;linarith only[dn,vK,ec,ht,he,hv,hz,nt]
 .unfold AA7;linarith only[dn,vK,ec,hz,he,hv,ht,nt]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[AyF,Bjk,AA7,Bxr,Bxq,CGz,tW,AEF,
    DKG.1,DKG.2,DKE.1,DKE.2,DKF.1,DKF.2,DKD.1,DKD.2,DKK.1,DKK.2,DKJ.1,DKJ.2,DKI.1,DKI.2,DKH.1,DKH.2,DKM.1,DKM.2,DKL.1,DKL.2]<;>
   linarith only[dn,small,nt,row,Sf,TI,hv,he,hz,ht,vK,ec]
theorem Eas (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
  (t n₀ LG Lc E MW N de:ℤ) (pass:Cjf q t n₀ LG Lc E MW N de):
  0<AyF q H h t n₀ LG Lc E MW N de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0<AyF q (5*q) 0 t n₀ LG Lc E MW N de:=c0
 have p1:0<AyF q (42*q) 0 t n₀ LG Lc E MW N de:=c1
 have p2:0<AyF q (42*q) (37*q) t n₀ LG Lc E MW N de:=c2
 have eq:37*(q:ℤ)*AyF q H h t n₀ LG Lc E MW N de=
   (42*(q:ℤ)-H)*AyF q (5*q) 0 t n₀ LG Lc E MW N de+
   ((H:ℤ)-5*q-h)*AyF q (42*q) 0 t n₀ LG Lc E MW N de+
   (h:ℤ)*AyF q (42*q) (37*q) t n₀ LG Lc E MW N de:=by
  unfold AyF Bjk Bxr Bxq CGz tW;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end ProximityPrize.SubmissionBinaryLower.u1U.C226.Lo
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U.C226.Lo
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem EW1 {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=812205486*q:=by
 rcases hq with rfl | rfl<;>omega
theorem Eav {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(6951+1266)+h*1266<=812205486*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eau {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(6951+1266-5)+h*1265<=812205486*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eaq {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=3454):
  q*(1266+2*pd)<=812205486*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Ear {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=3454):
  q*(1265+2*(pd-k))<=812205486*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eat {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=812205486*q+1266*H):d<=812258658*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem K4 (r t m d:ℕ)
 (hx:22*m+250*d<=89600000) (hy:t<=96471) (hz:r<=2097152):
 2*(2306*1476660+597*r+540*t+11*m)-1+250*d+(8217-4)*428676<2*6514430040:=by lia
theorem Eap {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (BBB:(oX f).card<=80000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (UT q f.F))
  (deg:hE.natDegree<=428676) (mix:22*(oX f).card+250*hE.natDegree<=89600000)
  (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:Cjf q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree (oX f).card hE.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=UT q f.F
 let h:=AND d
 let T:=812205486*q
 have height:H<=42*q:=Wv.height
 have hT:H<=T:=EW1 hq height
 have AYG:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
 obtain ⟨part,h3⟩:=ugn f US
 have A1n:(weight f:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f) (oX f).card:=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+250*hE.natDegree
 have weq:(W:ℤ)=(weight f:ℤ)+250*hE.natDegree:=by unfold W;push_cast;rfl
 have BXQ:1048575*(6951+1266)+1266*d.natDegree<=W:=by
  have:=pass.1;rw[<-A1n,<-weq] at this;exact_mod_cast this
 have BSF:f.WF<=W:=by
  apply le_trans (b:=weight f) _ (Nat.le_add_right _ _)
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have Bfk:1048575*(6951+1266-5)+1265*d.natDegree<=W-f.WF:=by
  have:=pass.2.1;rw[<-A1n,<-weq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub BSF];linarith only[this]
 have sr:q*(6951+1266)+h*1266<=T+1:=Eav hq height AYG
 have cr:q*(6951+1266-5)+h*1265<=T-H+1:=Eau hq height AYG
 have A15:AhM 1048575 (W) 1266 q T 6951 d.natDegree h 1<=
   2*(Fintype.card (AJh wY (W) 1266 q T 6951 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W) 1266 q T 6951 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using BXQ) sr).1
 have ByK:2*(Fintype.card (AJh wY (W-f.WF) 1265 q (T-H) 6947 d.natDegree h):ℤ)<=
   AhM 1048575 (W-f.WF) 1265 q (T-H) 6947 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W-f.WF) 1265 q (T-H) 6947 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using Bfk) cr).2
 have se:AhM 1048575 (W) 1266 q T 6951 d.natDegree h 1=Bxr q h (W) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[Bxr,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:AhM 1048575 (W-f.WF) 1265 q (T-H) 6947 d.natDegree h 2=Bxq q H h (W) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub BSF,Nat.cast_sub hT]
  dsimp only[Bxq,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=Eas q H h hq hlo height AYG _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(VF f:ℤ):=
  CiO part
 have BXD (i:I):tW q T H (lH f i) (f.k i)=
   (Fintype.card (sS (lH f i) 1266 q T):ℤ) -
    Fintype.card (sS (lH f i-f.k i) 1265 q (T-H)):=by
  have hd:=B09 f i
  have r1:q*(1266+2*lH f i)<=T+1:=Eaq hq hd
  have r2:q*(1265+2*(lH f i-f.k i))<=T-H+1:=Ear hq height hd
  have a:=udb (lH f i) 1266 q T r1
  have b:=udb (lH f i-f.k i) 1265 q (T-H) r2
  unfold tW;zify [hT] at a b;linarith only[a,b]
 have budget:AhM 1048575 (W-f.WF) 1265 q (T-H) 6947 d.natDegree h 2+
   2*Bjk q hE.natDegree+
   2*((∑ i,tW q T H (lH f i) (f.k i))+
    ((regular f).card:ℤ)*((AEF 2903 1266 597 6951)*((T:ℤ)+1266*H+1)-18840836828*q)+
    ((oX f).card:ℤ)*(14047*((T:ℤ)+1)+115860976*H))<
   AhM 1048575 (W) 1266 q T 6951 d.natDegree h 1:=by
  rw[se,ce,ugm f T H US]
  unfold AyF CGz at pos;rw[<-A1n,<-weq,<-hnr] at pos
  have Bx6:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[Bx6] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[BXD] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.ARz 2903 1266 597 6951 q (T+1266*H)):ℤ)=
   (AEF 2903 1266 597 6951:ℤ)*((T:ℤ)+1266*H+1)-18840836828*q:=by
  have hc:q*(6951+4*1266)<=T+1266*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 2903 1266 597 6951 q (T+1266*H) (by decide) (by decide) hc
  have tm:ubo.usd 2903 1266 597 6951=113045020968:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.ARz 2903 1266 597 6951 q (T+1266*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [AEF] at ct ⊢
  linarith only[ct]
 have td:=Bcj f T H hT
 have nr:Module.finrank K (uiU.Batch hE 1266 125 6514430040 (812550432*q+1) H)<=
   1516*5*(125*hE.natDegree*(812550432*q+1)+6514430040*(250*(42*q))):=by
  exact (uiU.Epn gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 250 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 1266 125 6514430040 (812550432*q+1) H):ℤ)<=Bjk q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold Bjk;push_cast at p;linarith only[p]
 have Bco:
   (∑ i,Fintype.card (sS (lH f i) 1266 q T))+
    (regular f).card*Fintype.card (ubo.ARz 2903 1266 597 6951 q (T+1266*H))+
    Fintype.card (ud2 ↥(oX f) 1266 8217 T H (fun _=>11))+
    Module.finrank K (uiU.Batch hE 1266 125 6514430040 (812550432*q+1) H)+
    Fintype.card (AJh wY (W-f.WF) 1265 q (T-H) 6947 d.natDegree h)<
   Fintype.card (AJh wY (W) 1266 q T 6951 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 1265 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 1266 8217 T H (fun _=>11) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[A15,ByK,budget,td,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(oX f)->I:=Subtype.val
 have emem (i:↥(oX f)):e i∈oX f:=i.property
 have eonto (i:I) (hi:i∈oX f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have B6c (i:↥(oX f)):∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 1 H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
       (Polynomial.X:AEG K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using B6c
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have Bcn:
   (∑ i,Fintype.card (sS (lH f i) 1266 q T))+
    (∑ j,Fintype.card (ubo.ARz (lH f (r j)) 1266 597 6951 q (T+1266*H)))+
    Fintype.card (ud2 ↥(oX f) 1266 8217 T H (fun _=>11))+
    Module.finrank K (uiU.Batch hE 1266 125 6514430040 (812550432*q+1) H)+
    Fintype.card (AJh wY (W-AAE wY f.F) 1265 q (T-UT q f.F) 6947 d.natDegree h)<
   Fintype.card (AJh wY (W) 1266 q T 6951 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 1265 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 1266 8217 T H (fun _=>11) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.ARz (lH f (r j)) 1266 597 6951 q (T+1266*H)))=
    (regular f).card*Fintype.card (ubo.ARz 2903 1266 597 6951 q (T+1266*H)):=by
   exact ugx (fun j=>lH f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (AJh wY (W-AAE wY f.F) 1265 q (T-UT q f.F) 6947 d.natDegree h)=
    Fintype.card (AJh wY (W-f.WF) 1265 q (T-H) 6947 d.natDegree h):=
   ugk (congrArg (W -·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact Bco
 have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\(597:ℕ)=597:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:AOV f i≠0):
   (∃ j,r j=i/\597=AOV f i)\/(∃ j,e j=i/\11=AOV f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈oX f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 f i he).2.2.symm⟩
  .simp[AOV,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 have CJh:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 have lm:W+(8217-4)*428676<2*6514430040:=by
  exact K4 _ _ _ _ mix n3 CJh
 have ln:T+(8217-4)*H<812550432*q+1:=by
  unfold T;clear * - height;omega
 have DFl:AAE wY f.F<=428676+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=GZT
  (J:=6951) (JB:=8217) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) 597 f.k (lH f) (AOV f)
  (fun _=>597) (fun _=>11) er cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>1) (fun _=>by decide) Ln er5 Lb Lf (fun j=>(BK2 f (e j) (emem j)).2.1) gate DFl lm ln Bcn
 have ByS:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 rw[Fintype.card_fin] at ec
 have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=812258658*q:=fun j a=>
  Eat hq height (sc j a)
 have Bc0:(oX f).card<=80000/\ (three f).card<=96471:=⟨BBB,n3⟩
 have qw:Vi Q wY<=12856832216:=Eao hE.natDegree deg mix hi n3 wt
 have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<-dz.ARs];apply dz.BO1 i;rw[dz.orders];exact B89 f hi'
 have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  exact BRB z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root SP
   (by have t:=ugs f (Az z) many (ACC z hzS);unfold W;rw[Nat.add_comm (weight f)];exact Nat.add_lt_add_left t _)
 have AsM (z:K) (hz:z∈S \ E):
   (Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(2306:ℤ)*((Az z).card-(A:ℤ))<=194670404:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact Ean hE.natDegree deg mix US (ACC z hzS) wt A0b (O1 z hzS)
 let cost:=5936200000000000000*q
 have AOE:AaN Kc Kl q (S \ E) P Az cost:=
  AaN.lineOrder Q 2306 12015 (812258658*q) 12856832216 194670404
   (DO3 q) (EXJ q hq) proper AjB upper qw roots AsM
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
end ProximityPrize.SubmissionBinaryLower.u1U.C226.Lo
end
section
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U.A78
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem FXV:PU 1048575 764 4613 765=![292995,149232120,0,156480995612940,89702730735117855,0,0,0]:=
 AGC (by decide+kernel)
private theorem FXT:PU 1048575 764 4613 4613=![3234791,8058251628,0,8449680003182936,26192252469721319583,0,0,0]:=AGB FXV (by decide+kernel)
private theorem FXU:PU 1048575 764 4613 4614=![3235555,8061775960,0,8453375529318370,26209299931784076625,0,0,0]:=AG9 FXT (by decide+kernel)
theorem ufc:PU 1048575 764 4613 5378=![3527403,9482540538,74469754,9943153598046678,33471710779484501718,390064616656740289,371995002092,28466026890]:=AI6 FXU (by decide+kernel)
private theorem FXP:PU 1048575 763 4609 764=![292230,148647660,0,155868145760670,89234513447983575,0,0,0]:=
 AGC (by decide+kernel)
private theorem FXN:PU 1048575 763 4609 4610=![3228651,8037343638,0,8427756411381033,26107043649951978975,0,0,0]:=AGB FXP (by decide+kernel)
private theorem FXO:PU 1048575 763 4609 5372=![3519735,9453127700,74177906,9912312036127955,33337546457583812610,388185933173270137,370203347984,28317379230]:=AI6 FXN (by decide+kernel)
theorem ufa:PU 1048575 763 4609 5373=![3519735,9453127700,74177906,9912312036127955,33337546457583812610,388185933173270137,370203347984,28317379230]:=AG9 FXO (by decide+kernel)
theorem DKG:Qc 1557 764=1473850407/\Sv 1557 764=1938378116373:=
 ubt.O3 (by decide+kernel)
theorem DKE:Qc 1556 763=1470236610/\Sv 1556 763=1932086782887:=
 ubt.O3 (by decide+kernel)
theorem DKF:Qc 1557 763=1472322683/\Sv 1557 763=1935786525037:=
 ubt.O3 (by decide+kernel)
theorem DKD:Qc 1555 763=1468152064/\Sv 1555 763=1928391792761:=
 ubt.O3 (by decide+kernel)
theorem DKK:Qc 1929 764=2356822725/\Sv 1929 764=3673051714165:=
 ubt.O3 (by decide+kernel)
theorem DKJ:Qc 1927 763=2348975338/\Sv 1927 763=3656838087737:=
 ubt.O3 (by decide+kernel)
theorem DKI:Qc 1908 764=2301342384/\Sv 1908 764=3554862666027:=
 ubt.O3 (by decide+kernel)
theorem DKH:Qc 1906 763=2293623685/\Sv 1906 763=3539049598037:=
 ubt.O3 (by decide+kernel)
theorem DKM:Qc 1921 764=2335607849/\Sv 1921 764=3627722110165:=
 ubt.O3 (by decide+kernel)
theorem DKL:Qc 1918 763=2325170743/\Sv 1918 763=3606041162465:=
 ubt.O3 (by decide+kernel)
def AA7 (n₀ LG Lc E N:ℤ):ℤ:=
 6070519943-702*(n₀+LG)+26*Lc-702*E+744*N
def tW (q T H m k:ℕ):ℤ:=
 (Qc m 764:ℤ)*(T+1)-q*(Sv m 764) -
  ((Qc (m-k) 763:ℤ)*((T:ℤ)-H+1)-q*(Sv (m-k) 763))
theorem Bcj {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(oX f) 764 5377 T H (fun _=>372)):ℤ) -
   Fintype.card (ud7 ↥(oX f) 764 5377 T H (fun _=>372) (fun _=>1))<=
   ((oX f).card:ℤ)*(422592*((T:ℤ)+1)+2794523148*H):=by
 exact u82 764 5377 (by decide) (oX f) T H ht 372 _ _ (by norm_num) (by norm_num)
noncomputable def weight {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 2*(1557*A+351*(regular f).card+364*(three f).card+372*(oX f).card)-1
noncomputable def lH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 1557+(if i∈regular f then 351 else 0)+(if i∈three f then 364 else 0)+(if i∈oX f then 372 else 0)
noncomputable def AOV {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 (if i∈regular f then 351 else 0)+(if i∈oX f then 372 else 0)
theorem uf1 (nr n₀ LG Lc E N:ℕ) (part:n₀+LG+Lc+nr+E=2097152):
  ((2*(1557*1476660+351*nr+364*Lc+372*N)-1:ℕ):ℤ)=
   AA7 n₀ LG Lc E N:=by
 have po:1<=2*(1557*1476660+351*nr+364*Lc+372*N):=by omega
 zify [po];unfold AA7;omega
theorem ugs {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (Az:Finset I) (many:A<=Az.card) (ACC:three f ⊆ Az):
  weight f<∑ i:I,if i∈Az then 2*lH f i else 2*AOV f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*lH f i else 2*AOV f i)=
    (if i∈Az then 2*1557 else 0)+
    (if i∈regular f then 2*351 else 0)+
    (if i∈three f then 2*364 else 0)+
    (if i∈oX f then 2*372 else 0):=by
  by_cases hA:i∈Az
  .by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈oX f<;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,lH]
  .have nt:i ∉ three f:=fun ht=>hA (ACC ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈oX f<;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,AOV]
 have ACa (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,ACa]
 unfold weight;have hA:A=1476660:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476660<=a)=>
  (by omega:2*(1557*1476660+351*r+364*t+372*e)-1<
   a*(2*1557)+r*(2*351)+t*(2*364)+e*(2*372)))
  Az.card (regular f).card (three f).card (oX f).card many
theorem BfO (k r t e l:ℕ) (hk:k<=3)
  (eq:ALw (1557+r+t+e) k 764<=l+2*r):
  (2*1557:ℤ)+2*(t:ℤ)+2*(e:ℤ)+764*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[ALw] at eq<;>omega
theorem ugm {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
  (∑ i:I,tW q T H (lH f i) (f.k i))=
   (count f.k 0:ℤ)*tW q T H 1557 0+
   (count f.k 1:ℤ)*tW q T H 1557 1+
   ((VF f:ℤ)-(oX f).card)*tW q T H 1557 2+
   ((oX f).card:ℤ)*tW q T H 1929 2+
   ((regular f).card:ℤ)*tW q T H 1908 2+
   (count f.k 3:ℤ)*tW q T H 1921 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=AH6 f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   tW q T H (lH f i) (f.k i)=
   (if i∈s0 then tW q T H 1557 0 else 0)+
   (if i∈s1 then tW q T H 1557 1 else 0)+
   (if i∈s2e then tW q T H 1557 2 else 0)+
   (if i∈oX f then tW q T H 1929 2 -tW q T H 1557 2 else 0)+
   (if i∈s2r then tW q T H 1908 2 else 0)+
   (if i∈s3 then tW q T H 1921 3 else 0):=by
  intro i;have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ AH6 f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉AH6 f):i∉oX f:=fun hi=>ne (uoc f hi)
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,lH]
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,lH]
  .have nt:=notthree (by decide)
   by_cases hex:yY f i
   .have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈AH6 f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈oX f<;>simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,lH,hx]<;>ring
   .have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ AH6 f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,lH]
  .have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,lH]
 simp only[AoV,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];unfold count;ring
theorem ueH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈regular f):f.k i=2/\
  yN (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\lH f i=1908/\AOV f i=351:=by
 have AQS:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (AQS.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ oX f:=fun he=>AQS.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine ⟨AQS.1,AQS.2,?_,?_⟩
 .simp[lH,h,nt,ne]
 .simp[AOV,h,ne]
theorem BK2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈oX f):f.k i=2/\yY f i/\AOV f i=372:=by
 have AQS:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 AQS.2
 exact ⟨AQS.1,AQS.2,by simp[AOV,nr,h]⟩
theorem B09 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
  lH f i<=2644:=by
 unfold lH;split_ifs<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5671550):
  wf<=2*(1557*1476660+351*r+364*t+372*e)-1:=by omega
end ProximityPrize.SubmissionBinaryLower.u1U.A78
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U.A78.Lo
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem Eao {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  (de:ℕ) (K5:de<=428676) (mix:744*(oX f).card+338*de<=47000000)
  (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (wt:Vi Q wY+2*351*(regular f).card<=weight f+338*de+764*(f.WF-(wY-1))):
  Vi Q wY<=8247503792:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 have up:f.WF-1048574<=4622976:=Nat.sub_le_sub_right hi 1048574
 have top:Vi Q wY+2*351*(regular f).card<=
   2*(1557*1476660+351*(regular f).card+364*(three f).card+372*(oX f).card)+
   338*de+764*4622976:=
  wt.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 764 up))
 linarith only[top,mix,n3]
theorem Ean {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {Az:Finset I} (de:ℕ) (K5:de<=428676) (mix:744*(oX f).card+338*de<=47000000)
  (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az)
  (wt:Vi Q wY+2*351*(regular f).card<=weight f+338*de+764*(f.WF-(wY-1)))
  (A0b:∀ i,ALw (lH f i) (f.k i) 764<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 702 else 0))
  (BbC:VJ f.WF f.k Az<82995):
  (Vi Q wY:ℤ) -
   (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(1557:ℤ)*((Az.card:ℤ)-(A:ℤ))<=110407416:=by
 classical
 have site (i:I):
   (3114:ℤ)+(if i∈three f then (728:ℤ) else 0)+(if i∈oX f then (744:ℤ) else 0)+764*(2*(f.k i:ℤ)-1)<=
    YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
  have h:=BfO (f.k i) (if i∈regular f then 351 else 0) (if i∈three f then 364 else 0)
   (if i∈oX f then 372 else 0)
   (YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) (US i)
   (by simpa only [lH,mul_ite,mul_zero] using A0b i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have A0e:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ACC,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A0e
 simp only[nsmul_eq_mul] at A0e
 have cg:VJ f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) -∑ i∈Az,ucU.charge (f.k i):=
  (CWV f.WF f.k Az).symm
 have B6E:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (US i)]
 rw[B6E] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(Vi Q wY:ℤ)+702*((regular f).card:ℤ)<=
   2*(1557*1476660+351*((regular f).card:ℤ)+364*((three f).card:ℤ)+372*((oX f).card:ℤ))-1+338*(de:ℤ)+764*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have AGG:1<=2*(1557*1476660+351*(regular f).card+364*(three f).card+372*(oX f).card):=
   (fun r t e=>(by lia:1<=2*(1557*1476660+351*r+364*t+372*e))) _ _ _
  have hW:(weight f:ℤ)=2*(1557*1476660+351*((regular f).card:ℤ)+364*((three f).card:ℤ)+372*((oX f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [AGG]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82994:=by omega
 have hEC:744*((oX f).card:ℤ)+338*(de:ℤ)<=47000000:=by exact_mod_cast mix
 have Bx5:(0:ℤ)<=((Az ∩ oX f).card:ℤ):=by positivity
 change _-_+2*(1557:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(110407416:ℕ)
 push_cast at A0e hG ⊢;linarith only[wI,A0e,hG,hEC,Bx5]
def DO3 (q:ℕ):AQc:=
 ⟨true,404,10349568482,51,277,427808,4153589241,(if q=1 then 14501060571 else 26926390827),0,0⟩
theorem EXJ (q:ℕ) (hq:q=1\/q=2):
 uhe.A1e 1557 7669 8247503792 110407416 q (1429125671*q)
   (5936200000000000000*q) (DO3 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.u1U.A78.Lo
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U.A78.Lo
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def Bxr (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=1429093583*q
 (W+1)*((T+1)*3527403-q*9482540538-h*74469754) -
  (T+1)*9943153598046678+q*33471710779484501718+h*390064616656740289 -
  MW*((T+1)*74469754-q*371995002092-h*28466026890)
def Bxq (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=1429093583*q
 (W-WF+2)*((T-H+1)*3519735-q*9453127700-h*74177906) -
  (T-H+1)*9912312036127955+q*33337546457583812610+h*388185933173270137 -
  MW*((T-H+1)*74177906-q*370203347984-h*28317379230)
def CGz (q H:ℕ) (n₀ LG Lc ABk E N:ℤ):ℤ:=
 let T:ℕ:=1429093583*q
 n₀*tW q T H 1557 0+
 LG*tW q T H 1557 1+
 (E-N)*tW q T H 1557 2+
 N*tW q T H 1929 2+
 ABk*tW q T H 1908 2+
 Lc*tW q T H 1921 3+
 ABk*((AEF 1908 764 351 4613)*((T:ℤ)+764*H+1)-4498303212*q)+
 N*(422592*((T:ℤ)+1)+2794523148*H)
def Bjk (q:ℕ) (de:ℤ):ℤ:=1102*5*(169*de*(1429319249*q+1)+4245513492*(338*42*q))
def AyF (q H h:ℕ) (t n₀ LG Lc E MW N de:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E N+338*de
 Bxr q h W MW-Bxq q H h W (t+5242874) MW -
  2*CGz q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E N -2*Bjk q de
def Cjf (q:ℕ) (t n₀ LG Lc E MW N de:ℤ):Prop:=
 1048575*5377+764*MW<=AA7 n₀ LG Lc E N+338*de/\
 1048575*5372+763*MW<=AA7 n₀ LG Lc E N+338*de-(t+5242874)/\
 0<AyF q (5*q) 0 t n₀ LG Lc E MW N de/\
 0<AyF q (42*q) 0 t n₀ LG Lc E MW N de/\
 0<AyF q (42*q) (37*q) t n₀ LG Lc E MW N de
attribute [local irreducible] Qc Sv in
theorem EVs (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N de:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW) (ht:0<=t)
  (ec:E+3*Lc<=289412) (small:0<=N) (nt:N<=80000) (dn:0<=de)
  (vK:0<=(229164944:ℤ)-t-764*MW+744*N-702*n₀-702*LG+2132*Lc+338*de)
  (row:292412000000<=1000000*t+2369848*n₀+1184490*LG-1106684*Lc-82920*MW+159540*N+207140*de):
  Cjf q t n₀ LG Lc E MW N de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7;linarith only[dn,vK,ec,ht,he,hv,hz,nt]
 .unfold AA7;linarith only[dn,vK,ec,hz,he,hv,ht,nt]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[AyF,Bjk,AA7,Bxr,Bxq,CGz,tW,AEF,
    DKG.1,DKG.2,DKE.1,DKE.2,DKF.1,DKF.2,DKD.1,DKD.2,DKK.1,DKK.2,DKJ.1,DKJ.2,DKI.1,DKI.2,DKH.1,DKH.2,DKM.1,DKM.2,DKL.1,DKL.2]<;>
   linarith only[dn,small,nt,row,Sf,TI,hv,he,hz,ht,vK,ec]
theorem Eas (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
  (t n₀ LG Lc E MW N de:ℤ) (pass:Cjf q t n₀ LG Lc E MW N de):
  0<AyF q H h t n₀ LG Lc E MW N de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0<AyF q (5*q) 0 t n₀ LG Lc E MW N de:=c0
 have p1:0<AyF q (42*q) 0 t n₀ LG Lc E MW N de:=c1
 have p2:0<AyF q (42*q) (37*q) t n₀ LG Lc E MW N de:=c2
 have eq:37*(q:ℤ)*AyF q H h t n₀ LG Lc E MW N de=
   (42*(q:ℤ)-H)*AyF q (5*q) 0 t n₀ LG Lc E MW N de+
   ((H:ℤ)-5*q-h)*AyF q (42*q) 0 t n₀ LG Lc E MW N de+
   (h:ℤ)*AyF q (42*q) (37*q) t n₀ LG Lc E MW N de:=by
  unfold AyF Bjk Bxr Bxq CGz tW;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end ProximityPrize.SubmissionBinaryLower.u1U.A78.Lo
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U.A78.Lo
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem EW1 {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=1429093583*q:=by
 rcases hq with rfl | rfl<;>omega
theorem Eav {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(4613+764)+h*764<=1429093583*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eau {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(4613+764-5)+h*763<=1429093583*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eaq {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=2644):
  q*(764+2*pd)<=1429093583*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Ear {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=2644):
  q*(763+2*(pd-k))<=1429093583*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eat {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=1429093583*q+764*H):d<=1429125671*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem K4 (r t m d:ℕ)
 (hx:744*m+338*d<=47000000) (hy:t<=96471) (hz:r<=2097152):
 2*(1557*1476660+351*r+364*t+372*m)-1+338*d+(5377-4)*428676<2*4245513492:=by lia
theorem Eap {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (BBB:(oX f).card<=80000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (UT q f.F))
  (deg:hE.natDegree<=428676) (mix:744*(oX f).card+338*hE.natDegree<=47000000)
  (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:Cjf q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree (oX f).card hE.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=UT q f.F
 let h:=AND d
 let T:=1429093583*q
 have height:H<=42*q:=Wv.height
 have hT:H<=T:=EW1 hq height
 have AYG:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
 obtain ⟨part,h3⟩:=ugn f US
 have A1n:(weight f:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f) (oX f).card:=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+338*hE.natDegree
 have weq:(W:ℤ)=(weight f:ℤ)+338*hE.natDegree:=by unfold W;push_cast;rfl
 have BXQ:1048575*(4613+764)+764*d.natDegree<=W:=by
  have:=pass.1;rw[<-A1n,<-weq] at this;exact_mod_cast this
 have BSF:f.WF<=W:=by
  apply le_trans (b:=weight f) _ (Nat.le_add_right _ _)
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have Bfk:1048575*(4613+764-5)+763*d.natDegree<=W-f.WF:=by
  have:=pass.2.1;rw[<-A1n,<-weq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub BSF];linarith only[this]
 have sr:q*(4613+764)+h*764<=T+1:=Eav hq height AYG
 have cr:q*(4613+764-5)+h*763<=T-H+1:=Eau hq height AYG
 have A15:AhM 1048575 (W) 764 q T 4613 d.natDegree h 1<=
   2*(Fintype.card (AJh wY (W) 764 q T 4613 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W) 764 q T 4613 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using BXQ) sr).1
 have ByK:2*(Fintype.card (AJh wY (W-f.WF) 763 q (T-H) 4609 d.natDegree h):ℤ)<=
   AhM 1048575 (W-f.WF) 763 q (T-H) 4609 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W-f.WF) 763 q (T-H) 4609 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using Bfk) cr).2
 have se:AhM 1048575 (W) 764 q T 4613 d.natDegree h 1=Bxr q h (W) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[Bxr,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:AhM 1048575 (W-f.WF) 763 q (T-H) 4609 d.natDegree h 2=Bxq q H h (W) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub BSF,Nat.cast_sub hT]
  dsimp only[Bxq,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=Eas q H h hq hlo height AYG _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(VF f:ℤ):=
  CiO part
 have BXD (i:I):tW q T H (lH f i) (f.k i)=
   (Fintype.card (sS (lH f i) 764 q T):ℤ) -
    Fintype.card (sS (lH f i-f.k i) 763 q (T-H)):=by
  have hd:=B09 f i
  have r1:q*(764+2*lH f i)<=T+1:=Eaq hq hd
  have r2:q*(763+2*(lH f i-f.k i))<=T-H+1:=Ear hq height hd
  have a:=udb (lH f i) 764 q T r1
  have b:=udb (lH f i-f.k i) 763 q (T-H) r2
  unfold tW;zify [hT] at a b;linarith only[a,b]
 have budget:AhM 1048575 (W-f.WF) 763 q (T-H) 4609 d.natDegree h 2+
   2*Bjk q hE.natDegree+
   2*((∑ i,tW q T H (lH f i) (f.k i))+
    ((regular f).card:ℤ)*((AEF 1908 764 351 4613)*((T:ℤ)+764*H+1)-4498303212*q)+
    ((oX f).card:ℤ)*(422592*((T:ℤ)+1)+2794523148*H))<
   AhM 1048575 (W) 764 q T 4613 d.natDegree h 1:=by
  rw[se,ce,ugm f T H US]
  unfold AyF CGz at pos;rw[<-A1n,<-weq,<-hnr] at pos
  have Bx6:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[Bx6] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[BXD] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.ARz 1908 764 351 4613 q (T+764*H)):ℤ)=
   (AEF 1908 764 351 4613:ℤ)*((T:ℤ)+764*H+1)-4498303212*q:=by
  have hc:q*(4613+4*764)<=T+764*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 1908 764 351 4613 q (T+764*H) (by decide) (by decide) hc
  have tm:ubo.usd 1908 764 351 4613=26989819272:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.ARz 1908 764 351 4613 q (T+764*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [AEF] at ct ⊢
  linarith only[ct]
 have td:=Bcj f T H hT
 have nr:Module.finrank K (uiU.Batch hE 764 169 4245513492 (1429319249*q+1) H)<=
   1102*5*(169*hE.natDegree*(1429319249*q+1)+4245513492*(338*(42*q))):=by
  exact (uiU.Epn gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 338 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 764 169 4245513492 (1429319249*q+1) H):ℤ)<=Bjk q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold Bjk;push_cast at p;linarith only[p]
 have Bco:
   (∑ i,Fintype.card (sS (lH f i) 764 q T))+
    (regular f).card*Fintype.card (ubo.ARz 1908 764 351 4613 q (T+764*H))+
    Fintype.card (ud2 ↥(oX f) 764 5377 T H (fun _=>372))+
    Module.finrank K (uiU.Batch hE 764 169 4245513492 (1429319249*q+1) H)+
    Fintype.card (AJh wY (W-f.WF) 763 q (T-H) 4609 d.natDegree h)<
   Fintype.card (AJh wY (W) 764 q T 4613 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 763 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 764 5377 T H (fun _=>372) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[A15,ByK,budget,td,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(oX f)->I:=Subtype.val
 have emem (i:↥(oX f)):e i∈oX f:=i.property
 have eonto (i:I) (hi:i∈oX f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have B6c (i:↥(oX f)):∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 1 H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
       (Polynomial.X:AEG K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using B6c
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have Bcn:
   (∑ i,Fintype.card (sS (lH f i) 764 q T))+
    (∑ j,Fintype.card (ubo.ARz (lH f (r j)) 764 351 4613 q (T+764*H)))+
    Fintype.card (ud2 ↥(oX f) 764 5377 T H (fun _=>372))+
    Module.finrank K (uiU.Batch hE 764 169 4245513492 (1429319249*q+1) H)+
    Fintype.card (AJh wY (W-AAE wY f.F) 763 q (T-UT q f.F) 4609 d.natDegree h)<
   Fintype.card (AJh wY (W) 764 q T 4613 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 763 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 764 5377 T H (fun _=>372) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.ARz (lH f (r j)) 764 351 4613 q (T+764*H)))=
    (regular f).card*Fintype.card (ubo.ARz 1908 764 351 4613 q (T+764*H)):=by
   exact ugx (fun j=>lH f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (AJh wY (W-AAE wY f.F) 763 q (T-UT q f.F) 4609 d.natDegree h)=
    Fintype.card (AJh wY (W-f.WF) 763 q (T-H) 4609 d.natDegree h):=
   ugk (congrArg (W -·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact Bco
 have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\(351:ℕ)=351:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:AOV f i≠0):
   (∃ j,r j=i/\351=AOV f i)\/(∃ j,e j=i/\372=AOV f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈oX f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 f i he).2.2.symm⟩
  .simp[AOV,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 have CJh:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 have lm:W+(5377-4)*428676<2*4245513492:=by
  exact K4 _ _ _ _ mix n3 CJh
 have ln:T+(5377-4)*H<1429319249*q+1:=by
  unfold T;clear * - height;omega
 have DFl:AAE wY f.F<=428676+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=GZT
  (J:=4613) (JB:=5377) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) 351 f.k (lH f) (AOV f)
  (fun _=>351) (fun _=>372) er cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>1) (fun _=>by decide) Ln er5 Lb Lf (fun j=>(BK2 f (e j) (emem j)).2.1) gate DFl lm ln Bcn
 have ByS:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 rw[Fintype.card_fin] at ec
 have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=1429125671*q:=fun j a=>
  Eat hq height (sc j a)
 have Bc0:(oX f).card<=80000/\ (three f).card<=96471:=⟨BBB,n3⟩
 have qw:Vi Q wY<=8247503792:=Eao hE.natDegree deg mix hi n3 wt
 have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<-dz.ARs];apply dz.BO1 i;rw[dz.orders];exact B89 f hi'
 have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  exact BRB z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root SP
   (by have t:=ugs f (Az z) many (ACC z hzS);unfold W;rw[Nat.add_comm (weight f)];exact Nat.add_lt_add_left t _)
 have AsM (z:K) (hz:z∈S \ E):
   (Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(1557:ℤ)*((Az z).card-(A:ℤ))<=110407416:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact Ean hE.natDegree deg mix US (ACC z hzS) wt A0b (O1 z hzS)
 let cost:=5936200000000000000*q
 have AOE:AaN Kc Kl q (S \ E) P Az cost:=
  AaN.lineOrder Q 1557 7669 (1429125671*q) 8247503792 110407416
   (DO3 q) (EXJ q hq) proper AjB upper qw roots AsM
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
end ProximityPrize.SubmissionBinaryLower.u1U.A78.Lo
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U.A78.Hi
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem Eao {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  (de:ℕ) (K5:de<=428676) (mix:744*(oX f).card+338*de<=150000000)
  (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (wt:Vi Q wY+2*351*(regular f).card<=weight f+338*de+764*(f.WF-(wY-1))):
  Vi Q wY<=8350503792:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 have up:f.WF-1048574<=4622976:=Nat.sub_le_sub_right hi 1048574
 have top:Vi Q wY+2*351*(regular f).card<=
   2*(1557*1476660+351*(regular f).card+364*(three f).card+372*(oX f).card)+
   338*de+764*4622976:=
  wt.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 764 up))
 linarith only[top,mix,n3]
theorem Ean {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {Az:Finset I} (de:ℕ) (K5:de<=428676) (mix:744*(oX f).card+338*de<=150000000)
  (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az)
  (wt:Vi Q wY+2*351*(regular f).card<=weight f+338*de+764*(f.WF-(wY-1)))
  (A0b:∀ i,ALw (lH f i) (f.k i) 764<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 702 else 0))
  (BbC:VJ f.WF f.k Az<82995):
  (Vi Q wY:ℤ) -
   (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(1557:ℤ)*((Az.card:ℤ)-(A:ℤ))<=213407416:=by
 classical
 have site (i:I):
   (3114:ℤ)+(if i∈three f then (728:ℤ) else 0)+(if i∈oX f then (744:ℤ) else 0)+764*(2*(f.k i:ℤ)-1)<=
    YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
  have h:=BfO (f.k i) (if i∈regular f then 351 else 0) (if i∈three f then 364 else 0)
   (if i∈oX f then 372 else 0)
   (YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) (US i)
   (by simpa only [lH,mul_ite,mul_zero] using A0b i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have A0e:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ACC,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A0e
 simp only[nsmul_eq_mul] at A0e
 have cg:VJ f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) -∑ i∈Az,ucU.charge (f.k i):=
  (CWV f.WF f.k Az).symm
 have B6E:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (US i)]
 rw[B6E] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(Vi Q wY:ℤ)+702*((regular f).card:ℤ)<=
   2*(1557*1476660+351*((regular f).card:ℤ)+364*((three f).card:ℤ)+372*((oX f).card:ℤ))-1+338*(de:ℤ)+764*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have AGG:1<=2*(1557*1476660+351*(regular f).card+364*(three f).card+372*(oX f).card):=
   (fun r t e=>(by lia:1<=2*(1557*1476660+351*r+364*t+372*e))) _ _ _
  have hW:(weight f:ℤ)=2*(1557*1476660+351*((regular f).card:ℤ)+364*((three f).card:ℤ)+372*((oX f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [AGG]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82994:=by omega
 have hEC:744*((oX f).card:ℤ)+338*(de:ℤ)<=150000000:=by exact_mod_cast mix
 have Bx5:(0:ℤ)<=((Az ∩ oX f).card:ℤ):=by positivity
 change _-_+2*(1557:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(213407416:ℕ)
 push_cast at A0e hG ⊢;linarith only[wI,A0e,hG,hEC,Bx5]
def DO3 (q:ℕ):AQc:=
 ⟨true,780,11876031966,45,146,427939,8009111469,(if q=1 then 19883046283 else 35762601334),0,0⟩
theorem EXJ (q:ℕ) (hq:q=1\/q=2):
 uhe.A1e 1557 7669 8350503792 213407416 q (741150478*q)
   (5936200000000000000*q) (DO3 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.u1U.A78.Hi
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U.A78.Hi
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def Bxr (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=741118390*q
 (W+1)*((T+1)*3527403-q*9482540538-h*74469754) -
  (T+1)*9943153598046678+q*33471710779484501718+h*390064616656740289 -
  MW*((T+1)*74469754-q*371995002092-h*28466026890)
def Bxq (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=741118390*q
 (W-WF+2)*((T-H+1)*3519735-q*9453127700-h*74177906) -
  (T-H+1)*9912312036127955+q*33337546457583812610+h*388185933173270137 -
  MW*((T-H+1)*74177906-q*370203347984-h*28317379230)
def CGz (q H:ℕ) (n₀ LG Lc ABk E N:ℤ):ℤ:=
 let T:ℕ:=741118390*q
 n₀*tW q T H 1557 0+
 LG*tW q T H 1557 1+
 (E-N)*tW q T H 1557 2+
 N*tW q T H 1929 2+
 ABk*tW q T H 1908 2+
 Lc*tW q T H 1921 3+
 ABk*((AEF 1908 764 351 4613)*((T:ℤ)+764*H+1)-4498303212*q)+
 N*(422592*((T:ℤ)+1)+2794523148*H)
def Bjk (q:ℕ) (de:ℤ):ℤ:=1102*5*(169*de*(741344056*q+1)+4297013492*(338*42*q))
def AyF (q H h:ℕ) (t n₀ LG Lc E MW N de:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E N+338*de
 Bxr q h W MW-Bxq q H h W (t+5242874) MW -
  2*CGz q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E N -2*Bjk q de
def Cjf (q:ℕ) (t n₀ LG Lc E MW N de:ℤ):Prop:=
 1048575*5377+764*MW<=AA7 n₀ LG Lc E N+338*de/\
 1048575*5372+763*MW<=AA7 n₀ LG Lc E N+338*de-(t+5242874)/\
 0<AyF q (5*q) 0 t n₀ LG Lc E MW N de/\
 0<AyF q (42*q) 0 t n₀ LG Lc E MW N de/\
 0<AyF q (42*q) (37*q) t n₀ LG Lc E MW N de
attribute [local irreducible] Qc Sv in
theorem EVs (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N de:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW) (ht:0<=t)
  (ec:E+3*Lc<=289412) (small:0<=N) (nt:N<=80000) (dn:0<=de)
  (vK:0<=(229164944:ℤ)-t-764*MW+744*N-702*n₀-702*LG+2132*Lc+338*de)
  (hi:47000000<=744*N+338*de)
  (row:263900000000<=1000000*t+2369848*n₀+1184490*LG-1106684*Lc-82920*MW-296500*N):
  Cjf q t n₀ LG Lc E MW N de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7;linarith only[dn,vK,ec,ht,he,hv,hz,nt]
 .unfold AA7;linarith only[dn,vK,ec,hz,he,hv,ht,nt]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[AyF,Bjk,AA7,Bxr,Bxq,CGz,tW,AEF,
    DKG.1,DKG.2,DKE.1,DKE.2,DKF.1,DKF.2,DKD.1,DKD.2,DKK.1,DKK.2,DKJ.1,DKJ.2,DKI.1,DKI.2,DKH.1,DKH.2,DKM.1,DKM.2,DKL.1,DKL.2]<;>
   linarith only[dn,small,nt,row,Sf,TI,hv,he,hz,ht,vK,ec,hi]
theorem Eas (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
  (t n₀ LG Lc E MW N de:ℤ) (pass:Cjf q t n₀ LG Lc E MW N de):
  0<AyF q H h t n₀ LG Lc E MW N de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0<AyF q (5*q) 0 t n₀ LG Lc E MW N de:=c0
 have p1:0<AyF q (42*q) 0 t n₀ LG Lc E MW N de:=c1
 have p2:0<AyF q (42*q) (37*q) t n₀ LG Lc E MW N de:=c2
 have eq:37*(q:ℤ)*AyF q H h t n₀ LG Lc E MW N de=
   (42*(q:ℤ)-H)*AyF q (5*q) 0 t n₀ LG Lc E MW N de+
   ((H:ℤ)-5*q-h)*AyF q (42*q) 0 t n₀ LG Lc E MW N de+
   (h:ℤ)*AyF q (42*q) (37*q) t n₀ LG Lc E MW N de:=by
  unfold AyF Bjk Bxr Bxq CGz tW;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end ProximityPrize.SubmissionBinaryLower.u1U.A78.Hi
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U.A78.Hi
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem EW1 {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=741118390*q:=by
 rcases hq with rfl | rfl<;>omega
theorem Eav {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(4613+764)+h*764<=741118390*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eau {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(4613+764-5)+h*763<=741118390*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eaq {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=2644):
  q*(764+2*pd)<=741118390*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Ear {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=2644):
  q*(763+2*(pd-k))<=741118390*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem Eat {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=741118390*q+764*H):d<=741150478*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem K4 (r t m d:ℕ)
 (hx:744*m+338*d<=150000000) (hy:t<=96471) (hz:r<=2097152):
 2*(1557*1476660+351*r+364*t+372*m)-1+338*d+(5377-4)*428676<2*4297013492:=by lia
theorem Eap {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (BBB:(oX f).card<=80000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (UT q f.F))
  (deg:hE.natDegree<=428676) (mix:744*(oX f).card+338*hE.natDegree<=150000000)
  (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:Cjf q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree (oX f).card hE.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=UT q f.F
 let h:=AND d
 let T:=741118390*q
 have height:H<=42*q:=Wv.height
 have hT:H<=T:=EW1 hq height
 have AYG:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
 obtain ⟨part,h3⟩:=ugn f US
 have A1n:(weight f:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f) (oX f).card:=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+338*hE.natDegree
 have weq:(W:ℤ)=(weight f:ℤ)+338*hE.natDegree:=by unfold W;push_cast;rfl
 have BXQ:1048575*(4613+764)+764*d.natDegree<=W:=by
  have:=pass.1;rw[<-A1n,<-weq] at this;exact_mod_cast this
 have BSF:f.WF<=W:=by
  apply le_trans (b:=weight f) _ (Nat.le_add_right _ _)
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have Bfk:1048575*(4613+764-5)+763*d.natDegree<=W-f.WF:=by
  have:=pass.2.1;rw[<-A1n,<-weq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub BSF];linarith only[this]
 have sr:q*(4613+764)+h*764<=T+1:=Eav hq height AYG
 have cr:q*(4613+764-5)+h*763<=T-H+1:=Eau hq height AYG
 have A15:AhM 1048575 (W) 764 q T 4613 d.natDegree h 1<=
   2*(Fintype.card (AJh wY (W) 764 q T 4613 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W) 764 q T 4613 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using BXQ) sr).1
 have ByK:2*(Fintype.card (AJh wY (W-f.WF) 763 q (T-H) 4609 d.natDegree h):ℤ)<=
   AhM 1048575 (W-f.WF) 763 q (T-H) 4609 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W-f.WF) 763 q (T-H) 4609 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using Bfk) cr).2
 have se:AhM 1048575 (W) 764 q T 4613 d.natDegree h 1=Bxr q h (W) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[Bxr,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:AhM 1048575 (W-f.WF) 763 q (T-H) 4609 d.natDegree h 2=Bxq q H h (W) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub BSF,Nat.cast_sub hT]
  dsimp only[Bxq,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=Eas q H h hq hlo height AYG _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(VF f:ℤ):=
  CiO part
 have BXD (i:I):tW q T H (lH f i) (f.k i)=
   (Fintype.card (sS (lH f i) 764 q T):ℤ) -
    Fintype.card (sS (lH f i-f.k i) 763 q (T-H)):=by
  have hd:=B09 f i
  have r1:q*(764+2*lH f i)<=T+1:=Eaq hq hd
  have r2:q*(763+2*(lH f i-f.k i))<=T-H+1:=Ear hq height hd
  have a:=udb (lH f i) 764 q T r1
  have b:=udb (lH f i-f.k i) 763 q (T-H) r2
  unfold tW;zify [hT] at a b;linarith only[a,b]
 have budget:AhM 1048575 (W-f.WF) 763 q (T-H) 4609 d.natDegree h 2+
   2*Bjk q hE.natDegree+
   2*((∑ i,tW q T H (lH f i) (f.k i))+
    ((regular f).card:ℤ)*((AEF 1908 764 351 4613)*((T:ℤ)+764*H+1)-4498303212*q)+
    ((oX f).card:ℤ)*(422592*((T:ℤ)+1)+2794523148*H))<
   AhM 1048575 (W) 764 q T 4613 d.natDegree h 1:=by
  rw[se,ce,ugm f T H US]
  unfold AyF CGz at pos;rw[<-A1n,<-weq,<-hnr] at pos
  have Bx6:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[Bx6] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[BXD] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.ARz 1908 764 351 4613 q (T+764*H)):ℤ)=
   (AEF 1908 764 351 4613:ℤ)*((T:ℤ)+764*H+1)-4498303212*q:=by
  have hc:q*(4613+4*764)<=T+764*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 1908 764 351 4613 q (T+764*H) (by decide) (by decide) hc
  have tm:ubo.usd 1908 764 351 4613=26989819272:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.ARz 1908 764 351 4613 q (T+764*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [AEF] at ct ⊢
  linarith only[ct]
 have td:=Bcj f T H hT
 have nr:Module.finrank K (uiU.Batch hE 764 169 4297013492 (741344056*q+1) H)<=
   1102*5*(169*hE.natDegree*(741344056*q+1)+4297013492*(338*(42*q))):=by
  exact (uiU.Epn gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 338 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 764 169 4297013492 (741344056*q+1) H):ℤ)<=Bjk q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold Bjk;push_cast at p;linarith only[p]
 have Bco:
   (∑ i,Fintype.card (sS (lH f i) 764 q T))+
    (regular f).card*Fintype.card (ubo.ARz 1908 764 351 4613 q (T+764*H))+
    Fintype.card (ud2 ↥(oX f) 764 5377 T H (fun _=>372))+
    Module.finrank K (uiU.Batch hE 764 169 4297013492 (741344056*q+1) H)+
    Fintype.card (AJh wY (W-f.WF) 763 q (T-H) 4609 d.natDegree h)<
   Fintype.card (AJh wY (W) 764 q T 4613 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 763 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 764 5377 T H (fun _=>372) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[A15,ByK,budget,td,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(oX f)->I:=Subtype.val
 have emem (i:↥(oX f)):e i∈oX f:=i.property
 have eonto (i:I) (hi:i∈oX f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have B6c (i:↥(oX f)):∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 1 H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
       (Polynomial.X:AEG K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using B6c
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have Bcn:
   (∑ i,Fintype.card (sS (lH f i) 764 q T))+
    (∑ j,Fintype.card (ubo.ARz (lH f (r j)) 764 351 4613 q (T+764*H)))+
    Fintype.card (ud2 ↥(oX f) 764 5377 T H (fun _=>372))+
    Module.finrank K (uiU.Batch hE 764 169 4297013492 (741344056*q+1) H)+
    Fintype.card (AJh wY (W-AAE wY f.F) 763 q (T-UT q f.F) 4609 d.natDegree h)<
   Fintype.card (AJh wY (W) 764 q T 4613 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 763 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 764 5377 T H (fun _=>372) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.ARz (lH f (r j)) 764 351 4613 q (T+764*H)))=
    (regular f).card*Fintype.card (ubo.ARz 1908 764 351 4613 q (T+764*H)):=by
   exact ugx (fun j=>lH f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (AJh wY (W-AAE wY f.F) 763 q (T-UT q f.F) 4609 d.natDegree h)=
    Fintype.card (AJh wY (W-f.WF) 763 q (T-H) 4609 d.natDegree h):=
   ugk (congrArg (W -·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact Bco
 have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\(351:ℕ)=351:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:AOV f i≠0):
   (∃ j,r j=i/\351=AOV f i)\/(∃ j,e j=i/\372=AOV f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈oX f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 f i he).2.2.symm⟩
  .simp[AOV,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 have CJh:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 have lm:W+(5377-4)*428676<2*4297013492:=by
  exact K4 _ _ _ _ mix n3 CJh
 have ln:T+(5377-4)*H<741344056*q+1:=by
  unfold T;clear * - height;omega
 have DFl:AAE wY f.F<=428676+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=GZT
  (J:=4613) (JB:=5377) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) 351 f.k (lH f) (AOV f)
  (fun _=>351) (fun _=>372) er cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>1) (fun _=>by decide) Ln er5 Lb Lf (fun j=>(BK2 f (e j) (emem j)).2.1) gate DFl lm ln Bcn
 have ByS:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 rw[Fintype.card_fin] at ec
 have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=741150478*q:=fun j a=>
  Eat hq height (sc j a)
 have Bc0:(oX f).card<=80000/\ (three f).card<=96471:=⟨BBB,n3⟩
 have qw:Vi Q wY<=8350503792:=Eao hE.natDegree deg mix hi n3 wt
 have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<-dz.ARs];apply dz.BO1 i;rw[dz.orders];exact B89 f hi'
 have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  exact BRB z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root SP
   (by have t:=ugs f (Az z) many (ACC z hzS);unfold W;rw[Nat.add_comm (weight f)];exact Nat.add_lt_add_left t _)
 have AsM (z:K) (hz:z∈S \ E):
   (Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(1557:ℤ)*((Az z).card-(A:ℤ))<=213407416:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact Ean hE.natDegree deg mix US (ACC z hzS) wt A0b (O1 z hzS)
 let cost:=5936200000000000000*q
 have AOE:AaN Kc Kl q (S \ E) P Az cost:=
  AaN.lineOrder Q 1557 7669 (741150478*q) 8350503792 213407416
   (DO3 q) (EXJ q hq) proper AjB upper qw roots AsM
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
end ProximityPrize.SubmissionBinaryLower.u1U.A78.Hi
end
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ubl ucB ucP ucZ ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "M" => KT LY
attribute [local irreducible] LY
theorem OK3 (w:E) (wn:w≠0) (wd:Mb w=524288):
  ∃ j<20,∃ W:E,Ou W≠0/\w=W^(2^j):=by
 rcases u84 w 20 with ⟨W,eq⟩|h
 .have nz:W≠0:=fun z=>wn (by simp[eq,z])
  have deg:=udA nz (n:=2^20)
  rw[<-eq,wd] at deg
  norm_num at deg
  omega
 .exact h
set_option maxHeartbeats 5000000 in
theorem OJH (W:E) (j:ℕ) (B:ℤ) (dW:Ou W≠0)
  (nw:W^(2^(j+2))+M≠0) (bw:Mb (W^(2^(j+2))+M)<=B):
  8*(2:ℤ)^j*Mb (Ou W)<=2*max 0 B:=by
 obtain ⟨l,g,lp,ls,lg,eq⟩:=usP (j+2) (by omega)
 let η:=W+KT g
 have rp:(2:ℤ)^(j+2)=4*(2:ℤ)^j:=by ring
 have oY:W^(2^(j+2))+M=η^(2^(j+2))+KT l:=by
  rw[eq,map_add,map_pow]
  unfold η
  rw[add_pow_char_pow]
  ac_rfl
 have hη (hh:η≠0):4*(2:ℤ)^j*Mb η<=max B ((2:ℤ)^(j+2)-1):=by
  have hs:η^(2^(j+2))≠0:=pow_ne_zero _ hh
  have eq':η^(2^(j+2))=(W^(2^(j+2))+M)+KT l:=by
   rw[oY,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have h:=ukm (eq' ▸ hs)
  rw[<-eq',udA hh,AAJ] at h
  push_cast at h
  rw[rp] at h
  have BPj:(l.natDegree:ℤ)<=(2:ℤ)^(j+2)-1:=by
   have BHC:(l.natDegree:ℤ)<(2:ℤ)^(j+2):=by exact_mod_cast ls
   omega
  exact h.trans (max_le_max bw BPj)
 have L5:Ou W=Ou η+Ou (KT g):=by
  unfold η
  rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have gp (ng:Ou (KT g)≠0):
     Mb (Ou (KT g))<=0:=by
   rw[ufU,AAJ]
   exact_mod_cast lg
 have Rd:0<(2:ℤ)^j:=by positivity
 have smallDerivative (MP:Ou η≠0):
    4*(2:ℤ)^j*Mb (Ou η)<=max 0 B:=by
  have Q9:η≠0:=fun z=>MP (by rw[z,umm])
  have h:=hη Q9
  have b:=mul_le_mul_of_nonneg_left (ujh η MP) (show 0<=4*(2:ℤ)^j by positivity)
  rcases le_total B ((2:ℤ)^(j+2)-1) with c | c
  .rw[max_eq_right c,rp] at h
   rw[mul_sub,mul_one] at b
   have hz:=le_max_left (0:ℤ) B
   omega
  .rw[max_eq_left c] at h
   rw[mul_sub,mul_one] at b
   have hz:=le_max_right (0:ℤ) B
   omega
 have degree:4*(2:ℤ)^j*Mb (Ou W)<=max 0 B:=by
   by_cases e:Ou η=0
   .rw[L5,e,zero_add]
    rw[L5,e,zero_add] at dW
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (gp dW)).trans (le_max_left _ _)
   by_cases g0:Ou (KT g)=0
   .rw[L5,g0,add_zero]
    exact smallDerivative e
   have ACa:=ukm (L5 ▸ dW)
   rw[<-L5] at ACa
   rcases le_total (Mb (Ou η)) (Mb (Ou (KT g))) with c|c
   . rw[max_eq_right c] at ACa
     exact (mul_le_mul_of_nonneg_left (ACa.trans (gp g0)) (by positivity)).trans (by simp)
   . rw[max_eq_left c] at ACa
     exact (mul_le_mul_of_nonneg_left ACa (by positivity)).trans (smallDerivative e)
 have Bms:=mul_le_mul_of_nonneg_left degree (by decide:(0:ℤ)<=2)
 convert Bms using 1<;>ring
end ProximityPrize.SubmissionBinaryLower.uxZ
set_option Elab.async false
theorem OK2 {a q u r T k p j i c:ℤ}
    (a0:0<=a) (hi:i=0 \/i=1) (hc:c=0 \/c=1)
    (middle:2*c<=q) (leading:a<=2*q+i-2*c)
    (oA:2*c-i<=k)
    (BIi:u=q+2*T) (polar:p=a+2*r)
    (triangle:min k (q+T)<=p)
    (AAO:6*c<=u+3*q+2*i) (ratio:j=r-T)
    (odd:a%2<=u+3*q+3*i-5*c):
    2*max 0 (-j)<=u+3*q+3*i-4*c-a%2:=by
  by_cases hj:0<= -j
  . rw[max_eq_right hj]
    rcases le_total k (q+T) with h | h
    . rw[min_eq_left h] at triangle
      lia
    . rw[min_eq_right h] at triangle
      omega
  . rw[max_eq_left (by omega),mul_zero]
    lia
set_option Elab.async false
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY uu7 ubQ
open ucP ucB ueD
set_option maxHeartbeats 1950000
set_option maxRecDepth 6400
local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
private theorem K9 (p:Fld[X]) (h:p≠0):KT p≠0:=
 fun e=>h ((IsFractionRing.injective Fld[X] E) (by simpa using e))
private theorem Lx:LY≠0:=fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
noncomputable def E1k (p q r:Fld[X]):E:=
 ((KT p)^2+KT q*KT r)/(KT LY)^2
noncomputable def OfH {D:Mt} (R:E) (scale:Fld):E:=
 KT (C scale)*(KT (D.gj 2))^2*R^4
theorem OjS {D:Mt} (S:Ra D) (p q r:Fld[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):E1k p q r≠0:=by
 have Mn:=K9 _ Lx
 have sat:(KT LY)^2*E1k p q r=(KT p)^2+KT q*KT r:=by
  unfold E1k
  field_simp
 have vol:=u4q S (KT p) (KT q) (KT r)
  (KT LY) (E1k p q r)
  (by rw[<-map_pow,p2]) (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) sat
 have pn:=K9 _ (mt (uhb _).mp S.hp)
 have qn:=K9 _ (mt (uhb _).mp S.ut9)
 intro e
 exact (mul_ne_zero (pow_ne_zero 2 pn) qn) (by simpa [e] using vol.symm)
theorem Mwv {D:Mt} (S:Ra D) (p q r:Fld[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  (S.Q2.natDegree:ℤ)=Mb (E1k p q r)+4194304-2*S.p.natDegree:=by
 have mn:=K9 _ Lx
 have dn:=K9 _ (mt (uhb _).mp S.hp)
 have qn:=K9 _ (mt (uhb _).mp S.ut9)
 have kn:=OjS S p q r p2 q2 r2
 have sat:(KT LY)^2*E1k p q r=(KT p)^2+KT q*KT r:=by
  unfold E1k
  field_simp
 have h:=u4q S (KT p) (KT q) (KT r)
  (KT LY) (E1k p q r)
  (by rw[<-map_pow,p2]) (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) sat
 have degrees:=congrArg Mb h
 rw[uc8 (pow_ne_zero 4 mn) (pow_ne_zero 2 kn),
  uc8 (pow_ne_zero 2 dn) qn,udA mn,udA kn,
  udA dn,AAJ,AAJ,AAJ,
  ujX S.p,ujX S.Q2,udu] at degrees
 push_cast at degrees
 omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY uu7 ubQ
open ucP ucB
set_option maxHeartbeats 1950000
set_option maxRecDepth 8500
local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
structure Geometry {D:Mt} (S:Ra D) where
 p:Fld[X]
 q:Fld[X]
 r:Fld[X]
 R:E
 scale:Fld
 C6X:p^2=(D.gj 2*D.gj 0).derivative
 CRX:q^2=(D.gj 2*D.gj 1).derivative
 Cin:r^2=(D.gj 1*D.gj 0).derivative
 Brd:q≠0
 TGG:R≠0
 TFl:scale≠0
 mX:(KT q*iV S+KT p)^2=
  (KT LY)^2*OfH (D:=D) R scale
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.Mt
open ucP ucB ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 7300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] LY
private noncomputable def G3m (u:FractionRing L[X]):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem Jqe (u:FractionRing L[X]) (A:Finset L) (h:G3m u⊆A):
  (∑ x∈A,ord x u)=Mb u:=
 ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private theorem nz (a:K[X]) (an:a≠0):KT a≠0:=
 fun z=>an ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem PL:LY≠0:=fun z=>by
 have d:=udu
 rw[z,natDegree_zero] at d
 omega
private theorem mn:KT LY≠0:=nz _ PL
private theorem Pq (t l a φ ρ k v:ℤ)
  (strict:1000*t+1360*l<334947001+1053*v) (v0:0<=v) (l0:0<=l) (BT4:a<=t)
  (LR:v-l<=φ) (Lq:4*v-2*l<=k)
  (mass:4*v<=k+2*(a+2*ρ)+4*l) (res:a+4*ρ+4*k+2097152<=9*t-24)
  (degree:1048576+2*φ+2*ρ<=k\/1048576+2*φ+2*ρ<=2*a+4*ρ):False:=by
 rcases degree with h|h<;>linarith
theorem SSl {D:Mt}
  (bn:D.gj 1≠0) (Kw:∀ i,D.k i<=3) (DQu:ABB (udN D)≠0):
  (D.n3:ℤ)-((D.n0+D.n1:ℕ):ℤ)<=Mb (ABB (udN D)):=by
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let M:=ext (KT LY)
 let f:=ext (udN D)
 let O:=ext (ABB (udN D))
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bn':b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have Mn':M≠0:=(_root_.map_ne_zero ext).mpr mn
 have On:O≠0:=(_root_.map_ne_zero ext).mpr DQu
 have fEq:f=a*b/M:=by
  dsimp only[f,a,b,M,udN]
  rw[map_div₀,map_mul,map_mul]
 have fd:Ou f=O^2:=by
  dsimp only[f,O]
  rw[uh8]
  exact map_pow ext _ _
 have fn:f≠0:=fEq.symm ▸ div_ne_zero (mul_ne_zero an bn') Mn'
 have fdn:Ou f≠0:=fd.symm ▸ pow_ne_zero _ On
 let A:=G3m O ∪ uqV D
 have row (x:L) (_:x∈A):
   uk3 D x<=ord x O+oM D x:=by
  have a0:0<=ord x a:=by dsimp only[a];rw[ucj];positivity
  have b0:0<=ord x b:=by dsimp only[b];rw[ucj];positivity
  have AY6:ord x f=ord x a+ord x b-ord x M:=by
   rw[fEq,AOi x (mul_ne_zero an bn') Mn',Tp x an bn']
  have AV0 (i:I) (ix:x=jK (BinaryIRSProfile.domain i)):
    ((2*D.k i-3:ℕ):ℤ)<=ord x b:=by
   dsimp only[b]
   rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
   have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i)
   change 2*D.k i-3<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at h
   omega
  have nn:0<=oM D x:=by
   unfold oM
   split<;>omega
  let m:=2*(uk3 D x-oM D x)
  have h:m<=ord x f:=by
   unfold m uk3
   by_cases hx:x∈uqV D
   .rw[if_pos hx]
    obtain ⟨i,hi,ix'⟩:=Finset.mem_map.mp hx
    have hk:D.k i=3:=(Finset.mem_filter.mp hi).2
    have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
    have mo:ord x M=1:=ulo x ⟨i,ix⟩
    have u:=AV0 i ix
    omega
   rw[if_neg hx]
   by_cases site:∃ i:I,x=jK (BinaryIRSProfile.domain i)
   .obtain ⟨i,ix⟩:=site
    have mo:ord x M=1:=ulo x ⟨i,ix⟩
    by_cases hi:2<=D.k i
    .have u:=AV0 i ix
     omega
    .have allow:oM D x=1:=by
      unfold oM
      apply if_pos
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
     omega
   .have mo:ord x M=0:=usX x site
    omega
  have hd:=usS x fn fdn m h
  rw[fd,Vj x On] at hd
  unfold m at hd
  change 2*(uk3 D x-oM D x)-
    2*(uk3 D x-oM D x)%2<=2*ord x O at hd
  omega
 have res:=Finset.sum_le_sum row
 rw[u8w D Kw A Finset.subset_union_right,
  Finset.sum_add_distrib,Jqe O A Finset.subset_union_left] at res
 have lo:=umP D A
 rw[uec jK _ DQu] at res
 omega
theorem SRc {D:Mt} (S:Ra D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  4*(D.n3:ℤ)-2*((D.n0+D.n1:ℕ):ℤ)<=Mb (udG p q r):=by
 have h:=BetaKernel.Table.NonzeroFields.Mwv S p q r p2 q2 r2
 change (S.Q2.natDegree:ℤ)=Mb (udG p q r)+4194304-2*S.p.natDegree at h
 have p:=D.BMA
 change D.n0+D.n1+D.n2+D.n3=2097152 at p
 have g:=S.H9y
 have BRP:=S.GRk.2.1
 have E1r:=S.GRk.2.2.1
 omega
theorem Jht {D:Mt} (S:Ra D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  -2*((D.n0+D.n1:ℕ):ℤ)<=Mb (udG p q r):=by
 have h:=BetaKernel.Table.NonzeroFields.Mwv S p q r p2 q2 r2
 change (S.Q2.natDegree:ℤ)=Mb (udG p q r)+4194304-2*S.p.natDegree at h
 have p:=D.BMA
 change D.n0+D.n1+D.n2+D.n3=2097152 at p
 have g:=S.H9y
 have BRP:=S.GRk.2.1
 have E1r:=S.GRk.2.2.1
 omega
theorem SSj {D:Mt} (S:Ra D)
  (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R:E) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4)
  (Cy2:ABB (udN D)≠0)
  (Kw:∀ i,D.k i<=3) (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (gate:1000*((D.Mg:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ)):False:=by
 let a:=KT (D.gj 2)
 let M:=KT LY
 let Q:=KT q
 let k:=udG p q r
 let O:=ABB (udN D)
 let H:=(D.f1.map KT).eval (iV S)
 let u:=ud5 S q r
 let J:=ukS S p q
 let t:ℤ:=(D.Mg:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 have aN:a≠0:=nz _ D.ucc
 have Qn:Q≠0:=nz _ qn
 have kN:k≠0:=ukF S p q r p2 q2 r2
 have A3S:H=a*(M^3*R^4):=((div_eq_iff aN).mp norm).trans (mul_comm _ _)
 have det:(KT p)^2+Q*KT r=M^2*k:=by
  unfold M k udG
  rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ mn)]
 have res:=ICX S (KT p) Q (KT r) M k
  (by rw[<-map_pow,p2]) (by unfold Q;rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) det
 change KT D.APd=H*M^8*k^4 at res
 have Rn:R≠0:=fun z=>nz _ D.CLi (by
  simp only[res,A3S,z,zero_pow (by decide:(4:ℕ)≠0),mul_zero,zero_mul])
 have result:KT D.APd=a*M^11*R^4*k^4:=by rw[res,A3S];ring
 have LI:=congrArg Mb result
 rw[AAJ,
  uc8 (mul_ne_zero (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn)) (pow_ne_zero _ kN),
  uc8 (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn),
  uc8 aN (pow_ne_zero _ mn),udA mn,udA Rn,udA kN] at LI
 change (D.APd.natDegree:ℤ)=Mb (KT (D.gj 2))+11*Mb (KT LY)+
  4*Mb R+4*Mb k at LI
 rw[AAJ,AAJ,udu] at LI
 have rp:=D.GAD
 have wf:=D.ARc
 change 5242875<=D.Mg+1 at wf
 change D.APd.natDegree<=9*D.Mg-26214375+5 at rp
 have O2:((D.gj 2).natDegree:ℤ)+4*Mb R+4*Mb k+2097152<=9*t-24:=by
  unfold t
  omega
 have aB:=D.uh3 2
 change (D.gj 2).natDegree<=D.Mg+1-5242875 at aB
 have BT4:((D.gj 2).natDegree:ℤ)<=t:=by unfold t;omega
 have Gcu:H/a=M^3*R^4+M^4*(0:E)^4:=by
  change (D.f1.map KT).eval (iV S)/KT (D.gj 2)=_
  rw[norm,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero]
 obtain ⟨γ,g4,gl⟩:=u0r S p q p2 q2 R 0 Gcu
 let g:=KT (C γ)
 have gn:g≠0:=nz _ (C_ne_zero.mpr (fun z=>ue4.2.1
  (by rw[<-g4,z,zero_pow (by decide:(4:ℕ)≠0)])))
 have MT:J=a*(g*R)^2:=by
  unfold J ukS
  change (Q*iV S+KT p)/M=_
  rw[show Q*iV S+KT p=M*a*(g*R)^2 from gl]
  rw[mul_assoc M a,mul_comm M,mul_div_cancel_right₀ _ mn]
 have Jn:J≠0:=MT.symm ▸ mul_ne_zero aN (pow_ne_zero _ (mul_ne_zero gn Rn))
 have DeC:Mb J=((D.gj 2).natDegree:ℤ)+2*Mb R:=by
  rw[MT,uc8 aN (pow_ne_zero _ (mul_ne_zero gn Rn)),udA (mul_ne_zero gn Rn),
   uc8 gn Rn]
  dsimp only[a,g]
  rw[AAJ,AAJ,natDegree_C]
  norm_num
 have mass:4*(D.n3:ℤ)<=Mb k+2*(((D.gj 2).natDegree:ℤ)+2*Mb R)+4*l:=by
  rw[<-DeC]
  exact SSs S p q r bn qn p2 q2 r2 Kw Jn
 have Lq:4*(D.n3:ℤ)-2*l<=Mb k:=SRc S p q r p2 q2 r2
 have LR:(D.n3:ℤ)-l<=Mb O:=SSl bn Kw Cy2
 have uq:=(u4w S p q r p2 q2 r2 R 0 Gcu).1
 have Mo:u=O*R^2:=by
  unfold u ud5
  rw[add_comm (KT r),uq]
  change (M^2*(O*R^2+Q*(0:E)^2))/M^2=_
  rw[zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,mul_comm (M^2),
   mul_div_cancel_right₀ _ (pow_ne_zero _ mn)]
 have Q4:Mb (Q*u)=1048576+2*Mb O+2*Mb R:=by
  rw[Mo,uc8 Qn (mul_ne_zero Cy2 (pow_ne_zero _ Rn)),
   uc8 Cy2 (pow_ne_zero _ Rn),udA Rn]
  dsimp only[Q]
  rw[AAJ,utm bn q qn q2 width Cy2]
  ring
 have Eu:Q*u ≠0:=by rw[Mo];exact mul_ne_zero Qn (mul_ne_zero Cy2 (pow_ne_zero _ Rn))
 have rel:Q*u=k+KT (C (LY.coeff 1))*a^2*R^4:=
  utn S p q r p2 q2 r2 R 0 Gcu
 have Ln:KT (C (LY.coeff 1))≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have b:=ukm (rel ▸ Eu)
 rw[<-rel,Q4,uc8 (mul_ne_zero Ln (pow_ne_zero _ aN)) (pow_ne_zero _ Rn),
  uc8 Ln (pow_ne_zero _ aN),udA aN,udA Rn] at b
 dsimp only[a] at b
 rw[AAJ,AAJ,natDegree_C] at b
 have P6:1048576+2*Mb O+2*Mb R<=
   max (Mb k) (2*((D.gj 2).natDegree:ℤ)+4*Mb R):=by
  simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_add] using b
 exact Pq t l _ _ _ _ (D.n3:ℤ) gate (by positivity) (by unfold l;positivity) BT4
  LR Lq mass O2 (le_max_iff.mp P6)
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem N4 {q a i c d h y n L D K:ℤ}
    (hi:i=0\/i=1) (hc:c=0\/c=1) (a0:0<=a) (q0:2*c<=q)
    (hd:0<=d) (he:d%2=0) (ho:a%2<=d+i+c) (ha:a<=2*q+i-2*c)
    (hh:h=3*q+i-a-d/2-3*c) (hy:y>=h+2*q-d-4*c)
    (hl:L=d+i-a%2+2*c) (hp:D=2*q-a+a%2)
    (cases:2*q<=d+4*c \/2*q-a<=d/2+c \/a<=d/2/\ h=2*K*n):
    0<=L/\ -3*L<=y/\ 2*h+4*q<=2*y+8*L/\
    (D<=4*L \/(0<h/\ 2*y>=5*D-8*L/\ 3*D<=2*h+4*L/\
      2*h<=3*D+2*L/\ 2*q<=D+2*L/\ h=2*K*n)):=by
  refine ⟨by omega,by omega,by omega,?_⟩
  rcases cases with s|s|⟨s,r⟩
  . left;omega
  . left;omega
  by_cases h0:D<=4*L
  . exact Or.inl h0
  right
  refine ⟨?_,?_,?_,?_,?_,r⟩<;>omega
private theorem N9 {q h y n L D K u b:ℤ}
    (kp:0<K) (l0:0<=L) (hy:2*h+4*q<=2*y+8*L)
    (cases:D<=4*L \/(0<h/\ 2*y>=5*D-8*L/\ 3*D<=2*h+4*L/\
      2*h<=3*D+2*L/\ 2*q<=D+2*L/\ h=2*K*n))
    (bw: -L<=K*b) (dw:n-1<=b) (yu:y=4*K*u):
    2*h+4*q+D<=2*y+24*L+4*(K*b):=by
  rcases cases with low|⟨pos,y0,a,c,e,ord⟩
  . omega
  have np:1<=n:=by
    by_contra! hx
    have:=mul_nonpos_of_nonneg_of_nonpos (show 0<=2*K by omega) (show n<=0 by omega)
    omega
  by_cases n1:n=1
  . rw [n1,mul_one] at ord
    by_cases lt:D<=8*L
    . omega
    have up:1<=u:=by
      by_contra! hu
      have:=mul_nonpos_of_nonneg_of_nonpos (show 0<=4*K by omega) (show u<=0 by omega)
      omega
    have:=mul_le_mul_of_nonneg_left up (show 0<=4*K by omega)
    omega
  . have nb:n<=2*b:=by omega
    have hnb:=mul_le_mul_of_nonneg_left nb kp.le
    rw [mul_assoc] at ord
    rw [show K*(2*b)=2*(K*b) by ring] at hnb
    omega
private theorem N8 {h y n L D K E u b v:ℤ}
    (kp:0<K) (ep:0<E)
    (scale:E=2*K \/E=K \/2*E=K \/4*E<=K)
    (l0:0<=L) (yn: -3*L<=y)
    (cases:D<=4*L \/(0<h/\ 2*y>=5*D-8*L/\ 3*D<=2*h+4*L/\ 2*h<=3*D+2*L/\ h=2*K*n))
    (bw: -L<=K*b) (dw:n-1<=b) (yu:y=E*u) (du:u-u%2<=v):
    9*D<=4*(E*v)+84*L+8*(K*b):=by
  have de:y-E<=E*v:=by
    have:=mul_le_mul_of_nonneg_left (show u-1<=v by omega) ep.le
    rw [mul_sub,mul_one] at this
    omega
  have neg: -6*L<=E*v:=by
    by_cases hn:0<=u
    . have:=mul_nonneg ep.le (show 0<=v by omega)
      omega
    . have:=mul_le_mul_of_nonneg_left (show 2*u<=v by omega) ep.le
      rw [show E*(2*u)=2*(E*u) by ring] at this
      omega
  rcases cases with low|⟨pos,y0,a,c,ord⟩
  . omega
  have np:1<=n:=by
    by_contra! hx
    have:=mul_nonpos_of_nonneg_of_nonpos (show 0<=2*K by omega) (show n<=0 by omega)
    omega
  by_cases n1:n=1
  . rw [n1,mul_one] at ord
    by_cases low:D<=9*L
    . by_cases sn:D<=4*L
      . omega
      have hn:0<=u:=by
        by_contra! hu
        have:=mul_nonpos_of_nonneg_of_nonpos ep.le (show u<=0 by omega)
        omega
      have:=mul_nonneg ep.le (show 0<=v by omega)
      have bk:=mul_nonneg kp.le (show 0<=b by omega)
      omega
    have Qm:5*K<2*y:=by omega
    rcases scale with r|r|r|r
    . have hh:2<=u:=by
        by_contra! hh
        have:=mul_le_mul_of_nonneg_left (show u<=1 by omega) ep.le
        omega
      have:=mul_le_mul_of_nonneg_left (show 2<=v by omega) ep.le
      omega
    . by_cases good:4<=v
      . have:=mul_le_mul_of_nonneg_left good ep.le
        omega
      have hh:3<=u:=by
        by_contra! hh
        have:=mul_le_mul_of_nonneg_left (show u<=2 by omega) ep.le
        omega
      have hv:=mul_le_mul_of_nonneg_left (show 2<=v by omega) ep.le
      have hu:=mul_le_mul_of_nonneg_left (show u<=3 by omega) ep.le
      omega
    . have hh:6<=u:=by
        by_contra! hh
        have:=mul_le_mul_of_nonneg_left (show u<=5 by omega) ep.le
        omega
      have:=mul_le_mul_of_nonneg_left (show 6<=v by omega) ep.le
      omega
    . omega
  . have:=mul_le_mul_of_nonneg_left (show 1<=b by omega) kp.le
    rcases scale with r|r|r|r<;>omega
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=Mb u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
private theorem M8 {D:Mt} {s:Ra D} {p q r:K[X]}
  (d:EpO s p q r)
  (kn:udG p q r≠0) (un:ud5 s q r≠0)
  (qn:KT q≠0) (x:L):
  (ord x (ext (udG p q r))+
    ord x (ext (ud5 s q r))+ord x (ext (KT q)))%2=0:=by
 have det:udG p q r=d.oA^2:=by
  unfold udG
  rw[d.LEi,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have shift:ud5 s q r*KT q=(KT q*d.T)^2:=by
  unfold ud5
  rw[add_comm,d.BIi]
  rw[show KT q*(KT LY)^2*d.T^2=KT q*d.T^2*(KT LY)^2 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 Mn)]
  ring
 have h:=mul_ne_zero kn (mul_ne_zero un qn)
 have prod:udG p q r*(ud5 s q r*KT q)=
    (d.oA*(KT q*d.T))^2:=by rw[det,shift,<-mul_pow]
 have ne:ext (d.oA*(KT q*d.T))≠0:=by
  apply (_root_.map_ne_zero ext).mpr
  intro eq
  rw[eq,zero_pow (by decide:(2:ℕ)≠0)] at prod
  exact h prod
 have eq:=congrArg (fun u:E=>ord x (ext u)) prod
 simp only[map_mul,map_pow] at eq
 rw[Tp x ((_root_.map_ne_zero ext).mpr kn)
      (mul_ne_zero ((_root_.map_ne_zero ext).mpr un) ((_root_.map_ne_zero ext).mpr qn)),
    Tp x ((_root_.map_ne_zero ext).mpr un) ((_root_.map_ne_zero ext).mpr qn)] at eq
 simp only[map_mul] at ne
 rw[Vj x ne] at eq
 omega
private theorem Po (u c i a:ℤ)
  (hi:0<=i) (hc:0<=c) (par:u%2=0) (raw:5*c+a%2<=u+5*i):
  4*c+2*(a%2)<=u+6*i:=by lia
private theorem Pn (x:L) {a M Q V P R:G}
  (an:a≠0) (mn:M≠0) (qn:Q≠0) (mo:ord x M=1)
  (ao:ord x a=2) (qo:1<=ord x Q)
  (pn:P=0\/1<=ord x P)
  (vn:V≠0) (vo:ord x V=1-2*ord x Q)
  (ad:Ou (a*V)=0\/0<=ord x (Ou (a*V)))
  (line:Q*V+P=M*(a*R^2)):False:=by
 have av:ord x (a*V)=3-2*ord x Q:=by rw[Tp x an vn];omega
 obtain ⟨nz',de⟩:=uq2 x (mul_ne_zero an vn) (by omega)
 have pos:=ad.resolve_left nz'
 have q1:ord x Q=1:=by omega
 have qv:ord x (Q*V)=0:=by rw[Tp x qn vn];omega
 have val:Q*V+P≠0/\ ord x (Q*V+P)=0:=by
  rcases pn with pz|p1
  .rw[pz,add_zero];exact ⟨mul_ne_zero qn vn,qv⟩
  .by_cases hp:P=0
   .rw[hp,add_zero];exact ⟨mul_ne_zero qn vn,qv⟩
   obtain ⟨n,h⟩:=uiJ x (mul_ne_zero qn vn) hp (by omega)
   exact ⟨n,h.trans qv⟩
 rw[line] at val
 have rn:R≠0:=by
  intro eq
  apply val.1
  rw[eq,zero_pow (by decide:(2:ℕ)≠0),mul_zero,mul_zero]
 have zz:=val.2
 rw[Tp x mn (mul_ne_zero an (pow_ne_zero _ rn)),
    Tp x an (pow_ne_zero _ rn),Vj x rn] at zz
 omega
private theorem Pe (x:L) {a M Q V P R:G} {m AS7 AtL:ℤ}
  (an:a≠0) (mn:M≠0) (qn:Q≠0) (mo:ord x M=1)
  (ap:1<=ord x a) (aq:ord x a<=2*ord x Q)
  (pn:P=0\/1<=ord x P) (m0:0<=m) (mq:m<=2*ord x Q)
  (kc:2*((m+1)/2)<=AS7) (uc: -AtL<=max 0 (2*m-ord x Q))
  (deep:0<m->V≠0/\ord x V=1-m)
  (ad:Ou (a*V)=0\/0<=ord x (Ou (a*V)))
  (line:Q*V+P=M*(a*R^2))
  (odd:ord x a%2<=AS7+AtL+ord x Q)
  (par:(AS7+AtL+ord x Q)%2=0):
  4<=ord x a+2*(AS7+AtL+ord x Q):=by
 by_contra! KG
 have ao:ord x a=2:=by omega
 have me:m=2*ord x Q:=by omega
 obtain ⟨vn,vo⟩:=deep (by omega)
 exact Pn x an mn qn mo ao (by omega) pn vn (by omega) ad line
private theorem M5 {D:Mt} {s:Ra D} {p q r:K[X]}
  (d:EpO s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  (j:I) (ix:x=jK (BinaryIRSProfile.domain j)) (hj:j∈ujU D):
  let k:=ext (udG p q r)
  let u:=ext (ud5 s q r)
  let Q:=ext (KT q)
  let a:=ext (KT (D.gj 2))
  4<=ord x a+2*(ord x k+ord x u+ord x Q+4*oM D x-6*udQ D x)/\
   (2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) \/
    2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)):=by
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let M:=ext (KT LY)
 let v:=ext (iV s)
 let lN:=ext (KT p)
 let AL8:=ext (KT q)
 let APc:=ext (KT r)
 let k:=ext (udG p q r)
 let u:=ext (ud5 s q r)
 let A3g:=oM D x
 let AF5:=udQ D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:AL8≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 let l:=ext (KT (C (LY.coeff 1)))
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have lc:ord x l=0:=uiZ x _
 have ab:l*(a*b)=M*AL8^2:=by
  simpa only [l,a,b,M,AL8,map_mul,map_pow] using congrArg (fun z=>ext (KT z)) d.HUt
 have DFb:=congrArg (ord x) ab
 rw[Tp x ln (mul_ne_zero aN bN),lc,zero_add,Tp x aN bN,
  Tp x mN (pow_ne_zero 2 qN),Vj x qN] at DFb
 change ord x a+ord x b=ord x M+2*ord x AL8 at DFb
 have cs:AF5=0\/AF5=1:=by unfold AF5 udQ;split<;>simp
 have det:M ^ 2*k=lN ^ 2+AL8*APc:=by
  have h:(KT LY) ^ 2*udG p q r=(KT p) ^ 2+KT q*KT r:=by
   unfold udG
   rw[mul_comm ((KT LY) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,lN,AL8,APc,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M ^ 2*u=APc+AL8*v ^ 2:=by
  have h:(KT LY) ^ 2*ud5 s q r=KT r+KT q*(iV s) ^ 2:=by
   unfold ud5
   rw[mul_comm ((KT LY) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,APc,AL8,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0<=ord x (ext (KT p)):=by rw[ucj];positivity
 have a0:0<=ord x a:=poll _
 have b0:0<=ord x b:=poll _
 let shiftedV (y:K):=ext (iV s+KT (C y))
 let shiftedP (y:K):=ext (KT (p+q*C y))
 let shiftedR (y:K):=ext (KT (r+q*(C y) ^ 2))
 obtain ⟨two,root⟩:=(Finset.mem_filter.mp hj).2
 have hi:2<=D.k j:=two.ge
 have me:ord x M=1:=ulo x ⟨j,ix⟩
 have cr:=upg D j x ix
 have low:A3g=0:=by
  unfold A3g oM
  apply if_neg
  intro hx
  obtain ⟨i,mi,h⟩:=Finset.mem_map.mp hx
  change jK (BinaryIRSProfile.domain i)=x at h
  have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
  have KG:=(Finset.mem_filter.mp mi).2
  rw[ij] at KG;omega
 let y:=D.y j
 let yy:=ext (KT (C y))
 have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
 have pY:shiftedP y=lN+AL8*yy:=by simp only[shiftedP,lN,AL8,yy,map_add,map_mul]
 have rY:shiftedR y=APc+AL8*yy ^ 2:=by simp only[shiftedR,APc,AL8,yy,map_add,map_mul,map_pow]
 obtain ⟨AdM,Af5,BgM⟩:=uuy AL8 lN APc v yy
 have dY:M ^ 2*k=(shiftedP y) ^ 2+AL8*shiftedR y:=by rw[pY,rY,Af5];exact det
 have uY:M ^ 2*u=shiftedR y+AL8*(shiftedV y) ^ 2:=by rw[vY,rY,BgM];exact quo
 have AFp:AF5=(if D.k j=3 then 1 else 0):=cr
 have c0:0<=AF5:=by rw[AFp];split<;>omega
 have co:=G1U s j hi (Kw j) (ADn j) bn p q r qn p2 q2 r2 x ix
 have co':(shiftedP y=0\/1+2*AF5<=ord x (shiftedP y))/\2*AF5<=ord x AL8/\
   (shiftedR y=0\/2+2*AF5<=ord x (shiftedR y))/\
   (shiftedV y≠0 ->ord x (shiftedV y)<=0 ->
    (shiftedP y=0\/3+4*AF5<=2*ord x (shiftedP y)+ord x (shiftedV y))/\
    1+4*AF5<=2*ord x AL8+ord x (shiftedV y)/\
     (shiftedR y=0\/5+4*AF5<=2*ord x (shiftedR y)+ord x (shiftedV y))):=by
  rw[AFp];exact co
 obtain ⟨pC,qC,rC,mix⟩:=co'
 obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=G1Y (p:=shiftedP y) (q:=AL8)
  (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
  x qN mN kN uN dY uY me AF5 c0 pC qC rC mix
 have b1:1<=ord x b:=by
  dsimp only[b]
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  have d:=(rootMultiplicity_pos bn).mpr (upT j hi)
  omega
 obtain ⟨ad,bd⟩:=u4x s j (Kw j)
 have ad':Ou (a*shiftedV y)=0\/0<=ord x (Ou (a*shiftedV y)):=by
  dsimp only[a,shiftedV]
  rw[<-map_mul,uh8,ix]
  exact uqD _ _ 0 (ad.imp_right ((Int.natCast_nonneg _).trans ·))
 let R:=ext (KT (C d.gamma)*d.R)
 have line:AL8*shiftedV y+shiftedP y=M*(a*R^2):=by
  rw[vY,pY,AdM]
  have hl:=d.line
  rw[d.CCq] at hl
  simpa only [AL8,v,lN,M,a,R,map_mul,map_add,map_pow] using congrArg ext hl
 have ap:1<=ord x a:=by
  dsimp only[a]
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  have hh:=(rootMultiplicity_pos D.ucc).mpr (show (D.gj 2).IsRoot (BinaryIRSProfile.domain j) from root)
  omega
 have ze:AF5=0:=by rw[AFp,two];decide
 have odd:=(M5q d p0 bn qn p2 q2 r2 Kw ADn x).2.1
 change 5*AF5+ord x a%2<=ord x k+ord x u+ord x AL8+5*A3g at odd
 have par:=M8 d (ukF s p q r p2 q2 r2)
    (ukT s p0 q r q2 r2) (nz _ qn) x
 constructor
 case right=>
  have g:2<=ord x a\/2<=ord x b:=by omega
  dsimp only[a,b] at g
  rw[ix,ucj,ucj,<-eq_rootMultiplicity_map (jK).injective,
    <-eq_rootMultiplicity_map (jK).injective] at g
  omega
 change 4<=ord x a+2*(ord x k+ord x u+ord x AL8+4*A3g-6*AF5)
 simp only [low,ze,mul_zero,add_zero,zero_add,sub_zero] at odd pC mC kC ⊢
 exact Pe x aN mN qN me ap (by linarith only[b1,me,DFb]) pC m0 mC kC uC deep ad' line odd par
private theorem Mr (Ws H W:E) (j:ℕ)
    (yn:Ws≠0) (hn:H≠0) (hd:Mb H<1048576)
    (wd:Mb (W^(2^(j+1)))=1048576)
    (eq:Ws=H+W^(2^(j+1)))
    (bd:(2:ℤ)^(j+1)*Mb (Ou W)<=Mb H):
    ∃ (u:ℕ) (ABn F:E),ABn≠0/\ F≠0/\ Ws=ABn^(2^u)/\
     ((2:ℤ)^u=4*(2:ℤ)^j/\ (2:ℤ)^u*Mb ABn=1048576 \/
       (((2:ℤ)^u=2*(2:ℤ)^j \/(2:ℤ)^u=(2:ℤ)^j \/
        2*(2:ℤ)^u=(2:ℤ)^j \/4*(2:ℤ)^u<=(2:ℤ)^j)/\
        F=Ou ABn/\ (2:ℤ)^u*Mb F<=Mb H)):=by
  rcases u84 Ws (j+2) with ⟨ABn,yz⟩|⟨u,hu,ABn,dz,yz⟩
  . have zn:ABn≠0:=fun z=>yn (by simp [yz,z])
    refine ⟨j+2,ABn,ABn,zn,zn,yz,.inl ⟨by rw[pow_add];ring,?_⟩⟩
    have wn:W^(2^(j+1))≠0:=fun z=>by rw[z] at wd;simp[Mb] at wd
    have GB4:=(usV hn wn (hd.trans_eq wd.symm)).2
    rw[<-eq,wd,yz,udA zn] at GB4
    simpa only[Nat.cast_pow,Nat.cast_ofNat] using GB4
  have zn:ABn≠0:=fun z=>dz (by rw[z,umm])
  refine ⟨u,ABn,Ou ABn,zn,dz,yz,.inr ⟨?_,rfl,?_⟩⟩
  . rcases eq_or_lt_of_le (show u<=j+1 by omega) with h|h
    . left;rw[h,pow_succ']
    right
    rcases eq_or_lt_of_le (show u<=j by omega) with h|h
    . left;rw[h]
    right
    rcases eq_or_lt_of_le (show u+1<=j by omega) with h|h
    . left;rw[<-h,pow_succ']
    right
    have hp:=pow_le_pow_right₀ (by decide:(1:ℤ)<=2) (show u+2<=j by omega)
    rw[pow_add] at hp
    linarith only[hp]
  let V:=W^(2^(j+1-u))
  have vp:V^(2^u)=W^(2^(j+1)):=by
    unfold V
    rw[<-pow_mul,<-pow_add,Nat.sub_add_cancel (show u<=j+1 by omega)]
  have eqh:H=(ABn+V)^(2^u):=by
    rw[add_pow_char_pow,<-yz,vp,eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have Q6:ABn+V≠0:=fun h=>hn (by rw[eqh,h,zero_pow (by positivity)])
  have hdg:=congrArg Mb eqh
  rw[udA Q6] at hdg
  push_cast at hdg
  have small (d:Ou (ABn+V)≠0):
      (2:ℤ)^u*Mb (Ou (ABn+V))<=Mb H:=by
    have h:=mul_le_mul_of_nonneg_left (ujh _ d) (show 0<=(2:ℤ)^u by positivity)
    rw[mul_sub,mul_one] at h
    have hz:0<=(2:ℤ)^u:=by positivity
    omega
  have diff:Ou ABn=Ou (ABn+V)+Ou V:=by
    rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  by_cases dv:Ou V=0
  . rw[diff,dv,add_zero] at dz ⊢
    exact small dz
  have uh:u=j+1:=by
    by_contra h
    obtain ⟨r,hr⟩:=Nat.exists_eq_succ_of_ne_zero (show j+1-u≠0 by omega)
    apply dv
    unfold V
    rw[hr,pow_succ,pow_mul,uhJ]
  have vd:(2:ℤ)^u*Mb (Ou V)<=Mb H:=by
    simpa [V,uh] using bd
  by_cases de:Ou (ABn+V)=0
  . rw[diff,de,zero_add]
    exact vd
  have ACa:=ukm (diff ▸ dz)
  rw[<-diff] at ACa
  rcases le_max_iff.mp ACa with h|h
  . exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (small de)
  . exact (mul_le_mul_of_nonneg_left h (by positivity)).trans vd
private theorem N2 {t l v z Q A e B U De Dq L₀ H:ℤ}
    (z0:0<=z) (t0:240000<=t) (v0:0<=v) (a1:A<=t) (a2:2*Q-t+2<=A)
    (dq:Dq=t-Q) (dp:1<=Dq) (de:De=2*t-1048576-e) (df:5<=De)
    (eq:U=4*t+3*l-z-1048576-4*v) (small:U<2800)
    (AYb:6*v<=e+2*t+2*l)
    (b:B<=10*De-10*Dq-30) (XC:L₀=U-De-2*Dq) (l0:0<=L₀)
    (hd:2*H=4*Q-2*A-e):
    H<1048576/\ max 0 B<=H/\
    ¬(2*H+4*Q+(2*Q-A+z)<=2097152+24*L₀+max 0 B \/
      9*(2*Q-A+z)<=4*H+84*L₀+2*max 0 B):=by
  have APy:524288<=2*t+z+U:=by omega
  have bu:max 0 B<=10*De:=by omega
  refine ⟨by omega,by omega,?_⟩
  rintro (h|h)<;>omega
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem N5 {D:Mt} {s:Ra D} {p q r:K[X]}
  (d:EpO s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (Rn:d.R≠0)
  (W:E) (j:ℕ) (B:ℤ) (Wn:W≠0)
  (gen:d.R/d.T=W^(2^j)) (dW:Ou W≠0)
  (bound:8*(2:ℤ)^j*Mb (Ou W)<=2*max 0 B)
  (wd:Mb (d.R/d.T)=524288)
  (H₀:ℤ) (h₀:H₀=(q.natDegree:ℤ)-(D.gj 2).natDegree-Mb d.T)
  (bh:max 0 B<=H₀) (hiH:H₀<1048576):
  let XC:=Mb (KT q)+Mb (ud5 s q r)+2*(q.natDegree:ℤ)+3*((D.n0+D.n1:ℕ):ℤ)-
    (uby.Px (D.gj 2)).natDegree-4*D.n3
  let APy:=2*(q.natDegree:ℤ)-(D.gj 2).natDegree+(uby.Px (D.gj 2)).natDegree
  2*H₀+4*q.natDegree+APy<=2097152+24*XC+max 0 B \/
   9*APy<=4*H₀+84*XC+2*max 0 B:=by
 dsimp only
 let a:=KT (D.gj 2)
 let Q:=KT q
 let k:=udG p q r
 let u:=ud5 s q r
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let z:ℤ:=(uby.Px (D.gj 2)).natDegree
 let ADK:=((D.gj 2).map jK).roots.toFinset
 let F:=Ou W
 have aN:a≠0:=nz _ D.ucc
 have Qn:Q≠0:=nz _ qn
 have kn:k≠0:=ukF s p q r p2 q2 r2
 have un:u≠0:=ukT s p0 q r q2 r2
 have oe {f:E} (h:f≠0):ext f≠0:=(_root_.map_ne_zero ext).mpr h
 have IlI:d.gamma≠0:=by
  intro e
  have h:=d.Civ
  rw[e,zero_pow (by decide)] at h
  exact ue4.2.1 h.symm
 have gam:KT (C d.gamma)≠0:=nz _ (C_ne_zero.mpr IlI)
 have pn:d.polar≠0:=by rw[d.CCq];exact mul_ne_zero aN (pow_ne_zero _ (mul_ne_zero gam Rn))
 have ke:k=d.oA^2:=by
  unfold k udG
  rw[d.LEi,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have Edt:d.oA≠0:=fun e=>kn (by rw[ke,e,zero_pow (by decide)])
 have ue:u=Q*d.T^2:=by
  unfold u ud5
  rw[add_comm,d.BIi]
  change (Q*(KT LY)^2*d.T^2)/(KT LY)^2=_
  rw[show Q*(KT LY)^2*d.T^2=Q*d.T^2*(KT LY)^2 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 Mn)]
 have pe:d.polar=d.oA+Q*d.T:=by
  rw[d.HC6,add_comm (Q*d.T) d.polar,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 let γ:=KT (C d.gamma)
 let J:=a*γ^2
 let H:=Q/(J*d.T)
 let Ws:=d.oA/(J*d.T^2)
 have jn:J≠0:=mul_ne_zero aN (pow_ne_zero _ gam)
 have hn:H≠0:=div_ne_zero Qn (mul_ne_zero jn d.B9m)
 have yn:Ws≠0:=div_ne_zero Edt (mul_ne_zero jn (pow_ne_zero _ d.B9m))
 have heq:Mb H=H₀:=by
  unfold H J γ a Q
  rw[ufz Qn (mul_ne_zero jn d.B9m),uc8 jn d.B9m,
     uc8 aN (pow_ne_zero _ gam),udA gam,AAJ,
     AAJ,AAJ,natDegree_C,h₀]
  push_cast
  ring
 have Q7:Ws=H+W^(2^(j+1)):=by
  rw[pow_succ,pow_mul,<-gen]
  have pp:d.polar=J*d.R^2:=by rw[d.CCq,mul_pow];unfold J γ a;ring
  unfold Ws H
  rw[d.HC6,pp]
  field_simp
  <;>ring
 have weq:Mb (W^(2^(j+1)))=1048576:=by
  rw[pow_succ,pow_mul,<-gen,udA (div_ne_zero Rn d.B9m),wd]
  norm_num
 obtain ⟨Kc,ABn,AFP,zn,fn,yz,mode⟩:=Mr Ws H W j yn hn (by rw[heq];exact hiH) weq Q7
   (by rw[heq,pow_succ'];linarith only[bound,bh,le_max_left (0:ℤ) B])
 let K7:=((support (ext Q) ∪ support (ext u)) ∪
   (support (ext a) ∪ support (ext F))) ∪ (ADK ∪ uil D)
 let set:=K7 ∪ (support (ext H) ∪ (support (ext ABn) ∪ support (ext AFP)))
 have sub:K7⊆set:=Finset.subset_union_left
 let η (x:L):ℤ:=ord x (ext H)
 let rr (x:L):ℤ:=ord x (ext ABn)
 let dv (x:L):ℤ:=ord x (ext AFP)
 let qa (x:L):ℤ:=ord x (ext Q)
 let aa (x:L):ℤ:=ord x (ext a)
 let odd (x:L):ℤ:=aa x%2
 let A2o (x:L):ℤ:=ord x (ext u)+3*qa x+3*oM D x-4*udQ D x-odd x
 let rt (x:L):ℤ:=ord x (ext W)
 let dt (x:L):ℤ:=ord x (ext F)
 have df:Ou (ext W)=ext F:=uh8 jK W
 have facts (x:L):
    ((2:ℤ)^Kc=4*(2:ℤ)^j ->
     2*η x+4*qa x+(2*qa x-aa x+odd x)<=2*((2:ℤ)^Kc*rr x)+24*A2o x+4*((2:ℤ)^j*dt x))/\
    ((((2:ℤ)^Kc=2*(2:ℤ)^j \/(2:ℤ)^Kc=(2:ℤ)^j \/2*(2:ℤ)^Kc=(2:ℤ)^j \/4*(2:ℤ)^Kc<=(2:ℤ)^j)) ->
     AFP=Ou ABn ->
     9*(2*qa x-aa x+odd x)<=4*((2:ℤ)^Kc*dv x)+84*A2o x+8*((2:ℤ)^j*dt x)):=by
  clear mode bh hiH bound
  have row:=LH3 d p0 bn qn p2 q2 r2 Kw ADn x
  change (6*udQ D x<=ord x (ext k)+ord x (ext u)+qa x+4*oM D x/\
   5*udQ D x+odd x<=ord x (ext k)+ord x (ext u)+qa x+5*oM D x/\
   6*udQ D x<=ord x (ext u)+3*qa x+2*oM D x/\
   5*udQ D x+odd x<=ord x (ext u)+3*qa x+3*oM D x)/\
   (let delta:=ord x (ext u)+3*qa x+2*oM D x-6*udQ D x
    4*udQ D x-2*oM D x<=ord x (ext k)/\ 2*udQ D x<=qa x/\ aa x<=2*qa x+oM D x-2*udQ D x/\
    (2*qa x<=delta+4*udQ D x \/2*qa x-aa x<=delta/2+udQ D x \/aa x<=delta/2)) at row
  let i:=oM D x
  let c:=udQ D x
  let delta:=ord x (ext u)+3*qa x+2*i-6*c
  let tv:=ord x (ext d.T)
  let rv:=ord x (ext d.R)
  let kv:=ord x (ext d.oA)
  let pv:=ord x (ext d.polar)
  have MZ:ord x (ext k)=2*kv:=by rw[ke,map_pow,Vj x (oe Edt)];rfl
  have htv:ord x (ext u)=qa x+2*tv:=by
   rw[ue,map_mul,map_pow,Tp x (oe Qn) (pow_ne_zero _ (oe d.B9m)),Vj x (oe d.B9m)]
   rfl
  have Mc:pv=aa x+2*rv:=by
   unfold pv
   rw[d.CCq,map_mul,map_pow,map_mul,Tp x (oe aN) (pow_ne_zero _ (mul_ne_zero (oe gam) (oe Rn))),
    Vj x (mul_ne_zero (oe gam) (oe Rn)),Tp x (oe gam) (oe Rn),uiZ]
   simp only[zero_add]
   rfl
  have tp:min kv (qa x+tv)<=pv:=by
   have h:ext d.polar=ext d.oA+ext Q*ext d.T:=by rw[pe,map_add,map_mul]
   have tri:=ulG x (oe Edt) (mul_ne_zero (oe Qn) (oe d.B9m)) (h ▸ oe pn)
   rw[Tp x (oe Qn) (oe d.B9m),<-h] at tri
   exact tri
  have wr:rv-tv=(2:ℤ)^j*rt x:=by
   have eq:=congrArg (ord x ∘ ext) gen
   dsimp only[Function.comp_apply] at eq
   rw[map_div₀,map_pow,AOi x (oe Rn) (oe d.B9m),Vj x (oe Wn),Nat.cast_pow,Nat.cast_ofNat] at eq
   exact eq
  have Md:i=0\/i=1:=by unfold i oM;split<;>omega
  have L7:c=0\/c=1:=by unfold c udQ;split<;>omega
  have q0:0<=qa x:=by unfold qa Q;rw[ucj];positivity
  have a0:0<=aa x:=by unfold aa a;rw[ucj];positivity
  have even:delta % 2=0:=by
   have P7:delta=2*(2*qa x+tv+i-3*c):=by unfold delta;linarith only[htv]
   rw[P7,Int.mul_emod_right]
  have kl:2*c-i<=kv:=by have h:=row.2.1;clear * - h MZ;omega
  have PR:odd x<=delta+i+c:=by have h:=row.1.2.2.2;clear * - h;unfold delta;omega
  have d0:0<=delta:=by have h:=row.1.2.2.1;clear * - h;unfold delta;omega
  have O:=ugV x (oe Wn) (df.symm ▸ oe dW)
  rw[df] at O
  have cases:2*qa x<=delta+4*c \/2*qa x-aa x<=delta/2+c \/
      aa x<=delta/2/\2*(rv-tv)=3*qa x+i-3*c-aa x-delta/2:=by
   have ds:=row.2.2.2.2
   change 2*qa x<=delta+4*c \/2*qa x-aa x<=delta/2+c \/aa x<=delta/2 at ds
   rcases ds with h|h|h
   .exact Or.inl h
   .exact Or.inr (Or.inl h)
   by_cases BVC:2*qa x<=delta+4*c
   .exact Or.inl BVC
   right;right
   have ZU:qa x+tv<kv:=by clear * - BVC htv kl L7;unfold delta at BVC;omega
   have dp:pv=qa x+tv:=by
    have e:ext d.polar=ext d.oA+ext Q*ext d.T:=by rw[pe,map_add,map_mul]
    have Lw:=Tp x (oe Qn) (oe d.B9m)
    unfold pv
    rw[e,add_comm]
    exact (uiJ x (mul_ne_zero (oe Qn) (oe d.B9m)) (oe Edt) (by simpa only[Lw] using ZU)).2.trans Lw
   exact ⟨h,by clear * - dp Mc htv;unfold delta;omega⟩
  have form:A2o x=delta+i-odd x+2*c:=by unfold A2o delta i c;ring
  have kp:0<(2:ℤ)^j:=by positivity
  have DFj:2*max 0 (-(rv-tv))<=A2o x:=by
   change 2*max 0 (-(rv-tv))<=ord x (ext u)+3*qa x+3*i-4*c-aa x%2
   have hi:2*c<=qa x:=row.2.2.1
   have ha:aa x<=2*qa x+i-2*c:=row.2.2.2.1
   have hz:6*c<=ord x (ext u)+3*qa x+2*i:=row.1.2.2.1
   have ho:aa x%2<=ord x (ext u)+3*qa x+3*i-5*c:=by
    have r:=row.1.2.2.2
    change 5*c+aa x%2<=ord x (ext u)+3*qa x+3*i at r
    clear * - r
    omega
   exact OK2 a0 Md L7 hi ha kl htv Mc tp hz (Eq.refl (rv-tv)) ho
  have Qw:2*(2:ℤ)^j*max 0 (-rt x)<=A2o x:=by
   rw[wr] at DFj
   by_cases AGG:0<=rt x
   .rw[max_eq_left (OB AGG),mul_zero]
    exact le_trans (by positivity) DFj
   .have hm:0<=-((2:ℤ)^j*rt x):=by exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (OB AGG))
    rw[max_eq_right hm,neg_mul_eq_mul_neg,<-mul_assoc] at DFj
    rw[max_eq_right (OB AGG)]
    exact DFj
  have HDf:rt x-rt x%2<=dt x:=O
  have Ag7: -A2o x<=(2:ℤ)^j*dt x:=by
    have tt: -2*max 0 (-rt x)<=dt x:=OB HDf
    have mm:=mul_le_mul_of_nonneg_left tt kp.le
    rw[show (2:ℤ)^j*(-2*max 0 (-rt x))= -(2*2^j*max 0 (-rt x)) by ring] at mm
    clear * - mm Qw
    omega
  have ja:ord x (ext J)=aa x:=by
    unfold J γ
    rw[map_mul,map_pow,Tp x (oe aN) (pow_ne_zero _ (oe gam)),Vj x (oe gam),uiZ,mul_zero,add_zero]
  have hs:η x=qa x-aa x-tv:=by
    unfold η H
    rw[map_div₀,AOi x (oe Qn) (oe (mul_ne_zero jn d.B9m)),
      map_mul,Tp x (oe jn) (oe d.B9m),ja]
    unfold qa tv
    ring
  have ys:(2:ℤ)^Kc*rr x=kv-aa x-2*tv:=by
    have e:=congrArg (ord x ∘ ext) yz
    dsimp only[Function.comp_apply,Ws] at e
    rw[map_div₀,AOi x (oe Edt) (oe (mul_ne_zero jn (pow_ne_zero _ d.B9m))),
      map_mul,map_pow,Tp x (oe jn) (pow_ne_zero _ (oe d.B9m)),Vj x (oe d.B9m),ja,
      map_pow,Vj x (oe zn),Nat.cast_pow,Nat.cast_ofNat] at e
    change kv-(aa x+2*tv)=(2:ℤ)^Kc*rr x at e
    linarith only[e]
  have M9:η x=3*qa x+i-aa x-delta/2-3*c:=by
    clear * - hs htv
    unfold delta
    omega
  have Q8:(2:ℤ)^Kc*rr x>=η x+2*qa x-delta-4*c:=by
    have add:=row.1.1
    change 6*c<=ord x (ext k)+ord x (ext u)+qa x+4*i at add
    clear * - add MZ htv ys hs L7
    unfold delta
    omega
  have ratio:2*qa x<=delta+4*c \/2*qa x-aa x<=delta/2+c \/
      aa x<=delta/2/\ η x=2*(2:ℤ)^j*rt x:=by
    rcases cases with g|g|⟨a0,r⟩
    . exact .inl g
    . exact .inr (.inl g)
    right;right
    refine ⟨a0,?_⟩
    rw[mul_assoc,<-wr,r];linarith only[M9]
  obtain ⟨l0,low,sub,ADd⟩:=N4 Md L7 a0 row.2.2.1 d0 even PR row.2.2.2.1
     M9 Q8 form (show 2*qa x-aa x+odd x=2*qa x-aa x+aa x%2 by rfl) ratio
  constructor
  . intro eu
    exact N9 (u:=rr x) kp l0 sub ADd Ag7 (OB HDf) (by rw[eu])
  . intro scale fde
    have MN:Ou (ext ABn)=ext AFP:=by rw[fde,uh8]
    have oo:=ugV x (oe zn) (MN.symm ▸ oe fn)
    rw[MN] at oo
    exact N8 (u:=rr x) kp (show 0<(2:ℤ)^Kc by positivity) scale l0 low
      (ADd.imp_right fun r=>⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.2⟩)
      Ag7 (OB HDf) rfl oo
 have qs:∑ x∈set,qa x=Mb Q:=ujZ Q Qn _ (by
   apply Finset.Subset.trans _ sub
   unfold K7
   exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have us:∑ x∈set,ord x (ext u)=Mb u:=ujZ u un _ (by
   apply Finset.Subset.trans _ sub
   unfold K7
   exact Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have ax:∑ x∈set,aa x=Mb a:=ujZ a aN _ (by
   apply Finset.Subset.trans _ sub
   unfold K7
   exact Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have fs:∑ x∈set,dt x=Mb F:=ujZ F dW _ (by
   apply Finset.Subset.trans _ sub
   unfold K7
   exact Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have js:=uo9 D Kw set ((Finset.subset_union_right.trans Finset.subset_union_right).trans sub)
 have slots:=umP D set
 have Ar7:∑ x∈set,odd x=z:=by
  have e:=unq jK (D.gj 2) D.ucc set
   ((Finset.subset_union_left.trans Finset.subset_union_right).trans sub)
  unfold z
  rw[e,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,aa,a]
  rw[ucj];clear * - x;omega
 have ss:∑ x∈set,A2o x<=
    Mb Q+Mb u+2*(q.natDegree:ℤ)+3*l-z-4*D.n3:=by
  unfold A2o
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,qs,us,js,Ar7]
  change (∑ x∈set,oM D x)<=l at slots
  have qd:Mb Q=(q.natDegree:ℤ):=AAJ _
  linarith only [slots,qd]
 have hs:∑ x∈set,η x=H₀:=(ujZ H hn _ (Finset.subset_union_left.trans Finset.subset_union_right)).trans heq
 have zs:∑ x∈set,rr x=Mb ABn:=ujZ ABn zn _
   (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 have ds:∑ x∈set,dv x=Mb AFP:=ujZ AFP fn _
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 have CE8:Mb Q=(q.natDegree:ℤ):=AAJ _
 have DRu:Mb a=((D.gj 2).natDegree:ℤ):=AAJ _
 rw[CE8] at qs
 rw[DRu] at ax
 rcases mode with ⟨eu,hh⟩|⟨scale,fd,hh⟩
 . left
   have tot:=Finset.sum_le_sum (s:=set) (fun x _=>(facts x).1 eu)
   simp only[mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,hs,qs,ax,zs,Ar7,fs] at tot
   unfold F at tot
   linarith only[ss,tot,hh,bound]
 . right
   have tot:=Finset.sum_le_sum (s:=set) (fun x _=>(facts x).2 scale fd)
   simp only[mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,qs,ax,ds,Ar7,fs] at tot
   unfold F at tot
   rw[heq] at hh
   linarith only[ss,tot,hh,bound]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem Mp {D:Mt} {s:Ra D} {p q r:K[X]}
  (d:EpO s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let t:=(D.Mg:ℤ)-5242874
  let l:ℤ:=(D.n0+D.n1:ℕ)
  let z:ℤ:=(uby.Px (D.gj 2)).natDegree
  let e:=Mb (KT q)+Mb (ud5 s q r)
  let ε:=max 0 (Mb (iV s)-wY)
  (q.natDegree:ℤ)<=t-1 ->
  2*(q.natDegree:ℤ)-t+2<=(D.gj 2).natDegree ->
  6*(D.n3:ℤ)<=e+2*t+2*l ->
  5*(D.n3:ℤ)+z<=e+2*(q.natDegree:ℤ)+3*l ->
  2*e+ε<=2*(q.natDegree:ℤ)+2*t-2097159 ->
  240000<=t ->2800<=4*t+3*l-z-1048576-4*D.n3:=by
 dsimp only
 intro AjB Eca AYb odd capε ht
 let t:=(D.Mg:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let z:ℤ:=(uby.Px (D.gj 2)).natDegree
 let e:=Mb (KT q)+Mb (ud5 s q r)
 let ε:=max 0 (Mb (iV s)-wY)
 let Q:ℤ:=q.natDegree
 let A:ℤ:=(D.gj 2).natDegree
 let v:ℤ:=D.n3
 let U:=4*t+3*l-z-1048576-4*v
 let L6:=e+2*Q+3*l-z-4*v
 let Dq:=t-Q
 let De:=2*t-1048576-e
 let B:=t-A-4+4*ε-4*Dq+2*De
 change Q<=t-1 at AjB
 change 2*Q-t+2<=A at Eca
 change 6*v<=e+2*t+2*l at AYb
 change 5*v+z<=e+2*Q+3*l at odd
 change 2*e+ε<=2*Q+2*t-2097159 at capε
 change 240000<=t at ht
 change 2800<=U
 by_contra! small
 have EMn:1<=Dq:=by unfold Dq;omega
 have ep:0<=ε:=le_max_left _ _
 have Q3:5<=De:=by unfold De Dq at*;omega
 have Q0:B<=10*De-10*Dq-30:=by unfold B De Dq;omega
 have hL:L6=U-De-2*Dq:=by unfold L6 U De Dq;ring
 have L0:0<=L6:=by unfold L6;omega
 have Qv:B<2097152:=by omega
 let M:=KT LY
 let H:=(D.f1.map KT).eval (iV s)
 let a:=KT (D.gj 2)
 let w:=d.R/d.T
 have aN:a≠0:=nz _ D.ucc
 have mn:M≠0:=Mn
 have md:Ou M=KT (C (LY.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have mDn:Ou M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr ue4.2.1)
 have mU:ord (0:K) (Ou M)=0:=by rw[md,AKm,rootMultiplicity_C,Nat.cast_zero]
 have hn:H≠0:=(u4a (0:K) aN mn d.B9m mDn mU d.normal).1
 have h:=H9U s hn
 change Mb H<=t+4194300+4*ε at h
 let K3:=w^4+M
 have he:H=(a*M^3*d.T^4)*K3:=by
  have eq:=(div_eq_iff aN).mp d.normal
  change H=((M^3*d.R^4+M^4*d.T^4)*a) at eq
  unfold K3 w
  rw[eq,div_pow]
  have tt:d.T^4≠0:=pow_ne_zero _ d.B9m
  rw[show a*M^3*d.T^4*(d.R^4/d.T^4+M)=a*M^3*(d.R^4+M*d.T^4) by
   rw[mul_add]
   have hr:d.T^4*(d.R^4/d.T^4)=d.R^4:=by rw[mul_comm,div_mul_cancel₀ _ tt]
   rw[mul_assoc (a*M^3),hr]
   ring]
  ring
 have xn:K3≠0:=fun ez=>hn (by rw[he,ez,mul_zero])
 have K8:Mb K3<=B:=by
  have eq:=congrArg Mb he
  rw[uc8 (mul_ne_zero (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ d.B9m)) xn,
    uc8 (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ d.B9m),
    uc8 aN (pow_ne_zero _ mn),udA mn,udA d.B9m] at eq
  have mdg:Mb M=2097152:=by unfold M;rw[AAJ,udu];rfl
  have Q1:Mb a=A:=AAJ _
  rw[mdg,Q1] at eq
  have un:ud5 s q r≠0:=ukT s p0 q r q2 r2
  have Qn:KT q≠0:=nz _ qn
  have ue:ud5 s q r=KT q*d.T^2:=by
   unfold ud5
   rw[add_comm,d.BIi]
   change (KT q*M^2*d.T^2)/M^2=_
   rw[show KT q*M^2*d.T^2=KT q*d.T^2*M^2 by ring,
     mul_div_cancel_right₀ _ (pow_ne_zero 2 mn)]
  have ed:e=2*Q+2*Mb d.T:=by
   unfold e
   rw[ue,uc8 Qn (pow_ne_zero _ d.B9m),udA d.B9m,AAJ]
   unfold Q
   ring
  clear * - eq h ed
  unfold B De Dq
  push_cast at eq ed
  omega
 have wd:Mb w=524288:=by
  have mdg:Mb M=2097152:=by unfold M;rw[AAJ,udu];rfl
  have wn:w≠0:=by
   intro z
   have XX:K3=M:=by unfold K3;rw[z,zero_pow (by decide),zero_add]
   rw[XX,mdg] at K8
   omega
  by_contra! e
  have neq:Mb (w^4)≠Mb M:=by rw[udA wn,mdg];push_cast;omega
  rcases lt_or_gt_of_ne neq with hlt|hlt
  .unfold K3 at K8
   rw[(usV (pow_ne_zero _ wn) mn hlt).2,mdg] at K8
   omega
  .unfold K3 at K8
   rw[add_comm,(usV mn (pow_ne_zero _ wn) hlt).2] at K8
   omega
 have wn:w≠0:=by
  intro zz
  rw[zz] at wd
  have UB:Mb (0:E)=0:=by simp[Mb]
  omega
 have Rn:d.R≠0:=fun zz=>wn (by unfold w;rw[zz,zero_div])
 obtain ⟨j,jl,W,dW,eq⟩:=OK3 w wn wd
 have Wn:W≠0:=fun zz=>dW (by rw[zz,umm])
 have MM:K3=W^(2^(j+2))+M:=by unfold K3;rw[eq,<-pow_mul,pow_add];rfl
 have deriv:=OJH W j B dW (MM ▸ xn) (MM ▸ K8)
 have ac:A<=t:=by
  have h:=D.uh3 2
  change (D.gj 2).natDegree<=D.Mg+1-5242875 at h
  unfold A t;omega
 let H₀:=Q-A-Mb d.T
 have hd:2*H₀=4*Q-2*A-e:=by
  have un:ud5 s q r≠0:=ukT s p0 q r q2 r2
  have Qn:KT q≠0:=nz _ qn
  have ue:ud5 s q r=KT q*d.T^2:=by
   unfold ud5
   rw[add_comm,d.BIi]
   change (KT q*M^2*d.T^2)/M^2=_
   rw[show KT q*M^2*d.T^2=KT q*d.T^2*M^2 by ring,
     mul_div_cancel_right₀ _ (pow_ne_zero 2 mn)]
  unfold H₀ e Q
  rw[ue,uc8 Qn (pow_ne_zero _ d.B9m),udA d.B9m,AAJ]
  push_cast
  ring
 obtain ⟨hhi,bh,KG⟩:=N2 (show 0<=z by unfold z;positivity)
   ht (show 0<=v by unfold v;positivity) ac Eca (show Dq=t-Q by rfl) EMn
   (show De=2*t-1048576-e by rfl) Q3 (show U=4*t+3*l-z-1048576-4*v by rfl)
   small AYb Q0 hL L0 hd
 apply KG
 exact N5 d p0 bn qn p2 q2 r2 Kw ADn Rn W j B Wn eq dW deriv wd H₀ rfl bh hhi
structure OZv (t n m v z ZJ:ℤ) where
  k:ℤ
  e:ℤ
  width:t+2*(n+m)<531403
  first:6*v<=k+e+4*(n+m)
  pair:4*v+2*z<=k+e+6*(n+m)
  second:5*v+z<=k+e+5*(n+m)
  upper:k+e<=4*t-1047000
  AYb:6*v<=e+2*t+2*(n+m)
  odd:5*v+z<=e+2*t+3*(n+m)
  TGb:1000000*t+2436490*n+1218181*m-1087331*v-67688*z<299336000000
  TGk:1000000*t+2490636*n+1245221*m-1108016*v-63613*z<301874000000
  TGv:1000000*t+2157363*n+1078506*m-1072975*v-131578*z<280138000000
  ef:1000000*t+1978040*n+988800*m-987960*v-163660*z<274041000000
  AA0:4*ZJ<=t+2*(k+e+4*(n+m)-6*v)
  US:k+5<=2*t
  kl: -2*(n+m)<=k
  BOJ:e<=2*t-1048576
  gate:t<240000 \/2800<=4*t+3*(n+m)-z-1048576-4*v
def IaP (D:Mt):Prop:=
  Nonempty (OZv ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3
   (uby.Px (D.gj 2)).natDegree (ujU D).card)/\ D.gj 1≠0/\
   ∀ j∈ujU D,2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) \/
      2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)
private theorem upper {D:Mt} (S:Ra D)
  (q r:K[X]) (qn:q≠0) (un:ud5 S q r≠0)
  (Hpd:2*(r.natDegree:ℤ)+max 0 (Mb (iV S)-wY)<=2*((D.Mg:ℤ)-5242874)+6291449)
  (Lg:(q.natDegree:ℤ)<=(D.Mg:ℤ)-5242874-1)
  (LP:max 0 (Mb (iV S)-wY)<=1050140)
  (k l:ℤ) (kl: -2*l<=k)
  (US:k+max 0 (Mb (iV S)-wY)+5<=2*((D.Mg:ℤ)-5242874)):
  k+Mb (KT q*ud5 S q r)<=4*((D.Mg:ℤ)-5242874)-1047000/\
  (k+Mb (KT q*ud5 S q r)<=6*((D.Mg:ℤ)-5242874)+2*l-2097152 \/
   (Mb (KT q*ud5 S q r)<=2*((D.Mg:ℤ)-5242874)-1048576/\
   2*Mb (KT q*ud5 S q r)+max 0 (Mb (iV S)-wY)<=
    2*(q.natDegree:ℤ)+2*((D.Mg:ℤ)-5242874)-2097159)):=by
 let v:=iV S
 let p:=KT r+KT q*v^2
 have pn:p≠0:=fun z=>un (by change p/(KT LY)^2=0;rw[z,zero_div])
 have de:Mb (KT q*ud5 S q r)=
   (q.natDegree:ℤ)+Mb p-4194304:=by
  rw[uc8 (nz _ qn) un,AAJ]
  change (q.natDegree:ℤ)+Mb (p/(KT LY)^2)=_
  rw[ufz pn (pow_ne_zero _ Mn),udA Mn,AAJ,udu]
  norm_num
  ring
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 have hp:Mb p<=r.natDegree \/
   Mb p<=q.natDegree+2*Mb v:=by
  by_cases vn:v=0
  .left
   unfold p
   rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,AAJ]
  .have h:=ukm pn
   change Mb p<=max (Mb (KT r)) (Mb (KT q*v^2)) at h
   rw[AAJ,uc8 (nz _ qn) (pow_ne_zero _ vn),
    AAJ,udA vn] at h
   exact le_max_iff.mp h
 rcases hp with first|second
 .have ep:=le_max_left (0:ℤ) (Mb (iV S)-wY)
  refine ⟨?_,Or.inr ⟨?_,?_⟩⟩<;>linarith only[US,first,Hpd,Lg,nn,ep]
 .have ep:=le_max_right (0:ℤ) (Mb v-wY)
  change k+max 0 (Mb v-wY)+5<=2*((D.Mg:ℤ)-5242874) at US
  change max 0 (Mb v-wY)<=1050140 at LP
  refine ⟨?_,Or.inl ?_⟩<;>linarith only[second,Lg,US,ep,LP,nn,kl]
theorem STf {D:Mt} {s:Ra D} {p q r:K[X]}
  (d:EpO s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Kw:∀ i,D.k i<=3)
  (BCL:(uby.Px (D.gj 2)).natDegree<=D.Mg+1-5242875)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403):
  D.Mg<=5671550 ->
  1000000*((D.Mg:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-
    163660*((uby.Px (D.gj 2)).natDegree:ℤ)<274041000000 ->
  ujH D\/IaP D:=by
 intro wt noEF
 let a:=KT (D.gj 2)
 let k:=udG p q r
 let u:=ud5 s q r
 let Q:=KT q
 let ADK:=((D.gj 2).map jK).roots.toFinset
 let set:=(support (ext Q) ∪ (support (ext k) ∪ support (ext u))) ∪
   (support (ext a) ∪ (ADK ∪ uil D))
 have kn:=ukF s p q r p2 q2 r2
 have un:=ukT s p0 q r q2 r2
 have cs:support (ext k) ∪ support (ext u) ⊆ set:=
  Finset.subset_union_right.trans Finset.subset_union_left
 have ks:=ujZ k kn set (Finset.subset_union_left.trans cs)
 have us:=ujZ u un set (Finset.subset_union_right.trans cs)
 have qs:=ujZ Q (nz _ qn) set (Finset.subset_union_left.trans Finset.subset_union_left)
 have co:ADK ∪ uil D ⊆ set:=
  Finset.subset_union_right.trans Finset.subset_union_right
 have three:=uo9 D Kw set (Finset.subset_union_right.trans co)
 have slots:=umP D set
 let z:ℤ:=(uby.Px (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have Ar7:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   (Finset.subset_union_left.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[ucj];omega
 have row (x:L):=M5q d p0 bn qn p2 q2 r2 Kw ADn x
 have pair (x:L):4*udQ D x+2*odd x<=
    ord x (ext k)+ord x (ext u)+ord x (ext Q)+6*oM D x:=by
  exact Po _ _ _ (ord x (ext a)) (by unfold oM;split<;>decide)
    (by unfold udQ;split<;>decide) (M8 d kn un (nz _ qn) x) (row x).2.1
 let Kj:=(ujU D).map uh4
 have aroot (j:I) (hj:j∈ujU D):
    jK (BinaryIRSProfile.domain j)∈ADK:=by
  apply Multiset.mem_toFinset.mpr
  exact (mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr D.ucc)).mpr (by
    change eval (jK (BinaryIRSProfile.domain j)) ((D.gj 2).map jK)=0
    rw[eval_map_apply,(Finset.mem_filter.mp hj).2.2,map_zero])
 have es:Kj⊆set:=by
  intro x hx
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx
  exact co (Finset.mem_union_left _ (aroot j hj))
 have extra (x:L):(if x∈Kj then (4:ℤ) else 0)<=
    ord x (ext a)+2*(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*oM D x-
      6*udQ D x):=by
  split
  next hx=>
   obtain ⟨j,hj,ix⟩:=Finset.mem_map.mp hx
   exact (M5 d p0 bn qn p2 q2 r2 Kw ADn x j ix.symm hj).1
  next=>
   have aa:0<=ord x (ext a):=by dsimp only[a];rw[ucj];positivity
   exact add_nonneg aa (mul_nonneg (by decide) (sub_nonneg.mpr (row x).1))
 have ax:=ujZ a (nz _ D.ucc) set
  (Finset.subset_union_left.trans Finset.subset_union_right)
 have mass:=Finset.sum_le_sum (s:=set) (fun x _=>extra x)
 rw[<-Finset.sum_filter,show set.filter (fun x=>x∈Kj)=Kj from
   Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr es),Finset.sum_const,
   nsmul_eq_mul,show Kj.card=(ujU D).card from Finset.card_map _] at mass
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,ax,ks,us,qs,three] at mass
 have A4H (j:I) (hj:j∈ujU D):
    2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) \/
    2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j):=
  (M5 d p0 bn qn p2 q2 r2 Kw ADn _ j rfl hj).2
 have joint:=Finset.sum_le_sum (s:=set) (fun x _=>pair x)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ks,us,qs,three,Ar7] at joint
 have h:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).1)
 have AM1:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).2.1)
 have BNz:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).2.2.1)
 have Dru:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).2.2.2)
 change (∑ x∈set,6*udQ D x)<=
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*oM D x) at h
 change (∑ x∈set,(5*udQ D x+odd x))<=
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+5*oM D x) at AM1
 change (∑ x∈set,6*udQ D x)<=
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+2*oM D x) at BNz
 change (∑ x∈set,(5*udQ D x+odd x))<=
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+3*oM D x) at Dru
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ks,us,qs,three,Ar7] at h AM1 BNz Dru
 let t:=(D.Mg:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (Mb (iV s)-wY)
 have w:(wY:ℤ)=1048575:=by decide
 have kc:Mb k+ε+5<=2*t:=by
  have hk:=u4z s kn p2 q2 r2
  change Mb k+ε+5<=2*((D.Mg:ℤ)+1-5242875) at hk
  unfold t;linarith only[hk]
 have ep:ε<=1050140:=by
  have hk: -2*((D.n0+D.n1:ℕ):ℤ)<=Mb k:=Jht s p q r p2 q2 r2
  change D.Mg+1-5242875+2*(D.n0+D.n1)<531403 at width
  unfold t at kc
  clear * - kc hk width wt;omega
 have qc:(q.natDegree:ℤ)<=t-1:=by
  have hq:=M8L bn qn d.HUt
  have ha:=D.uh3 2
  have hb:=D.uh3 1
  have lo:=D.ARc
  change 5242875<=D.Mg+1 at lo
  change (D.gj 2).natDegree<=D.Mg+1-5242875 at ha
  change (D.gj 1).natDegree<=D.Mg+1-3145725 at hb
  unfold t;clear * - hq ha hb lo;omega
 have rc:2*(r.natDegree:ℤ)+ε<=2*t+6291449:=by
  by_cases rn:r=0
  . rw[rn,natDegree_zero,Nat.cast_zero]
    have lo:=D.ARc
    change 5242875<=D.Mg+1 at lo
    unfold t;omega
  . have rr:=u2V s 1 0 r rn r2
    change 2*(r.natDegree:ℤ)+ε<=2*(D.Mg:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at rr
    unfold t;omega
 have hi:=upper s q r qn un rc qc ep
  (Mb k) l (Jht s p q r p2 q2 r2) kc
 have hu:Mb k+(Mb Q+Mb u)<=4*t-1047000:=by
  rw[uc8 (nz _ qn) un] at hi;exact hi.1
 change (∑ x∈set,oM D x)<=l at slots
 rw[uc8 (nz _ qn) un] at hi
 have ql:Mb Q<=t:=by unfold Q;rw[AAJ];omega
 have hz:z<=t:=by
  have lo:=D.ARc
  change 5242875<=D.Mg+1 at lo
  unfold z t;clear * - BCL lo;omega
 by_cases matchCross:299336*1000000<=1000000*t+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*z
 .exact Or.inl (Or.inl matchCross)
 by_cases matchLead:301874*1000000<=1000000*t+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-1108016*(D.n3:ℤ)-63613*z
 .exact Or.inl (Or.inr (Or.inl matchLead))
 by_cases matchLow:280138*1000000<=1000000*t+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-1072975*(D.n3:ℤ)-131578*z
 . left
   right;right;left
   exact le_trans matchLow (le_add_of_nonneg_right (by positivity))
 right
 have NL:Mb a<=t:=by
  have ha:=D.uh3 2
  have lo:=D.ARc
  change 5242875<=D.Mg+1 at lo
  change (D.gj 2).natDegree<=D.Mg+1-5242875 at ha
  unfold a t;rw[AAJ];omega
 have AA0:4*((ujU D).card:ℤ)<=t+2*(Mb k+
     (Mb Q+Mb u)+4*l-6*D.n3):=by
  linarith only [mass,NL,slots]
 have first:6*(D.n3:ℤ)<=Mb k+(Mb Q+Mb u)+4*l:=by
  linarith only[h,slots]
 have both:4*(D.n3:ℤ)+2*z<=Mb k+(Mb Q+Mb u)+6*l:=by
  linarith only[joint,slots]
 have second:5*(D.n3:ℤ)+z<=Mb k+(Mb Q+Mb u)+5*l:=by
  linarith only[AM1,slots]
 have AYb:6*(D.n3:ℤ)<=Mb Q+Mb u+2*t+2*l:=by
  linarith only[BNz,slots,ql]
 have odd:5*(D.n3:ℤ)+z<=Mb Q+Mb u+2*(q.natDegree:ℤ)+3*l:=by
  have qd:Mb Q=(q.natDegree:ℤ):=AAJ _
  linarith only[Dru,slots,qd]
 have Ls:5*(D.n3:ℤ)+z<=Mb Q+Mb u+2*t+3*l:=by
  linarith only[odd,qc]
 have wd:t+2*l<531403:=by unfold t l;norm_num[wY] at width;omega
 have kl: -2*l<=Mb k:=Jht s p q r p2 q2 r2
 have kk:Mb k+5<=2*t:=by
  have base:0<=ε:=le_max_left _ _
  linarith only[kc,base]
 rcases hi.2 with left|⟨BOJ,tightR⟩
 . exfalso
   change Mb k+(Mb Q+Mb u)<=6*t+2*l-2097152 at left
   change 1000000*t+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*z<274041000000 at noEF
   have ln:l=(D.n0:ℤ)+(D.n1:ℤ):=Nat.cast_add _ _
   have nn:0<=(D.n0:ℤ):=Int.natCast_nonneg _
   linarith only[left,wd,first,second,lt_of_not_ge matchCross,noEF,nn,ln]
 have ac:2*(q.natDegree:ℤ)-t+2<=(D.gj 2).natDegree:=by
  have hq:=M8L bn qn d.HUt
  have hb:=D.uh3 1
  change (D.gj 1).natDegree<=D.Mg+1-3145725 at hb
  have lo:=D.ARc
  change 5242875<=D.Mg+1 at lo
  unfold t;clear * - hq hb lo;omega
 have gate:t<240000\/2800<=4*t+3*l-z-1048576-4*D.n3:=by
  by_cases ht:t<240000
  . exact Or.inl ht
  . exact Or.inr (Mp d p0 bn qn p2 q2 r2 Kw ADn qc ac AYb odd tightR (le_of_not_gt ht))
 have ln:l=(D.n0:ℤ)+(D.n1:ℤ):=Nat.cast_add _ _
 rw[ln] at wd first both second AYb Ls AA0 kl gate
 exact ⟨⟨⟨Mb k,Mb Q+Mb u,wd,first,both,second,hu,AYb,Ls,
  lt_of_not_ge matchCross,lt_of_not_ge matchLead,lt_of_not_ge matchLow,noEF,AA0,kk,kl,BOJ,gate⟩⟩,bn,A4H⟩
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.uxZ
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucZ ucK
open udD (VJ)
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (VF)
open ucB (KT iV)
section
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
variable {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K}
private theorem N1 (Wv:ANY f)
  (d:yK f z (P z) (Az z))
  (Sk:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531402)
  (short:1250*(2*count f.k 0+count f.k 1)<=318000000+1250*count f.k 3):
  count f.k 0+count f.k 1<=262535:=by
 have ON (i:I) (hi:i∈three f):(Polynomial.X-C (BinaryIRSProfile.domain i))^1∣d.D.gj 2:=by
  have eq:f.k i=3:=(Finset.mem_filter.mp hi).2
  rw[<-d.orders] at eq
  exact (pow_dvd_pow _ (by omega:1<=2*d.D.k i-5)).trans (d.D.utB i)
 have roots:=utE (three f) BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
   (d.D.gj 2) d.D.ucc (fun _=>1) ON
 have th:(three f).card=count f.k 3:=rfl
 have cnt:(three f).card=∑ _i∈three f,(1:ℕ):=by simp
 rw[<-cnt,th] at roots
 have hi:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.Mg+1-5242875 at hi
 rw[d.weight] at hi
 have lo:=Wv.lower
 clear * - Sk short roots hi lo
 lia
theorem SX6 (hq:q=1\/q=2) (Wv:ANY f)
  (CiD:ujF.CLg f)
  (DAY:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317876000+1210*count f.k 3)
  (Sk:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531402)
  (Rl:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (d:yK f z (P z) (Az z)) (low:A0F d)
  (s:Ra d.D) (p0:s.P0=0)
  {p Q r:K[X]} (data:A0x s p Q r) (G:CCg d.D p Q r)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (ASX:(Px (d.D.gj 2)).natDegree=den.natDegree) (no:¬ufn.vA.other d.D):
  AFe Kc Kl q S P Az (uhT q):=by
 have ev:=uqZ Wv
 have Kw (i:I):f.k i<=3:=d.orders ▸ low.Ajd i
 have AET:=ueQ d Kw
 have width:d.D.Mg+1-5*wY+2*(d.D.n0+d.D.n1)<531403:=by
  rw[d.weight,AET.1,AET.2.1]
  norm_num[wY]
  omega
 have Ajc:(three f).card=count f.k 3:=rfl
 have triples:count f.k 3<=96471:=by clear * - Ajc ev;omega
 have small:=N1 Wv d Sk (OB DAY)
 exact ufn.RjJ hq f Wv.lower Wv.A2j
  Wv.height Kw DAY Sk Rl (OB ev) CiD small
  (OB ev) (Ajc.symm ▸ triples) den red S P Az native O1 d s p0
  (Mry s G.middle width) data G ASX no
end
section
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
variable {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K}
theorem Sfy {p:K[X]} {a:Finset I}
    (d:yK f z p a):ucl.uo7 d.D=une.uo7 f:=by
 ext i
 simp only [ucl.uo7,une.uo7,Finset.mem_filter,d.orders,
    d.CiL i,d.Dmo i 3 (Or.inl rfl),d.Dmo i 5 (Or.inr rfl),d.LEw i]
theorem SUA {p:K[X]} {a:Finset I}
    (d:yK f z p a):ucl.u2S d.D=une.ones f:=by
 ext i
 rw[ucl.u2S,une.ones,Finset.mem_filter,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,ne_eq,d.CiL i,d.Dmo i 5 (.inr rfl)]
 by_cases na:ueK.yY f i
 .simp [na]
 .rw [d.LFT i na]
theorem SYj (hq:q=1\/q=2) (Wv:ANY f)
  (gate:CLg f)
  (Sk:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531402)
  (Rl:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (d:yK f z (P z) (Az z)) (low:A0F d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (ASX:(Px (d.D.gj 2)).natDegree=den.natDegree)
  (clean:uqb.IZj f z)
  (ready:uiU.A8R f S) (hzS:z∈S)
  (row:ujH d.D):
  AFe Kc Kl q S P Az (uhT q):=by
 have ev:=uqZ Wv
 have Kw (i:I):f.k i<=3:=d.orders ▸ low.Ajd i
 have AET:=ueQ d Kw
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=Wv.A2j
 have Ajc:(three f).card=count f.k 3:=rfl
 have capReady (hE:K[X][X]) (K2:uiU.Gate f.F hE (ucK.UT q f.F)):
   hE.natDegree+5242874<=f.WF:=by
  let aa:=uiU.cf f.F 1 4
  have an:aa≠0:=by
   unfold aa uiU.cf
   rw[<-f.Uu,coeff_natDegree]
   apply leadingCoeff_ne_zero.mpr
   intro z73
   have qu:=f.Uu
   rw[z73,natDegree_zero] at qu
   exact (by decide:(0:ℕ) ≠ 4) qu
  have RK:hE.natDegree<=aa.natDegree:=natDegree_le_of_dvd (K2.all 4) an
  have bound:aa.natDegree+4*1048575+1048574<=f.WF:=
   (ug4 _ _ _).mp f.fw.le 1 4 aa.natDegree
     (by change aa.coeff _≠0;rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr an)
  omega
 unfold CLg at gate
 unfold ujH at row
 rw[d.weight,AET.1,AET.2.1,AET.2.2.2,ASX,<-ucu.uss d] at row
 rcases H9W hq Wv Sk Rl native O1 Kw den red with RA|saved
 .exact RA
 rcases row with row | row | row | row | row | row | row | row | row | (row | row | row | row | row | row | row | row | row | row | row) | (row | row | row | row | row | row | row)
 .have pass:=uAQU.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAQU.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAYU.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAYU.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAQX.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by lia) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAQX.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAQb.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAQb.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAQY.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by lia) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAQY.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAQZ.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by lia) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAQZ.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAYX.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by lia) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAYX.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAC1.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAC1.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAQa.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by lia) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAQa.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uACy.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uACy.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAC0.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAC0.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAYW.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAYW.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAQP.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAQP.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAQN.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAQN.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAQO.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAQO.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAQM.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAQM.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAQL.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAQL.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAQe.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAQe.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAYb.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAYb.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAC2.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAC2.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAYV.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAYV.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .have pass:=uAYZ.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAYZ.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .rw[u52.G3E d] at row
  have pass:=u52.AQ4 q hq _ _ _ _ (VF f) _ (oX f).card (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) (u52.JsG f) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   u52.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .rw[uAC4.G3E d] at row
  have pass:=uAC4.AQ4 q hq _ _ _ _ (VF f) _ (oX f).card (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) (uAC4.JsG f) row
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
   uAC4.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
 .rw[u52.G3E d,SUA d,Sfy d] at row
  rcases row with row | row
  .obtain ⟨small,A9C,vK,MG⟩:=row
   have size:(une.extra f).card<=51000:=by
    rw[une.DZX]
    have:=une.EGg f
    omega
   obtain ⟨hE,K2,hd,safe⟩:=ready
   have oc:((uiU.Bmr d.D).card:ℤ)<=hE.natDegree:=
     Int.ofNat_le.mpr (uiU.FmD d (safe z hzS).1 (safe z hzS).2)
   have mm:(une.ones f).card<=51000:=by
     rw[une.DZX] at size;clear * - size;omega
   have A8S:=capReady hE K2
   have K6:7296*(une.extra f).card+320*hE.natDegree<=450000000:=by
    rw[une.DZX]
    have:=une.EGg f
    omega
   have L9:=K6
   rw[une.DZX] at L9
   have pass:=une.AQ4 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) den.natDegree (oX f).card (une.ones f).card (une.uo7 f).card hE.natDegree
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast mm) (by exact_mod_cast hd) (by omega)
    (by linarith only[vK,oc]) (by linarith only[MG,oc])
   obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
    une.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 size hE K2 hd K6 (fun z hz=>(safe z hz).1) pass
   refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
   unfold uhT ASq ASp
   omega
  .obtain ⟨small,A9C,vK,MG⟩:=row
   have size:(une.extra f).card<=51000:=by
    rw[une.DZX]
    have:=une.EGg f
    omega
   obtain ⟨hE,K2,hd,safe⟩:=ready
   have oc:((uiU.Bmr d.D).card:ℤ)<=hE.natDegree:=
     Int.ofNat_le.mpr (uiU.FmD d (safe z hzS).1 (safe z hzS).2)
   have mm:(une.ones f).card<=51000:=by
     rw[une.DZX] at size;clear * - size;omega
   have A8S:=capReady hE K2
   have K6:7296*(une.extra f).card+600*hE.natDegree<=450000000:=by
    rw[une.DZX]
    have:=une.EGg f
    omega
   have L9:=K6
   rw[une.DZX] at L9
   rcases MG with MG | ⟨tight77,back77⟩
   .have pass:=une.HSO q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) den.natDegree (oX f).card (une.ones f).card (une.uo7 f).card hE.natDegree
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast mm) (by exact_mod_cast hd) (OB A8S) (by omega)
     (by linarith only[vK,oc]) (by linarith only[MG,oc])
    obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
     une.HhB hq f Wv Kw upper (by omega) den red S P Az native O1 size hE K2 hd K6 (fun z hz=>(safe z hz).1) pass
    refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
    unfold uhT ASq ASp
    omega
   .by_cases lo77:7296*(une.extra f).card+600*hE.natDegree<=170000000
    .have Id1:=lo77
     rw[une.DZX] at Id1
     have pass:=une.LowCost77.HSO q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) den.natDegree (oX f).card (une.ones f).card (une.uo7 f).card hE.natDegree
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast mm) (by exact_mod_cast hd) (OB A8S) (by omega)
      (by linarith only[vK,oc]) (by linarith only[tight77,oc])
     obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
      une.LowCost77.HhB hq f Wv Kw upper (by omega) den red S P Az native O1 size hE K2 hd lo77 (fun z hz=>(safe z hz).1) pass
     refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
     unfold uhT ASq ASp
     omega
    .have L8:=lt_of_not_ge lo77
     rw[une.DZX] at L8
     zify at L8
     have pass:=une.HSO q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) den.natDegree (oX f).card (une.ones f).card (une.uo7 f).card hE.natDegree
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast mm) (by exact_mod_cast hd) (OB A8S) (by omega)
      (by linarith only[vK,oc]) (by linarith only[back77,L8])
     obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
      une.HhB hq f Wv Kw upper (by omega) den red S P Az native O1 size hE K2 hd K6 (fun z hz=>(safe z hz).1) pass
     refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
     unfold uhT ASq ASp
     omega
 .rw[u52.G3E d] at row
  rcases row with ⟨small,vK,MG⟩ | ⟨small,line76,vK,MG⟩ | ⟨small,line78,vK,low,high⟩ | ⟨small,line76,vK,MG⟩ | ⟨small,line76,vK,MG⟩
  .have pass:=u1U.AQ4 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) den.natDegree (oX f).card
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by omega) (by linarith only[vK]) (by linarith only[MG])
   obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
    u1U.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 (by omega) pass
   refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
   unfold uhT ASq ASp
   omega
  .obtain ⟨hE,K2,hd,safe⟩:=ready
   have oc:((uiU.Bmr d.D).card:ℤ)<=hE.natDegree:=
     Int.ofNat_le.mpr (uiU.FmD d (safe z hzS).1 (safe z hzS).2)
   have A8S:=capReady hE K2
   have P8:2702*(oX f).card+600*hE.natDegree<=270000000:=by
    clear * - A8S line76
    omega
   have pass:=u1U.EVs q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
    (count f.k 3) (VF f) den.natDegree (oX f).card hE.natDegree
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by lia)
    (Int.natCast_nonneg _) (by linarith only[vK]) (by linarith only[MG,oc])
   obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
    u1U.Eap hq f Wv Kw upper (by omega) den red S P Az native O1 (by lia)
      hE K2 hd P8 (fun z hz=>(safe z hz).1) pass
   refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
   unfold uhT ASq ASp
   exact OB hq
  .obtain ⟨hE,K2,hd,safe⟩:=ready
   have oc:((uiU.Bmr d.D).card:ℤ)<=hE.natDegree:=
     Int.ofNat_le.mpr (uiU.FmD d (safe z hzS).1 (safe z hzS).2)
   have A8S:=capReady hE K2
   have P9:744*(oX f).card+338*hE.natDegree<=150000000:=by
    clear * - A8S line78
    omega
   by_cases AQr:744*(oX f).card+338*hE.natDegree<=47000000
   .have pass:=u1U.A78.Lo.EVs q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
     (count f.k 3) (VF f) den.natDegree (oX f).card hE.natDegree
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by lia)
     (Int.natCast_nonneg _) (by linarith only[vK,oc]) (by linarith only[low,oc])
    obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
     u1U.A78.Lo.Eap hq f Wv Kw upper (by omega) den red S P Az native O1 (by lia)
       hE K2 hd AQr (fun z hz=>(safe z hz).1) pass
    refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
    unfold uhT ASq ASp
    exact OB hq
   .have pass:=u1U.A78.Hi.EVs q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
     (count f.k 3) (VF f) den.natDegree (oX f).card hE.natDegree
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by lia)
     (Int.natCast_nonneg _) (by linarith only[vK,oc]) (OB AQr) (by linarith only[high])
    obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
     u1U.A78.Hi.Eap hq f Wv Kw upper (by omega) den red S P Az native O1 (by lia)
       hE K2 hd P9 (fun z hz=>(safe z hz).1) pass
    refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
    unfold uhT ASq ASp
    exact OB hq
  .obtain ⟨hE,K2,hd,safe⟩:=ready
   have oc:((uiU.Bmr d.D).card:ℤ)<=hE.natDegree:=
     Int.ofNat_le.mpr (uiU.FmD d (safe z hzS).1 (safe z hzS).2)
   have A8S:=capReady hE K2
   have Nr:2758*(oX f).card+0*hE.natDegree<=19000000:=by
    clear * - A8S line76
    omega
   have pass:=u1U.C216.Lo.EVs q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
    (count f.k 3) (VF f) den.natDegree (oX f).card hE.natDegree
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by lia)
    (Int.natCast_nonneg _) (by linarith only[vK]) (by linarith only[MG,oc])
   obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
    u1U.C216.Lo.Eap hq f Wv Kw upper (by omega) den red S P Az native O1 (by lia)
      hE K2 hd Nr (fun z hz=>(safe z hz).1) pass
   refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
   unfold uhT ASq ASp
   exact OB hq
  .obtain ⟨hE,K2,hd,safe⟩:=ready
   have oc:((uiU.Bmr d.D).card:ℤ)<=hE.natDegree:=
     Int.ofNat_le.mpr (uiU.FmD d (safe z hzS).1 (safe z hzS).2)
   have A8S:=capReady hE K2
   have Nt:22*(oX f).card+250*hE.natDegree<=89600000:=by
    clear * - A8S line76
    omega
   have pass:=u1U.C226.Lo.EVs q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
    (count f.k 3) (VF f) den.natDegree (oX f).card hE.natDegree
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by lia)
    (Int.natCast_nonneg _) (by linarith only[vK,oc]) (by linarith only[MG,oc])
   obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
    u1U.C226.Lo.Eap hq f Wv Kw upper (by omega) den red S P Az native O1 (by lia)
      hE K2 hd Nt (fun z hz=>(safe z hz).1) pass
   refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
   unfold uhT ASq ASp
   exact OB hq
 .rcases row with row|FLe
  .obtain ⟨vK,MG⟩:=row
   have thin:=Finset.card_le_card (uu8.uoc f)
   rw[uu8.ud4] at thin
   have small:(oX f).card<=289412:=by lia
   have pass:=uu8.AQ4 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) den.natDegree (oX f).card
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by omega) (by omega) (by omega)
    (by have Dbr:=vK (by omega);linarith only[Dbr]) (by linarith only[MG])
   obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
    uu8.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 small pass
   refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
   unfold uhT ASq ASp
   omega
  have thin:=Finset.card_le_card (uu8.uoc f)
  rw[uu8.ud4] at thin
  have small:(oX f).card<=289412:=by omega
  have rr:=FLe (by omega)
  have FV8:AFe Kc Kl q S P Az (5939900000000000000*q+2097152*(42*q)):=by
   by_cases hh:ucK.UT q f.F<=37*q
   .have pass:=ut2.AQ4 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) den.natDegree (oX f).card
     (Int.natCast_nonneg _) (by have lo:=Wv.lower;omega) rr
    exact ut2.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 small hh pass
   exact uAnu.KX hq f Wv Kw (by omega) rr.1 S P Az native
  obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=FV8
  refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
  unfold uhT ASq ASp
  omega
end
section
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ufn
open BetaKernel.NativeTypes in
private theorem Py {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
 {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az):
 (ujU d.D).card<=(umK f).card+(Px (d.D.gj 2)).natDegree:=by
 let D:=d.D
 let L:=AlgebraicClosure K
 let g:=algebraMap K L
 let p:=(D.gj 2).map g
 let U:=ujU D
 let V:=U \ umK f
 let S:=V.map uh4
 have sub:S⊆p.roots.toFinset:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  apply Multiset.mem_toFinset.mpr
  have nz:p≠0:=(Polynomial.map_ne_zero_iff g.injective).mpr D.ucc
  apply (mem_roots nz).mpr
  change eval (g (BinaryIRSProfile.domain i)) ((D.gj 2).map g)=0
  rw[eval_map_apply,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.2,map_zero]
 have bound:S.card<=∑x∈S,p.rootMultiplicity x%2:=by
  rw[show S.card=(∑ _x∈S,(1:ℕ)) by simp]
  apply Finset.sum_le_sum
  intro x hx
  have pos:p.rootMultiplicity x>0:=by
   rw[<-count_roots];exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (sub hx))
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have ht:=(Finset.mem_sdiff.mp hi).1
  have AUr:=(Finset.mem_sdiff.mp hi).2
  have hole:¬2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
   intro n
   apply AUr
   change i∈ujU d.D at ht
   rw[urY] at ht
   obtain ⟨two,ex⟩:=(Finset.mem_filter.mp ht).2
   exact Finset.mem_union_left _ (M1Y d i (by rw[<-d.orders];exact two) ((d.CiL i).mp ex) n)
  unfold p at pos ⊢
  rw[show uh4 i=g (BinaryIRSProfile.domain i) from rfl,
    <-eq_rootMultiplicity_map g.injective] at pos ⊢
  clear * - pos hole
  omega
 have eq:=unq g (D.gj 2) D.ucc p.roots.toFinset
  (Finset.Subset.refl _)
 have low:V.card<=(Px (D.gj 2)).natDegree:=by
  rw[eq,<-show S.card=V.card from Finset.card_map _]
  exact bound.trans (Finset.sum_le_sum_of_subset sub)
 have partition:U.card=V.card+(U ∩ umK f).card:=(Finset.card_sdiff_add_card_inter U (umK f)).symm
 have lr:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=U) (s₂:=umK f)))
 change U.card<=(umK f).card+(Px (D.gj 2)).natDegree
 omega
variable {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
variable {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K}
private theorem N0 {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az):
  (uoD f).card<=(ujU d.D).card+count f.k 1:=by
 have deep:(oX f).card<=(ujU d.D).card:=by
  apply Finset.card_le_card
  rw[urY]
  intro i hi
  obtain ⟨ord,ex,_⟩:=ukj.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ ord,(d.CiL i).mpr ex⟩
 have Ccq:(Ccd f).card<=count f.k 1:=by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp hi).1⟩
 rw[M46]
 refine (min_le_right _ _).trans (Finset.card_union_le _ _ |>.trans ?_)
 exact Nat.add_le_add deep Ccq
private theorem LL {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az) (Kw:∀ i,d.D.k i<=3):
  let D:=d.D
  VJ D.Mg D.k D.Az<=
    (D.Mg:ℤ)-5242874+4*(D.n0:ℤ)+2*(D.n1:ℤ)-2*(D.n3:ℤ)-235680:=by
 dsimp only
 let D:=d.D
 change VJ D.Mg D.k D.Az<=(D.Mg:ℤ)-5242874+4*(D.n0:ℤ)+2*(D.n1:ℤ)-2*(D.n3:ℤ)-235680
 have a3:D.a3=D.n3:=by
  unfold Mt.a3 Mt.n3
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_iff_right_iff_imp]
  exact fun h=>d.BO1 i (Nat.le_antisymm (Kw i) h)
 have h:1476660<=D.Az.card:=(by decide:1476660<=ubx.A).trans D.A5a
 have a:=D.u9z
 have b:=D.Foi.1
 have c:=D.Foi.2.1
 rw[FDu]
 push_cast
 omega
set_option maxHeartbeats 900000 in
theorem SYn (hq:q=1\/q=2) (Wv:ANY f)
  (Sk:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531402)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318958000+1197*count f.k 3)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (d:yK f z (P z) (Az z)) (low:A0F d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (ASX:(Px (d.D.gj 2)).natDegree=den.natDegree)
  (row:uxZ.IaP d.D):
  AFe Kc Kl q S P Az (uhT q):=by
 have ev:=uqZ Wv
 have Kw (i:I):f.k i<=3:=d.orders ▸ low.Ajd i
 have AET:=ueQ d Kw
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=Wv.A2j
 unfold uxZ.IaP at row
 obtain ⟨⟨row⟩,bn,A4H⟩:=row
 have ex:(ujU d.D).card=VF f:=by
  rw[urY,ucu.uss d]
  rfl
 rw[d.weight,AET.1,AET.2.1,AET.2.2.2,ASX,ex] at row
 have height:=Wv.height
 have ht:=Wv.lower
 have eq:(three f).card=count f.k 3:=rfl
 have cov:(ujU d.D).card<=(oX f).card:=by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨two,root⟩:=(Finset.mem_filter.mp hi).2
  rcases A4H i hi with aa|bb
  .rw[urY] at hi
   exact M1Y d i (by rw[<-d.orders];exact two)
     ((d.CiL i).mp (Finset.mem_filter.mp hi).2.2) aa
  .have pos:=(rootMultiplicity_pos d.D.ucc).mpr (show (d.D.gj 2).IsRoot (BinaryIRSProfile.domain i) from root)
   exact M1a d i two bn (by omega) bb
 rw[ex] at cov
 have en:(VF f:ℤ)+3*(count f.k 3:ℤ)<=289413:=by clear * - ev eq;omega
 have O7:(VF f:ℤ)<=(uoD f).card:=by
  have sub:oX f⊆umK f:=fun _ hi=>Finset.mem_union_left _ hi
  have h:=Finset.card_le_card sub
  rw[M46]
  clear * - en cov h;omega
 have QL:(VF f:ℤ)<=(upS f).card:=by
  have h:min 289413 (oX f).card<=(upS f).card:=(IA0 f).choose_spec.2.2
  clear * - en cov h;omega
 have deep:(oX f).card<=(ujU d.D).card:=by
  apply Finset.card_le_card
  rw[urY]
  intro i hi
  obtain ⟨ord,ex,_⟩:=ukj.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ ord,(d.CiL i).mpr ex⟩
 have LC:(upS f).card=VF f:=by
  have rhs:(upS f).card<=(oX f).card:=Finset.card_le_card Finset.inter_subset_right
  rw[ex] at deep
  omega
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n:ℤ:=count f.k 0
 let m:ℤ:=count f.k 1
 let v:ℤ:=count f.k 3
 let ZJ:ℤ:=VF f
 let finite:ℤ:=(uoD f).card
 let MW:ℤ:=den.natDegree
 have hn:0<=n:=Int.natCast_nonneg _
 have hm:0<=m:=Int.natCast_nonneg _
 have hv:0<=v:=Int.natCast_nonneg _
 have nf:0<=finite:=Int.natCast_nonneg _
 have fc:finite<=ZJ+m:=by
  have b:=N0 d
  rw[ex] at b
  change ((uoD f).card:ℤ)<=(VF f:ℤ)+(count f.k 1:ℤ)
  rw[<-Nat.cast_add]
  exact Int.ofNat_le.mpr b
 have BIY:count f.k 1<=262535:=by
  have vK:=row.width
  have hi:=row.BOJ
  have lo:=row.AYb
  have O0:m<=262535:=by
   linarith only[vK,hi,lo,hn,hv]
  exact Int.ofNat_le.mp O0
 have gapCap (zz:K) (hz:zz∈S):VJ f.WF f.k (Az zz)<=t+4*n+2*m-2*v-235680:=by
  obtain ⟨data⟩:=native zz hz
  have Bbg (i:I):data.D.k i<=3:=data.orders.symm ▸ Kw i
  have c:=ueQ data Kw
  have bound:=LL data Bbg
  dsimp only at bound
  rw[data.weight,data.orders,data.ARs,c.1,c.2.1,c.2.2.2] at bound
  exact bound
 by_cases ZU:3000<=ZJ
 . obtain ⟨topT,topV,topF,topGap,RA⟩:=uARVExc.EVi q hq t row.k row.e n m v MW ZJ finite
    hn hm hv row.first row.pair row.AYb row.odd row.AA0 O7 row.US row.BOJ row.ef fc ZU row.gate
   have pass:uARVExc.Aek f den.natDegree false:=by
    unfold uARVExc.Aek
    rw[LC]
    exact RA
   exact uARVExc.uzB hq f ht (by unfold t at topT;omega) height den red Kw (by omega) BIY
    (by unfold v at topV;omega) (Int.ofNat_le.mp topF) S P Az native
    (fun zz hz=>(gapCap zz hz).trans_lt (by omega))
    (uARVExc.uzX hq f ht height Kw den red pass)
 . by_cases Yw:72240<=t+4*n+2*m-2*v-235680
   . obtain ⟨topT,topV,topF,topGap,RA⟩:=uARVHigh.EVi q hq t row.k row.e n m v MW ZJ finite
      hn hv row.AYb row.odd nf O7 row.BOJ row.ef fc (le_of_lt (lt_of_not_ge ZU)) Yw row.gate
     have pass:uARVHigh.Aek f den.natDegree false:=by
      unfold uARVHigh.Aek
      rw[LC]
      exact RA
     exact uARVHigh.uzB hq f ht (by unfold t at topT;omega) height den red Kw (by omega) BIY
      (by unfold v at topV;omega) (Int.ofNat_le.mp topF) S P Az native
      (fun zz hz=>(gapCap zz hz).trans_lt (by omega))
      (uARVHigh.uzX hq f ht height Kw den red pass)
   . have narrow:=lt_of_not_ge Yw
     obtain ⟨topT,topV,topF,topGap,RA⟩:=uARVLow.EVi q hq t row.k row.e n m v MW ZJ finite
      hn hm hv row.first row.pair row.AYb row.odd nf O7 row.US row.BOJ row.ef fc (le_of_lt (lt_of_not_ge ZU)) (le_of_lt narrow) row.gate
     have pass:uARVLow.Aek f den.natDegree false:=by
      unfold uARVLow.Aek
      rw[LC]
      exact RA
     exact uARVLow.uzB hq f ht (by unfold t at topT;omega) height den red Kw (by omega) BIY
      (by unfold v at topV;omega) (Int.ofNat_le.mp topF) S P Az native
      (fun zz hz=>(gapCap zz hz).trans_lt (by omega))
      (uARVLow.uzX hq f ht height Kw den red pass)
theorem SX7 (hq:q=1\/q=2) (Wv:ANY f)
  (Sk:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531402)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318958000+1197*count f.k 3)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (d:yK f z (P z) (Az z)) (low:A0F d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (ASX:(Px (d.D.gj 2)).natDegree=den.natDegree)
  (row:uxZ.Jh1 d.D):
  AFe Kc Kl q S P Az (uhT q):=by
 have ev:=uqZ Wv
 have Kw (i:I):f.k i<=3:=d.orders ▸ low.Ajd i
 have AET:=ueQ d Kw
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=Wv.A2j
 unfold uxZ.Jh1 at row
 obtain ⟨AAO,⟨rows⟩⟩:=row
 have height:=Wv.height
 have ht:=Wv.lower
 have eq:(three f).card=count f.k 3:=rfl
 have ex:(ujU d.D).card=VF f:=by
  rw[urY,ucu.uss d]
  rfl
 rw[d.weight,AET.1,AET.2.1,AET.2.2.2,ASX,ex] at AAO rows
 have cov:=Py d
 rw[ex,ASX] at cov
 have en:(VF f:ℤ)+3*(count f.k 3:ℤ)<=289413:=by clear * - ev eq;omega
 have O7:(241132:ℤ)<=(uns f).card \/
   (VF f:ℤ)-den.natDegree<=(uns f).card:=by
  rw[JtU]
  exact OB cov
 have AAO:=AAO (VF f) (uns f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   rfl (OB en) (Int.natCast_nonneg _) O7
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n:ℤ:=count f.k 0
 let m:ℤ:=count f.k 1
 let v:ℤ:=count f.k 3
 let MW:ℤ:=den.natDegree
 let ZJ:ℤ:=VF f
 let finite:ℤ:=(uns f).card
 let ARd:ℤ:=(uri f).card
 have hn:0<=n:=Int.natCast_nonneg _
 have hm:0<=m:=Int.natCast_nonneg _
 have hv:0<=v:=Int.natCast_nonneg _
 have sz:0<=MW:=Int.natCast_nonneg _
 have nn:0<=ZJ:=Int.natCast_nonneg _
 have nf:0<=finite:=Int.natCast_nonneg _
 have gapCap (zz:K) (hz:zz∈S):VJ f.WF f.k (Az zz)<=t+4*n+2*m-2*v-235680:=by
  obtain ⟨data⟩:=native zz hz
  have Bbg (i:I):data.D.k i<=3:=data.orders.symm ▸ Kw i
  have AET:=ueQ data Kw
  have b:=LL data Bbg
  dsimp only at b
  rw[data.weight,data.orders,data.ARs,AET.1,AET.2.1,AET.2.2.2] at b
  exact b
 have degree:1048576<=3*t+4*rows.a-5*rows.k \/80000<rows.a \/t<190000 \/
    275000<t \/rows.k< -51000 \/25000<rows.k:=by
  by_cases ha:rows.a<=80000
  . by_cases tl:190000<=t
    . by_cases th:t<=275000
      . by_cases kl: -51000<=rows.k
        . by_cases kh:rows.k<=25000
          . exact Or.inl (rows.degree ha tl th kl kh)
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (lt_of_not_ge kh)))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lt_of_not_ge kl)))))
      . exact Or.inr (Or.inr (Or.inr (Or.inl (lt_of_not_ge th))))
    . exact Or.inr (Or.inr (Or.inl (lt_of_not_ge tl)))
  . exact Or.inr (Or.inl (lt_of_not_ge ha))
 by_cases Yw:312000<=t+4*n+2*m-2*v
 . obtain ⟨topT,topV,RA⟩:=uARWHigh.EVi q hq t rows.k rows.a n m v MW ZJ finite ARd
    hn hm hv sz nn nf rows.AAk AAO.2 rows.Bvh rows.res rows.lower rows.finite rows.AE6 rows.joint rows.den rows.AFX Yw O7 degree
   exact uARWHigh.uzB (marks:=false) hq f ht (by unfold t at topT;omega) height den red Kw (OB ev)
    (by unfold v at topV;omega) S P Az native O1
    (uARWHigh.uzX hq f ht height Kw den red RA)
 . obtain ⟨topT,topV,topGap,RA⟩:=uARWLow.EVi q hq t rows.k rows.a n m v MW ZJ finite ARd
    hn hm hv sz nn nf rows.AAk AAO.2 rows.Bvh rows.res rows.lower rows.finite rows.AE6 rows.joint rows.den rows.AFX (le_of_lt (lt_of_not_ge Yw)) O7 degree
   exact uARWLow.uzB (marks:=false) hq f ht (by unfold t at topT;omega) height den red Kw (OB ev)
    (by unfold v at topV;omega) S P Az native (fun zz hz=>(gapCap zz hz).trans_lt (by omega))
    (uARWLow.uzX hq f ht height Kw den red RA)
