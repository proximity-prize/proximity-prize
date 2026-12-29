import ProximityPrize.SubmissionBinaryLower.LowRidge74
import ProximityPrize.SubmissionBinaryLower.TopBand70
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossExtra65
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
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK ubw uf8 udH
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" =>Polynomial K
local notation "B" =>Polynomial (Polynomial K)
local notation "P" =>ContactPoly (Polynomial K)
private theorem qGr {f:P} {h:B} {w W s q T H b M N J D:ℕ}
 (hw:0<w)
 (hs:f.natDegree=1) (hi:contactDeriv f=0) (cap:∀i,(f.coeff i).natDegree<=5)
 (hc:(f.coeff 1).natDegree=4) (ht:mixed q f<=H)
 (hwf:wdeg w f<=D+5*w) (gate:Gate f h H)
 (lm:W+(J-4)*D<2*M) (ln:T+(J-4)*H<N)
 (u:Slots w W s q T->K) (ut:totalDegree (source q T u)<=J)
 (eu:zoW f h w W s q T H b M N J u=0):
 Paid f (source q T u) h b:=by
 constructor;intro z hl p hr
 rcases gate.top with e|e
 ·simp[e,whL]
 have hf:Five f:=⟨hi,hs.le,e,fun i j hj=>coeff_eq_zero_of_natDegree_lt ((cap i).trans_lt hj),hc.le⟩
 have hg:Cap (source q T u) (J-4+4):=by
  intro r y hy
  exact (upw.mp ut) r y (by omega)
 have hit:batch h s b M N H (reduce f (J-4) (source q T u))=0:=by
  unfold zoW zJr at eu
  rw[dif_pos hf] at eu
  exact eu
 obtain ⟨inv,sl,fw,fm⟩:=unI hw u
 exact zR7 z p (qjI hf (qbY hwf ht) (qbY fw fm) gate.ht gate.all sl hg inv lm ln hit) hl hr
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
open udH (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem Vn8 {w W WF s q T H J JB:ℕ}
 (hw:1< w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
 (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
 (orders primaryOrder:I->ℕ) (reg:R->I) (bad:B->I) (regularDepth regularPrimary:R->ℕ) (exceptionalDepth:B->ℕ)
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (hirrK:Irreducible (liftCRat F))
 (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
 (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
 (fdeg:∀ j,(F.coeff j).natDegree<=5) (quartic:(F.coeff 1).natDegree=4)
 (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
 (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (a L:B->Fibre K) (db:B->ℕ)
 (hd:∀ i,db i<=JB) (hLne:∀ i,L i≠0)
 (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
 (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
 {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:uiU.Gate F hE H)
 (wCap:wdeg w F<=Dw+5*w) (lm:W+(JB-4)*Dw<2*Mx) (ln:T+(JB-4)*H<Nz)
 (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
  (∑ r,Fintype.card (ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)))+
  Fintype.card (ud2 B s JB T H exceptionalDepth)+
  Module.finrank K (uiU.Batch hE s bd Mx Nz H)+
  Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
   (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
   Fintype.card (ud7 B s JB T H exceptionalDepth db)):
 ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
  uiU.Paid F (source q T u) hE bd/\
  resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<=J/\
  (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
   localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i))/\
  (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s<=2*l+j->j<=J+4*s->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
  (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
   (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)->K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ud7 B s JB T H exceptionalDepth db->K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁:(U×V)→ₗ[K](Global K w W s q T×V):=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows:((U×V)×C)→ₗ[K]((r:R)->ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i:B):C→ₗ[K] ut0 K s JB T H (db i) (exceptionalDepth i):=
  LinearMap.pi fun j =>LinearMap.pi fun t =>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs49 K s JB T H (exceptionalDepth i):=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows:((U×V)×C)→ₗ[K](ud2 B s JB T H exceptionalDepth->K):=
  LinearMap.pi fun r =>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let ERows:=(uiU.zoW F hE w W s q T H bd Mx Nz JB).comp sourceRead
 let rows:=primaryRows.prod (regularRows.prod (BRows.prod ERows))
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.Sharp.uAHz (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have unique:∀ u,rows u=0->out u=0->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (gradedNative d w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p =>p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.uAP6 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
  Module.finrank K (Rows K primaryOrder s q T ×
   (((r:R)->ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)->K)×((ud2 B s JB T H exceptionalDepth->K)×uiU.Batch hE s bd Mx Nz H)))+
   Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
    (J-4) d.natDegree (seedDegree d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id,Module.finrank_pi,Module.finrank_pi_fintype,Finset.card_univ,nsmul_eq_mul] using surplus
 obtain ⟨co,inj⟩:=uAFj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAEv rows out _ co inj unique sz
 let U':=gradedNative d w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAFk dn dp w W s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 have totalBound:udH.totalDegree (source q T U')<=JB:=by
  rcases hJB with wBound | jBound
  ·let restricted:=udH.restrict w W s q T JB U'
   have enlarge:udH.extend w W s q T JB restricted=U':=by
    funext i
    change (if h:uck.grade i.1.val<=JB then U' i else 0)=U' i
    rw [dif_pos ((unw.u7P w W s hw i.1).trans wBound)]
   simpa only [enlarge] using udH.u5o hw0 restricted
  ·change udH.totalDegree (source q T (gradedNative d w W s q T J u))<=JB
   rw [r]
   apply udH.upw.mpr
   intro k j large
   change ((∑ g:Grades w W s q T J d.natDegree (seedDegree d),
    nativeLinear d d.derivative ^ ucF.cut J g.val.val*gradedSlice d w W s q T J u g).coeff k).coeff j=0
   simp only [finsetSum_coeff]
   apply Finset.sum_eq_zero
   intro g _
   apply grade_term d w W s q T J hw0 u g
   have h:=g.property.2.1
   unfold ucF.cut at h
   omega
 have hit:ERows ((u,v),z)=0:=congrArg (fun p =>p.2.2.2) zero
 have pay:=uiU.qGr (b:=bd) (M:=Mx) (N:=Nz) (w:=w) (W:=W) (s:=s)
  (q:=q) (T:=T) hw0 slope inv fdeg quartic height wCap gate lm ln U' totalBound hit
 refine ⟨U',v,pay,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 ·exact uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p =>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.uAms F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p =>p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   ·exact (uAW9 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact (uAlw dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact ug8.uAS7 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem FU6 {w W WF s q T H J JB:ℕ}
 (hw:1< w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
 (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
 (orders primaryOrder:I->ℕ) (reg:R->I) (bad:B->I) (regularDepth:R->ℕ) (exceptionalDepth:B->ℕ)
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (hirrK:Irreducible (liftCRat F))
 (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
 (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
 (fdeg:∀ j,(F.coeff j).natDegree<=5) (quartic:(F.coeff 1).natDegree=4)
 (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
 (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (a L:B->Fibre K) (db:B->ℕ)
 (hd:∀ i,db i<=JB) (hLne:∀ i,L i≠0)
 (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
 (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
 {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:uiU.Gate F hE H)
 (wCap:wdeg w F<=Dw+5*w) (lm:W+(JB-4)*Dw<2*Mx) (ln:T+(JB-4)*H<Nz)
 (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
  (∑ r,Fintype.card (ubo.TightTests (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)))+
  Fintype.card (ud2 B s JB T H exceptionalDepth)+
  Module.finrank K (uiU.Batch hE s bd Mx Nz H)+
  Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
   (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
   Fintype.card (ud7 B s JB T H exceptionalDepth db)):
 ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
  uiU.Paid F (source q T u) hE bd/\
  resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<=J/\
  (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
   localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i))/\
  (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s<=2*l+j->j<=J+4*s->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
  (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
   (localSource (x (bad r)) (y (bad r)) u)):=
 Vn8 hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
  (fun r =>primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
  cap fdeg quartic ord exactOrd a L db hd hLne ha hL bad0 gate wCap lm ln surplus
end
section
open ucK uck ucz ubo ujb
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority:=high) "X" =>Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem FV0 (n:ℕ) (h:n<=5):
 Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem Fqw {w W WF s q T H J JB:ℕ}
 (hw:1< w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
 (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
 (regularSites:Finset I) (depth:ℕ)
 (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
 (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
 (mark: ∀ i,b i≠0->
  (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
 (quartic:(F.coeff 1).natDegree=4)
 (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
 (fdeg: ∀ j,(F.coeff j).natDegree<=5)
 (hirrK:Irreducible (liftCRat F))
 (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (hy: ∀ i,(y i).natDegree<=q)
 (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
 (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
 (kreg: ∀ r,k (reg r)=2)
 (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
 (L:E->Fibre K) (db:E->ℕ)
 (hd: ∀ i,db i<=JB) (hLne: ∀ i,L i≠0)
 (er5: ∀ i,er i<=5) (hL: ∀ i,Bounds (L i) 0 (db i) H)
 (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
  (X:Fibre K)^(er r)*L r)
 (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
 {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:uiU.Gate F hE H)
 (wCap:wdeg w F<=Dw+5*w) (lm:W+(JB-4)*Dw<2*Mx) (ln:T+(JB-4)*H<Nz)
 (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
  (∑ r:R,Fintype.card (ubo.TightTests (m (reg r)) s (br r) J q (T+s*H)))+
  Fintype.card (ud2 E s JB T H be)+
  Module.finrank K (uiU.Batch hE s bd Mx Nz H)+
  Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
   (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
   Fintype.card (ud7 E s JB T H be db)):
 ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
  excluded.card<=Fintype.card R*H/\
  (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1))/\
  (∀ i,resultantOrder (m i) (k i) s<=
   lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0))/\
  ∀ z∉excluded,uiU.Clear x F hE z->∀ (P:K[X]) (fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0->
   (∀ i,i∈fits↔P.eval (x i)=(y i).eval z)->
   W<2*bd*hE.natDegree+(∑ i,if i∈fits then 2*m i else 2*b i)->
   BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,pay,proper,capG,primary,rtests,etests⟩:=FU6 hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg quartic ord exactOrd (fun i=>(X:Fibre K)^er i) L db hd hLne
  (fun i=>FV0 (er i) (er5 i)) hL bad0 gate wCap lm ln surplus
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 have regular (r:R): ∀ l<br r,∀ j,resultantOrder (m (reg r)) (k (reg r)) s<=2*l+j->
  j<=J+4*s->((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0:=by
  intro l hl j low high
  apply rtests r l hl j _ high
  simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using low
 exact uBdn hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord (fun r=>Or.inl (kreg r)) regF
  u v pay proper bound primary regular L exForm etests
end
end ProximityPrize.SubmissionBinaryLower.uda
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem ufw76 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 (de:ℕ) (dBound:de<=426756) (mix:2702*(udc f).card+600*de<=270000000)
 (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (wt:ubm Q wY+2*1288*(regular f).card<=weight f+600*de+2820*(f.WF-(wY-1))):
 ubm Q wY<=30212683040:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476740:=rfl
 rw[hA] at wt
 have up:f.WF-1048574<=4621056:=Nat.sub_le_sub_right hi 1048574
 have top:ubm Q wY+2*1288*(regular f).card<=
  2*(5552*1476740+1288*(regular f).card+2694*(three f).card+1351*(udc f).card)+
  600*de+2820*4621056:=
  wt.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 2820 up))
 clear * - top mix n3;omega
theorem ufv76 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (de:ℕ) (dBound:de<=426756) (mix:2702*(udc f).card+600*de<=270000000)
 (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az)
 (wt:ubm Q wY+2*1288*(regular f).card<=weight f+600*de+2820*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2820<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2576 else 0))
 (gapHi:G_val f.WF f.k Az<82301):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(5552:ℤ)*((Az.card:ℤ)-(A:ℤ))<=502086000:=by
 classical
 have site (i:I):
  (11104:ℤ)+(if i∈three f then (5388:ℤ) else 0)+(if i∈udc f then (2702:ℤ) else 0)+2820*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1288 else 0) (if i∈three f then 2694 else 0)
   (if i∈udc f then 1351 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2576*((regular f).card:ℤ)<=
  2*(5552*1476740+1288*((regular f).card:ℤ)+2694*((three f).card:ℤ)+1351*((udc f).card:ℤ))-1+600*(de:ℤ)+2820*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(5552*1476740+1288*(regular f).card+2694*(three f).card+1351*(udc f).card):=
   (fun r t e=>(by omega:1<=2*(5552*1476740+1288*r+2694*t+1351*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5552*1476740+1288*((regular f).card:ℤ)+2694*((three f).card:ℤ)+1351*((udc f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476740:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;clear * - h hW;omega
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82300:=by omega
 have hEC:2702*((udc f).card:ℤ)+600*(de:ℤ)<=270000000:=by exact_mod_cast mix
 have hFitExc:(0:ℤ)<=((Az ∩ udc f).card:ℤ):=by positivity
 change _-_+2*(5552:ℤ)*((Az.card:ℤ)-(1476740:ℕ))<=(502086000:ℕ)
 push_cast at sumL hG ⊢;clear * - wI sumL hG hEC hFitExc;omega
def zrW (q:ℕ):CapWitness:=
 ⟨true,1917,11049186849,175,79,428086,19696359583,(if q=1 then 30743449280 else 51639824971),0,0⟩
theorem xxG (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5552 27783 30212683040 502086000 q (301312306*q)
  (0x52619e72dbac8000*q) (zrW q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end ProximityPrize.SubmissionBinaryLower.u1U
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
def wyb (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=301193866*q
 (W+1)*((T+1)*46549532-q*449726663972-h*3739615630) -
  (T+1)*0x68b5c4cd5010f1c+q*0x134cb87d0c0ce98e890+h*0x3cecff92cbbc569f7 -
  tau*((T+1)*3739615630-q*66988669186720-h*5273792444830)
def wsV (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=301193866*q
 (W-WF+2)*((T-H+1)*46521750-q*449341950750-h*3735639430) -
  (T-H+1)*0x689ed68cf47ded8+q*0x13473e2f0a499c54cf6+h*0x3cd8802998928c0f7 -
  tau*((T-H+1)*3735639430-q*66900632145340-h*5266317189770)
def zaB (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=301193866*q
 n₀*localCost q T H 5552 0 +
 n₁*localCost q T H 5552 1 +
 (E-N)*localCost q T H 5552 2 +
 N*localCost q T H 6903 2 +
 nᵣ*localCost q T H 6840 2 +
 n₃*localCost q T H 8246 3 +
 nᵣ*((feeRows 6840 2820 1288 16503)*((T:ℤ)+2820*H+1)-216733778940*q) +
 N*(5635021*((T:ℤ)+1)+134178826054*H)
def wwN (q:ℕ) (de:ℤ):ℤ:=3420*5*(300*de*(302013866*q+1)+15500000000*(600*42*q))
def wjC (q H h:ℕ) (t n₀ n₁ n₃ E tau N de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N+600*de
 wyb q h W tau-wsV q H h W (t+5242874) tau -
  2*zaB q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N-2*wwN q de
def jH8 (q:ℕ) (t n₀ n₁ n₃ E tau N de:ℤ):Prop:=
 1048575*19323+2820*tau<=affineWeight n₀ n₁ n₃ E N+600*de/\
 1048575*19318+2819*tau<=affineWeight n₀ n₁ n₃ E N+600*de-(t+5242874)/\
 0 < wjC q (5*q) 0 t n₀ n₁ n₃ E tau N de/\
 0 < wjC q (42*q) 0 t n₀ n₁ n₃ E tau N de/\
 0 < wjC q (42*q) (37*q) t n₀ n₁ n₃ E tau N de
attribute [local irreducible] rankKerD localMoment in
theorem qlH (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N de:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
 (ec:E+3*n₃<=285962) (small:0<=N) (nt:N<=80000) (dn:0<=de)
 (room:0<=(801731674:ℤ)-t-2820*tau+2702*N-2576*n₀-2576*n₁+10540*n₃)
 (row:291428676827<=1000000*t+2349900*n₀+1174830*n₁-1187820*n₃-85480*tau+155800*N+137100*de):
 jH8 q t n₀ n₁ n₃ E tau N de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;clear * - dn room ec ht;omega
 ·unfold affineWeight;clear * - dn room ec hz;omega
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[wjC,wwN,affineWeight,wyb,wsV,zaB,localCost,feeRows,
    Xkq.1,Xkq.2,Xnw.1,Xnw.2,VRM.1,VRM.2,VRE.1,VRE.2,Xoq.1,Xoq.2,XiI.1,XiI.2,VFf.1,VFf.2,VEH.1,VEH.2,Xda.1,Xda.2,VNo.1,VNo.2] <;>
   (clear * - dn small nt row hn0 hn1 hv he hz ht room ec;omega)
theorem ugr76 (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n₀ n₁ n₃ E tau N de:ℤ) (pass:jH8 q t n₀ n₁ n₃ E tau N de):
 0 < wjC q H h t n₀ n₁ n₃ E tau N de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < wjC q (5*q) 0 t n₀ n₁ n₃ E tau N de:=c0
 have p1:0 < wjC q (42*q) 0 t n₀ n₁ n₃ E tau N de:=c1
 have p2:0 < wjC q (42*q) (37*q) t n₀ n₁ n₃ E tau N de:=c2
 have eq:37*(q:ℤ)*wjC q H h t n₀ n₁ n₃ E tau N de=
  (42*(q:ℤ)-H)*wjC q (5*q) 0 t n₀ n₁ n₃ E tau N de +
  ((H:ℤ)-5*q-h)*wjC q (42*q) 0 t n₀ n₁ n₃ E tau N de +
  (h:ℤ)*wjC q (42*q) (37*q) t n₀ n₁ n₃ E tau N de:=by
  unfold wjC wwN wyb wsV zaB localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end ProximityPrize.SubmissionBinaryLower.u1U
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem xEl {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=301193866*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugw76 {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(16503+2820)+h*2820<=301193866*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv76 {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(16503+2820-5)+h*2819<=301193866*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugp76 {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=10885):
 q*(2820+2*pd)<=301193866*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq76 {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=10885):
 q*(2819+2*(pd-k))<=301193866*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt76 {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
 (h1:d<=301193866*q+2820*H):d<=301312306*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem surplus76 {lo hi src cof ins outs reg debit credit err batch bill:ℤ}
 (low:lo<=2*src) (high:2*cof<=hi)
 (budget:hi+2*bill+2*(ins-outs+reg+err)<lo)
 (tail:debit-credit<=err) (rank:batch<=bill):
 ins+reg+debit+batch+cof<src+outs+credit:=by omega
private theorem jBK (r t m d:ℕ)
 (hx:2702*m+600*d<=270000000) (hy:t<=95320) (hz:r<=2097152):
 2*(5552*1476740+1288*r+2694*t+1351*m)-1+600*d+(19323-4)*426756<2*15500000000:=by omega
theorem ugZ76 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (hexc:(udc f).card<=80000)
 (hE:K[X][X]) (gate:uiU.Gate f.F hE (mixed q f.F))
 (deg:hE.natDegree<=426756) (mix:2702*(udc f).card+600*hE.natDegree<=270000000)
 (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
 (pass:jH8 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card hE.natDegree):
 FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=301193866*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=xEl hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (udc f).card:=by
  unfold weight;have hA:A=1476740:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+600*hE.natDegree
 have weq:(W:ℤ)=(weight f:ℤ)+600*hE.natDegree:=by unfold W;push_cast;rfl
 have roomS:1048575*(16503+2820)+2820*d.natDegree<=W:=by
  have:=pass.1;rw[<- hW_eq,<- weq] at this;exact_mod_cast this
 have hWF_le:f.WF<=W:=by
  apply le_trans (b:=weight f) _ (Nat.le_add_right _ _)
  unfold weight;have hA:A=1476740:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(16503+2820-5)+2819*d.natDegree<=W-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq,<- weq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];clear * - this;omega
 have sr:q*(16503+2820)+h*2820<=T+1:=ugw76 hq height hseed
 have cr:q*(16503+2820-5)+h*2819<=T-H+1:=ugv76 hq height hseed
 have lowG:rectangleDimension 1048575 (W) 2820 q T 16503 d.natDegree h 1<=
  2*(Fintype.card (GradedSlots wY (W) 2820 q T 16503 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W) 2820 q T 16503 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (W-f.WF) 2819 q (T-H) 16499 d.natDegree h):ℤ)<=
  rectangleDimension 1048575 (W-f.WF) 2819 q (T-H) 16499 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W-f.WF) 2819 q (T-H) 16499 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (W) 2820 q T 16503 d.natDegree h 1=wyb q h (W) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[wyb,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (W-f.WF) 2819 q (T-H) 16499 d.natDegree h 2=wsV q H h (W) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[wsV,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr76 q H h hq hlo height hseed _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (primaryDepth f i) 2820 q T):ℤ) -
   Fintype.card (Seeds (primaryDepth f i-f.k i) 2819 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2820+2*primaryDepth f i)<=T+1:=ugp76 hq hd
  have r2:q*(2819+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq76 hq height hd
  have a:=udb (primaryDepth f i) 2820 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2819 q (T-H) r2
  unfold localCost;zify [hT] at a b;clear * - a b;omega
 have budget:rectangleDimension 1048575 (W-f.WF) 2819 q (T-H) 16499 d.natDegree h 2 +
  2*wwN q hE.natDegree +
  2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
   ((regular f).card:ℤ)*((feeRows 6840 2820 1288 16503)*((T:ℤ)+2820*H+1)-216733778940*q)+
   ((udc f).card:ℤ)*(5635021*((T:ℤ)+1)+134178826054*H)) <
  rectangleDimension 1048575 (W) 2820 q T 16503 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold wjC zaB at pos;rw[<- hW_eq,<- weq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;clear * - pos;omega
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 6840 2820 1288 16503 q (T+2820*H)):ℤ)=
  (feeRows 6840 2820 1288 16503:ℤ)*((T:ℤ)+2820*H+1)-216733778940*q:=by
  have hc:q*(16503+4*2820)<=T+2820*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=ubo.uvV 6840 2820 1288 16503 q (T+2820*H) (by decide) (by decide) hc
  have tm:ubo.usd 6840 2820 1288 16503=1300402673640:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 6840 2820 1288 16503 q (T+2820*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  omega
 have td:=tail_debt f T H hT
 have nr:Module.finrank K (uiU.Batch hE 2820 300 15500000000 (302013866*q+1) H)<=
  3420*5*(300*hE.natDegree*(302013866*q+1)+15500000000*(600*(42*q))):=by
  exact (uiU.zCq gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
   (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 600 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 2820 300 15500000000 (302013866*q+1) H):ℤ)<=wwN q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold wwN;push_cast at p ⊢;clear * - p;omega
 have num_surp:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2820 q T)) +
   (regular f).card*Fintype.card (ubo.TightTests 6840 2820 1288 16503 q (T+2820*H)) +
   Fintype.card (ud2 ↥(udc f) 2820 19323 T H (fun _=>1351)) +
   Module.finrank K (uiU.Batch hE 2820 300 15500000000 (302013866*q+1) H)+
   Fintype.card (GradedSlots wY (W-f.WF) 2819 q (T-H) 16499 d.natDegree h) <
  Fintype.card (GradedSlots wY (W) 2820 q T 16503 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2819 q (T-H))) +
   Fintype.card (ud7 ↥(udc f) 2820 19323 T H (fun _=>1351) (fun _=>1)):=by
  apply Int.ofNat_lt.mp
  push_cast
  rw[rr]
  push_cast at budget td ⊢
  exact surplus76 lowG highG budget td nrI
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)->I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 1 H/\
  (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
   (Polynomial.X:Fibre K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2820 q T)) +
   (∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2820 1288 16503 q (T+2820*H))) +
   Fintype.card (ud2 ↥(udc f) 2820 19323 T H (fun _=>1351)) +
   Module.finrank K (uiU.Batch hE 2820 300 15500000000 (302013866*q+1) H)+
   Fintype.card (GradedSlots wY (W-wdeg wY f.F) 2819 q (T-mixed q f.F) 16499 d.natDegree h) <
  Fintype.card (GradedSlots wY (W) 2820 q T 16503 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2819 q (T-H))) +
   Fintype.card (ud7 ↥(udc f) 2820 19323 T H (fun _=>1351) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2820 1288 16503 q (T+2820*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 6840 2820 1288 16503 q (T+2820*H)):=by
   exact ugx (fun j=>primaryDepth f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (W-wdeg wY f.F) 2819 q (T-mixed q f.F) 16499 d.natDegree h)=
   Fintype.card (GradedSlots wY (W-f.WF) 2819 q (T-H) 16499 d.natDegree h):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1288:ℕ)=1288:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
  (∃ j,r j=i/\1288=missDepth f i)\/(∃ j,e j=i/\1351=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 have lm:W+(19323-4)*426756<2*15500000000:=by
  exact jBK _ _ _ _ mix n3 rcap
 have ln:T+(19323-4)*H<302013866*q+1:=by
  unfold T;clear*-height;omega
 have hwcap:wdeg wY f.F<=426756+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=Fqw
  (J:=16503) (JB:=19323) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1288 f.k (primaryDepth f) (missDepth f)
  (fun _=>1288) (fun _=>1351) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>1) (fun _=>by decide) Ln er5 Lb Lf (fun j=>(exc_site f (e j) (emem j)).2.1) gate hwcap lm ln num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=301312306*q:=fun j a=>
  ugt76 hq height (sc j a)
 have qw:ubm Q wY<=30212683040:=ufw76 hE.natDegree deg mix hi n3 wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by have t:=ugs f (Az z) many (forced z hzS);unfold W;rw[Nat.add_comm (weight f)];exact Nat.add_lt_add_left t _)
 have deficit (z:K) (hz:z∈S \ E):
  (ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(5552:ℤ)*((Az z).card-(A:ℤ))<=502086000:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv76 hE.natDegree deg mix kcap (forced z hzS) wt ordQ (gap z hzS)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5552 27783 (301312306*q) 30212683040 502086000
   (zrW q) (xxG q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.u1U
end
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl
open scoped BigOperators
local notation "K" =>BinaryIRSProfile.Field
private noncomputable def elems:Array (Array ℕ):=#[
 #[0x1],
 #[0x1,0x1],
 #[0x6,0x7,0x1],
 #[0x770,0x60c,0x17d,0x1],
 #[0x7152a3800,0x6798cf300,0x16db1b6d0,0x1177dd1,0x1],
 #[0x154747099dc3c307,0x16f039d780c938f,0x6aadc015798ce041,0x7f9293fce19261d2,0x117177d7dd1d11a,0x1],
 #[0x702c3c1a8535c8ad,0x74bb28af28a8e5fe,0x39901841a1e53c6c,0xea9b3c79ec9d3a89,0xb0bd1577c51bc9d6,0x672125fa25fee261,0x1],
 #[0x3e5e0eaae4d4010d,0x9fe0a8e2a5dafa3c,0x6dc096ee9e6f9091,0x25686baf77101917,0x2f79f22ded00e96b,0x66d34f5faa9deca9,0xa0bce67befec7774,0x1],
 #[0x9e63a0f1fb030687,0x2f987caec214a3d,0xf80a57c11edf63d0,0x9ada6c928ee3b559,0xc48cad594ca2eae2,0x2d5a2c9553f19097,0xe0df1905fb63ce26,0xf74384a1632e2e61,0x1],
 #[0x9313fb572d6691c2,0xfb431e0d54c61733,0xf2fe1058c8296ebd,0xae8e8dff323451f7,0x92834ac7da599c40,0xb0758ce3a99239c2,0x95d7d10a40e30474,0xfbc42a46d21d6b12,0x78c545956288735e,0x1],
 #[0xc7d938bb553a0f06,0xd5314eac93c45bc8,0xdd7e994101ce6597,0xde9a56f71620b81d,0xd127a419cd9c6d2f,0xafee453e1ce08aa1,0x1aa3b0b10d736089,0x761582e4b362b6eb,0x461157e00a4f594,0x7127fadbed94d3d,0x1],
 #[0x58636c8ad84a7e58,0xa799f46eeaea0a26,0x8b1cc0064dda9dc8,0x7fa6362ce172b8f0,0xf82889464de01c87,0xbeda4f235c74a1da,0x19c337e4a9a001c9,0x894b22c3d0f8b3a0,0x4a2758f888ffd0aa,0xbedb04cc1534b6e6,0x29c6e1b86b0f383f,0x1],
 #[0xc1b83a05a55b4f1a,0xc89109c2bcfdad32,0x1b307da9f53e4adf,0x91a3886c0967605c,0xb1b9c4706c905b8e,0x1a16304b5c9d6b8f,0xb3d27d5f9450d8ab,0x61275bf083b18199,0xee8d29d6dcf8095b,0xa2e32dbffa2edd8e,0x189b34013bdafbf3,0xae1524fedf1f8ebf,0x1],
 #[0x1c2aa540561364b5,0xd9bccffb90d44e4a,0x4f036fa2315cd80f,0x674d56ac00ee2ba1,0x26c06c4070c69fa7,0xeedf235dd074fd96,0xfb30cdee17d541cf,0x7efce4de5b811560,0xe802fdebb0193874,0x49dbc6487fc70a3c,0xfc1899b34ee36e0c,0x723465f3cd8b1a8,0xfae9d1d7a6760222,0x1],
 #[0xcc76f2cb15a185d7,0x86004c9bc8d1d811,0x95cb7fc3ba4ec786,0x7d031c46bcf4834,0x3124d0bd8fff37b7,0x6090370b12ce8d12,0x9a4235d70abe782d,0xa7f9dc1106c04fbd,0xf1fddfad0309279b,0x35b1270b23019410,0x780f961c787b88d0,0x4692245cca712855,0x3702ef20c8f8f6df,0x79b15be1c744ba91,0x1],
 #[0x37404fe2de19bdca,0x58f51619c0746de5,0x342092e8e46ee93d,0x72546ecc4f77cc53,0x5930204f7fdbcc81,0xdc197b36fee38554,0x77030ea1d3b27775,0x7a4d4932a58e6ed5,0x9938f9d1c1e4f551,0x84a6c113455b0983,0x2deed78cdd1bb9af,0x8694ed1fcdc85986,0x4bf6aa3817a6f5c9,0xcb71df64ce9735b7,0x97c5ce380f2d79b0,0x1],
 #[0xe872f1bbd0d2b484,0x62e3477166314d9f,0x914d6939cfb824f0,0x21b700b73618baf1,0xbdb5636694d71a7e,0xf1381a4047a4c974,0x2f94efe55b9720bb,0x332cc0c2b8cb4e3f,0x94108248c3d28352,0x1f8a34fed4a8ec89,0x2588bb326f88b964,0x3f8ca9aa9b1f7191,0x146756ab82f414,0x3362683cc389d65a,0xb83c7a7b6caa385e,0x708a587a982067ab,0x1],
 #[0xd945cc5646822e4d,0xc179f1656336524b,0x456cf1223dde65f4,0x11f56b10c6842f2a,0xe81f5ebb6ee1a10b,0x1b912e8bef59c0c1,0xac48362e3952428b,0xc6a97f8d39689ef8,0x8ee90e3209478e7b,0x2d27d924addd166c,0xd4612b1d0fb0a0b2,0x222a7690b08d1cc3,0x7ed7f47049fef4a0,0x59eb3d9cfd69148a,0x62fb12eb5fa5246f,0x7a24bf0657cdf9db,0xbfac7008f8349298,0x1],
 #[0x52c10ec591d9bdec,0xe3dce103169e5ee7,0x20197919c66af117,0xb84370ebbfb91853,0xffd4c1e43d983c4d,0x4355b3db0e9df456,0x54edcc7a53474f34,0x31a89366cda70bb4,0xa12dea61ee86f2f6,0x6fffbcdc2ac972f6,0x922107d92713d0cd,0x5e74f6d15664b093,0x238e9114dc9bffad,0x45ead02e49aa8980,0x39cace609f8ed3ac,0xc29955d75127ff84,0x8585bc4b651eb62,0x676bedeb0b80d7ec,0x1],
 #[0x7f849034fc8d3d42,0xd4e36c489ad7cd09,0x965d6576925c8f5b,0xefc79f674385f661,0xe564e900551b99e1,0x869e632524fd2bb5,0x4d3c3b8b3b3368ea,0x8e0f1daf8ee54f2a,0x35b4dc70320068aa,0x12259a87f6933a0d,0x138cc455a900ff7a,0x4d2ae0cc5e0d625a,0x213505745e2cbe20,0x8f3eb7c14d4da0b3,0x609a77f8fdb64dc2,0x606d253a53486090,0xb56140170998faf1,0x7cc568fbb40e2ffe,0x6c5b0099402435ad,0x1],
 #[0x8d59b98c689a0180,0x7f223398b5fcb9b6,0xe5a4af0ce89c9212,0x17ab9f464063017,0xc923fd6b81cae623,0x38f06ab7b0c4c8fc,0x811108114e6eb637,0x962610726aa7f289,0xb85185dbcc53f99c,0x6eaeb94b1fa09430,0xede0774566593182,0xe1ee0813f462acf7,0x1d7cc744df86ca1,0x7bef5eeb1f4f121d,0x21af63a996032faf,0xfb7a5cc6a1c595fd,0x3bec94fe7f529485,0xb2889233cfaadedd,0x792a7a91079846fd,0x7a138139d7e248c1,0x1],
 #[0xd1a5130963a5418d,0xe4eb500ca8e7e954,0x60b3545d0fa0453e,0x5b97c47763182a81,0x57ae11b595aedc48,0x89ac285eb45d26d2,0xabe6d8e0784ce5e9,0x2475e42db56f0e73,0xe50fb9e2a4a1585f,0x242a2b93ad08b51d,0x572a9b3e30ef6c7b,0x1470bb80d5899af,0xcae13fee7303b66b,0x78f2133006bd2ed8,0xe2b6511b9f9100c5,0x8b6bbf6fe1aa8b3e,0xdcc642072daeec7c,0x1738901e6edc6283,0x7841208c6a88ed24,0xceba108d363f63e,0xac2945c98e28485c,0x1]
]
private noncomputable def evals:Array ℕ:=#[0x1,0x6,0x168,0x1166880,0x11616686880801b,0x726b6e3c6e39234e,0x796adf34d64462c2,0xf1060866be6fa9c,0x6a06f1b0a76acb05,0xd2d14e471a7186d9,0x6d55ab94bb5f9605,0xd08c5570c6423a2a,0xa0ca298b954731,0x3c0e5429ac5cd413,0x60d6932e7d924b1,0xaa1f2d87fa7d5331,0x39eab2a541e0176a,0x822a438a8d849036,0xb1d89a290a5d7b51,0xb162289ed2f5d150,0x3c900abc5e73699d]
private def word (n:ℕ):BF64:=BF64.ofBitVec (BitVec.ofNat 64 n)
private def wox (k i:ℕ):BF64:=word ((elems[k]?.getD #[])[i]?.getD 0)
private def zoF (k:ℕ):BF64:=word (evals[k]?.getD 0)
private def delta (k:ℕ):BF64:=word (2^k)
private def qf1 (x:BF64):ℕ->BF64
 | 0=>x
 | n+1=>let y:=qf1 x n;y*y
private theorem qFo (x:BF64) (n:ℕ):qf1 x n=x^(2^n):=by
 induction n with
 | zero =>simp[qf1]
 | succ n ih =>rw[qf1,ih,pow_succ,pow_mul,pow_two]
set_option maxHeartbeats 3000000 in
private theorem xI0 (k:Fin 21):
 (∑ i∈Finset.range 22,wox k i*qf1 (delta k) i)=zoF k:=by
 fin_cases k<;>decide +kernel
set_option maxHeartbeats 6000000 in
private theorem qYe (k:Fin 21):
 ∀ i:Fin 22,wox (k.val+1) i=
  (if i.val=0 then 0 else wox k (i.val-1)^2)+zoF k*wox k i:=by
 fin_cases k<;>decide +kernel
private theorem xwb (k:Fin 21):wox k 21=0:=by
 fin_cases k<;>decide +kernel
private theorem qCm (i:Fin 22):wox 0 i=(if i.val=0 then 1 else 0):=by
 fin_cases i<;>decide +kernel
private noncomputable def emb:BF64→+*K:=CompPoly.Extension.Ext.ofBaseRingHom _
private noncomputable def wsK (k:ℕ):K[X]:=
 ∑ i∈Finset.range 22,C (emb (wox k i))*Polynomial.X^(2^i)
private theorem xn5 (k:Fin 21):
 (wsK k).eval (emb (delta k))=emb (zoF k):=by
 rw[<-xI0 k,map_sum]
 simp only[wsK,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,map_mul,qFo,map_pow]
private theorem xdF (k:Fin 21):
 wsK (k.val+1)=(wsK k)^2+C (emb (zoF k))*wsK k:=by
 unfold wsK
 let F (i:ℕ):K[X]:=C (emb (wox k i))*Polynomial.X^(2^i)
 let D (i:ℕ):K[X]:=if i=0 then 0 else (F (i-1))^2
 have term (i:ℕ) (hi:i∈Finset.range 22):
  C (emb (wox (k.val+1) i))*Polynomial.X^(2^i)=D i+C (emb (zoF k))*F i:=by
  have e:=qYe k ⟨i,Finset.mem_range.mp hi⟩
  simp only [Fin.val_mk] at e
  by_cases z:i=0
  ·subst i
   rw[if_pos rfl,zero_add] at e
   simp [D,F,e,mul_assoc]
  ·rw[if_neg z] at e
   have hp:2^i=2^(i-1)*2:=by rw[<-pow_succ,show i-1+1=i from by omega]
   rw[e,map_add,map_mul,map_pow,C_add,C_mul,C_pow,add_mul]
   simp only[D,if_neg z,F]
   rw[mul_pow,<-pow_mul,hp]
   ring
 have shift:(∑ i∈Finset.range 22,D i)=∑ i∈Finset.range 22,(F i)^2:=by
  rw[Finset.sum_range_succ' D 21,Finset.sum_range_succ (fun i=>(F i)^2) 21]
  simp only[D,if_pos rfl,zero_add,Nat.succ_ne_zero,if_false,if_neg,Nat.succ_sub_one,F,xwb,
   map_zero,zero_mul,zero_pow (by decide:2≠0),add_zero]
 have hf:=map_sum (frobenius K[X] 2) F (Finset.range 22)
 simp only[frobenius_def] at hf
 change (∑ i∈Finset.range 22,_)=(∑ i∈Finset.range 22,F i)^2+
  C (emb (zoF k))*(∑ i∈Finset.range 22,F i)
 rw[Finset.sum_congr rfl term,Finset.sum_add_distrib,shift,hf,Finset.mul_sum]
private theorem Vky:wsK 0=(Polynomial.X:K[X]):=by
 unfold wsK
 rw[Finset.sum_eq_single 0]
 ·have c:=qCm ⟨0,by decide⟩
  simp only [Fin.val_zero,if_pos rfl] at c
  simp[c]
 ·intro i hi in0
  have c:=qCm ⟨i,Finset.mem_range.mp hi⟩
  simp only [in0,if_neg] at c
  simp[c]
 ·simp
private theorem xAe (k:ℕ) (hk:k<=21):wsK k=subDomPoly k hk:=by
 induction k with
 | zero=>
  rw[Vky]
  have h1:(∏ i:Fin (2^0),((Polynomial.X:K[X])-C
   (BinaryIRSProfile.domain ⟨i.val,lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩)))=
   (Polynomial.X:K[X])-C (BinaryIRSProfile.domain ⟨0,by decide⟩):=by
   change (∏ i:Fin 1,((Polynomial.X:K[X])-C
    (BinaryIRSProfile.domain ⟨i.val,lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩)))=_
   rw[Fin.prod_univ_one]
   rfl
  unfold subDomPoly
  rw[h1]
  have h:BinaryIRSProfile.domain ⟨0,by decide⟩=0:=by
   change emb (word 0)=0
   have:word 0=0:=BF64.toBitVec_injective rfl
   simp[this]
  rw[h,map_zero,sub_zero]
 | succ k ih=>
  have hk':k<21:=by omega
  have z:=uBOf k hk
  let m:Fin 21:=⟨k,hk'⟩
  have eq:BinaryIRSProfile.domain ⟨2^k,Nat.pow_lt_pow_right (by decide) hk'⟩=emb (delta m):=rfl
  rw[xdF m,ih (by omega),z]
  rw[uCTF _ (uzT k (by omega)).1,eq,<-ih (by omega),xn5 m]
  ring
end ProximityPrize.SubmissionBinaryLower.uxZ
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
local notation "Fld" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing Fld[X]
local notation (priority:=high) "X" =>Polynomial.X
private theorem jRy (p:Fld[X]) (h:p≠0):planeMap p≠0:=
 fun e=>h ((IsFractionRing.injective Fld[X] E) (by simpa using e))
private theorem uA8N:Ndom≠0:=fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
noncomputable def kval (p q r:Fld[X]):E:=
 ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2
noncomputable def qGf {D:ubN} (R:E) (scale:Fld):E:=
 planeMap (C scale)*(planeMap (D.gj 2))^2*R^4
theorem xlp {D:ubN} (S:ubh D) (p q r:Fld[X])
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative):kval p q r≠0:=by
 have Mn:=jRy _ uA8N
 have sat:(planeMap Ndom)^2*kval p q r=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold kval
  field_simp
 have vol:=u4q S (planeMap p) (planeMap q) (planeMap r)
  (planeMap Ndom) (kval p q r)
  (by rw[<- map_pow,p2]) (by rw[<- map_pow,q2]) (by rw[<- map_pow,r2]) sat
 have pn:=jRy _ (mt (uhb _).mp S.hp)
 have qn:=jRy _ (mt (uhb _).mp S.ut9)
 intro e
 exact (mul_ne_zero (pow_ne_zero 2 pn) qn) (by simpa [e] using vol.symm)
theorem uAtO {D:ubN} (S:ubh D) (p q r:Fld[X])
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative):
 (S.Q2.natDegree:ℤ)=spatialDegree (kval p q r)+4194304-2*S.p.natDegree:=by
 have mn:=jRy _ uA8N
 have dn:=jRy _ (mt (uhb _).mp S.hp)
 have qn:=jRy _ (mt (uhb _).mp S.ut9)
 have kn:=xlp S p q r p2 q2 r2
 have sat:(planeMap Ndom)^2*kval p q r=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold kval
  field_simp
 have h:=u4q S (planeMap p) (planeMap q) (planeMap r)
  (planeMap Ndom) (kval p q r)
  (by rw[<- map_pow,p2]) (by rw[<- map_pow,q2]) (by rw[<- map_pow,r2]) sat
 have degrees:=congrArg spatialDegree h
 rw[uc8 (pow_ne_zero 4 mn) (pow_ne_zero 2 kn),
  uc8 (pow_ne_zero 2 dn) qn,udA mn,udA kn,
  udA dn,spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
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
local notation "Fld" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing Fld[X]
local notation (priority:=high) "X" =>Polynomial.X
structure Geometry {D:ubN} (S:ubh D) where
 p:Fld[X]
 q:Fld[X]
 r:Fld[X]
 R:E
 scale:Fld
 pSquare:p^2=(D.gj 2*D.gj 0).derivative
 qSquare:q^2=(D.gj 2*D.gj 1).derivative
 rSquare:r^2=(D.gj 1*D.gj 0).derivative
 qNonzero:q≠0
 RNonzero:R≠0
 scaleNonzero:scale≠0
 fourth:(planeMap q*planeValue S+planeMap p)^2=
  (planeMap Ndom)^2*qGf (D:=D) R scale
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.ubN
open ucP ucB ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 7300
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
local notation (priority:=high) "X" =>Polynomial.X
attribute [local irreducible] Ndom
private noncomputable def uAHL (u:FractionRing L[X]):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem uAkH (u:FractionRing L[X]) (A:Finset L) (h:uAHL u⊆A):
 (∑ x∈A,ord x u)=spatialDegree u:=
 ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private theorem nz (a:K[X]) (an:a≠0):planeMap a≠0:=
 fun z=>an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem mn₀:Ndom≠0:=fun z=>by
 have d:=udu
 rw[z,natDegree_zero] at d
 omega
private theorem mn:planeMap Ndom≠0:=nz _ mn₀
private theorem uDAq (t l a φ ρ k v:ℤ)
 (strict:1000*t+1360*l<334037001+1053*v) (v0:0<=v) (l0:0<=l) (aCap:a<=t)
 (φMin:v-l<=φ) (kMin:4*v-2*l<=k)
 (mass:4*v<=k+2*(a+2*ρ)+4*l) (res:a+4*ρ+4*k+2097152<=9*t-24)
 (degree:1048576+2*φ+2*ρ<=k\/1048576+2*φ+2*ρ<=2*a+4*ρ):False:=by
 rcases degree with h|h<;>omega
theorem uCaN {D:ubN}
 (bn:D.gj 1≠0) (cap: ∀ i,D.k i<=3) (O₀:rationalOdd (udN D)≠0):
 (D.n3:ℤ)-((D.n0+D.n1:ℕ):ℤ)<=spatialDegree (rationalOdd (udN D)):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let f:=ext (udN D)
 let O:=ext (rationalOdd (udN D))
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bn':b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have Mn':M≠0:=(_root_.map_ne_zero ext).mpr mn
 have On:O≠0:=(_root_.map_ne_zero ext).mpr O₀
 have fEq:f=a*b/M:=by
  dsimp only[f,a,b,M,udN]
  rw[map_div₀,map_mul,map_mul]
 have fd:rationalDerivative f=O^2:=by
  dsimp only[f,O]
  rw[uh8]
  exact map_pow ext _ _
 have fn:f≠0:=fEq.symm ▸ div_ne_zero (mul_ne_zero an bn') Mn'
 have fdn:rationalDerivative f≠0:=fd.symm ▸ pow_ne_zero _ On
 let A:=uAHL O ∪ uqV D
 have row (x:L) (_:x∈A):
  uk3 D x<=ord x O+ucY D x:=by
  have a0:0<=ord x a:=by dsimp only[a];rw[ucj];positivity
  have b0:0<=ord x b:=by dsimp only[b];rw[ucj];positivity
  have fdeg:ord x f=ord x a+ord x b-ord x M:=by
   rw[fEq,ord_div x (mul_ne_zero an bn') Mn',ord_mul x an bn']
  have contact (i:I) (ix:x=jK (BinaryIRSProfile.domain i)):
   ((2*D.k i-3:ℕ):ℤ)<=ord x b:=by
   dsimp only[b]
   rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
   have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i)
   change 2*D.k i-3<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at h
   omega
  have nn:0<=ucY D x:=by
   unfold ucY
   split<;>omega
  let m:=2*(uk3 D x-ucY D x)
  have h:m<=ord x f:=by
   unfold m uk3
   by_cases hx:x∈uqV D
   ·rw[if_pos hx]
    obtain ⟨i,hi,ix'⟩:=Finset.mem_map.mp hx
    have hk:D.k i=3:=(Finset.mem_filter.mp hi).2
    have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
    have mo:ord x M=1:=ulo x ⟨i,ix⟩
    have u:=contact i ix
    omega
   rw[if_neg hx]
   by_cases site: ∃ i:I,x=jK (BinaryIRSProfile.domain i)
   ·obtain ⟨i,ix⟩:=site
    have mo:ord x M=1:=ulo x ⟨i,ix⟩
    by_cases hi:2<=D.k i
    ·have u:=contact i ix
     omega
    ·have allow:ucY D x=1:=by
      unfold ucY
      apply if_pos
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
     omega
   ·have mo:ord x M=0:=usX x site
    omega
  have hd:=usS x fn fdn m h
  rw[fd,ord_pow x On] at hd
  unfold m at hd
  change 2*(uk3 D x-ucY D x)-
   2*(uk3 D x-ucY D x)%2<=2*ord x O at hd
  omega
 have res:=Finset.sum_le_sum row
 rw[u8w D cap A Finset.subset_union_right,
  Finset.sum_add_distrib,uAkH O A Finset.subset_union_left] at res
 have lo:=umP D A
 rw[uec jK _ O₀] at res
 omega
theorem uCZ0 {D:ubN} (S:ubh D)
 (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
 4*(D.n3:ℤ)-2*((D.n0+D.n1:ℕ):ℤ)<=spatialDegree (udG p q r):=by
 have h:=BetaKernel.Table.NonzeroFields.uAtO S p q r p2 q2 r2
 change (S.Q2.natDegree:ℤ)=spatialDegree (udG p q r)+4194304-2*S.p.natDegree at h
 have p:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at p
 have g:=S.uARA
 have s₂:=S.U_counts_ineqs.2.1
 have s₃:=S.U_counts_ineqs.2.2.1
 omega
theorem uA9h {D:ubN} (S:ubh D)
 (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
 -2*((D.n0+D.n1:ℕ):ℤ)<=spatialDegree (udG p q r):=by
 have h:=BetaKernel.Table.NonzeroFields.uAtO S p q r p2 q2 r2
 change (S.Q2.natDegree:ℤ)=spatialDegree (udG p q r)+4194304-2*S.p.natDegree at h
 have p:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at p
 have g:=S.uARA
 have s₂:=S.U_counts_ineqs.2.1
 have s₃:=S.U_counts_ineqs.2.2.1
 omega
theorem uCaL {D:ubN} (S:ubh D)
 (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (R:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4)
 (O_ne:rationalOdd (udN D)≠0)
 (cap: ∀ i,D.k i<=3) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
 (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334037001+1053*(D.n3:ℤ)):False:=by
 let a:=planeMap (D.gj 2)
 let M:=planeMap Ndom
 let Q:=planeMap q
 let k:=udG p q r
 let O:=rationalOdd (udN D)
 let H:=(D.f1.map planeMap).eval (planeValue S)
 let u:=ud5 S q r
 let J:=ukS S p q
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 have aN:a≠0:=nz _ D.ucc
 have Qn:Q≠0:=nz _ qn
 have kN:k≠0:=ukF S p q r p2 q2 r2
 have Hform:H=a*(M^3*R^4):=((div_eq_iff aN).mp norm).trans (mul_comm _ _)
 have det:(planeMap p)^2+Q*planeMap r=M^2*k:=by
  unfold M k udG
  rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ mn)]
 have res:=uAVK S (planeMap p) Q (planeMap r) M k
  (by rw[<-map_pow,p2]) (by unfold Q;rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) det
 change planeMap D.ResY=H*M^8*k^4 at res
 have Rn:R≠0:=fun z=>nz _ D.ResY_ne_zero (by
  simp only[res,Hform,z,zero_pow (by decide:(4:ℕ)≠0),mul_zero,zero_mul])
 have result:planeMap D.ResY=a*M^11*R^4*k^4:=by rw[res,Hform];ring
 have dRes:=congrArg spatialDegree result
 rw[spatialDegree_algebraMap,
  uc8 (mul_ne_zero (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn)) (pow_ne_zero _ kN),
  uc8 (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn),
  uc8 aN (pow_ne_zero _ mn),udA mn,udA Rn,udA kN] at dRes
 change (D.ResY.natDegree:ℤ)=spatialDegree (planeMap (D.gj 2))+11*spatialDegree (planeMap Ndom)+
  4*spatialDegree R+4*spatialDegree k at dRes
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,udu] at dRes
 have rp:=D.uABI
 have wf:=D.hWF_lo
 change 5242875<=D.W_F+1 at wf
 change D.ResY.natDegree<=9*D.W_F-26214375+5 at rp
 have resCap:((D.gj 2).natDegree:ℤ)+4*spatialDegree R+4*spatialDegree k+2097152<=9*t-24:=by
  unfold t
  omega
 have aB:=D.uh3 2
 change (D.gj 2).natDegree<=D.W_F+1-5242875 at aB
 have aCap:((D.gj 2).natDegree:ℤ)<=t:=by unfold t;omega
 have norm0:H/a=M^3*R^4+M^4*(0:E)^4:=by
  change (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=_
  rw[norm,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero]
 obtain ⟨γ,g4,gl⟩:=u0r S p q p2 q2 R 0 norm0
 let g:=planeMap (C γ)
 have gn:g≠0:=nz _ (C_ne_zero.mpr (fun z=>ue4.2.1
  (by rw[<-g4,z,zero_pow (by decide:(4:ℕ)≠0)])))
 have gl':J=a*(g*R)^2:=by
  unfold J ukS
  change (Q*planeValue S+planeMap p)/M=_
  rw[show Q*planeValue S+planeMap p=M*a*(g*R)^2 from gl]
  rw[mul_assoc M a,mul_comm M,mul_div_cancel_right₀ _ mn]
 have Jn:J≠0:=gl'.symm ▸ mul_ne_zero aN (pow_ne_zero _ (mul_ne_zero gn Rn))
 have degJ:spatialDegree J=((D.gj 2).natDegree:ℤ)+2*spatialDegree R:=by
  rw[gl',uc8 aN (pow_ne_zero _ (mul_ne_zero gn Rn)),udA (mul_ne_zero gn Rn),
   uc8 gn Rn]
  dsimp only[a,g]
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  norm_num
 have mass:4*(D.n3:ℤ)<=spatialDegree k+2*(((D.gj 2).natDegree:ℤ)+2*spatialDegree R)+4*l:=by
  rw[<-degJ]
  exact uCaU S p q r bn qn p2 q2 r2 cap Jn
 have kMin:4*(D.n3:ℤ)-2*l<=spatialDegree k:=uCZ0 S p q r p2 q2 r2
 have φMin:(D.n3:ℤ)-l<=spatialDegree O:=uCaN bn cap O_ne
 have uq:=(u4w S p q r p2 q2 r2 R 0 norm0).1
 have uEq:u=O*R^2:=by
  unfold u ud5
  rw[add_comm (planeMap r),uq]
  change (M^2*(O*R^2+Q*(0:E)^2))/M^2=_
  rw[zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,mul_comm (M^2),
   mul_div_cancel_right₀ _ (pow_ne_zero _ mn)]
 have eqE:spatialDegree (Q*u)=1048576+2*spatialDegree O+2*spatialDegree R:=by
  rw[uEq,uc8 Qn (mul_ne_zero O_ne (pow_ne_zero _ Rn)),
   uc8 O_ne (pow_ne_zero _ Rn),udA Rn]
  dsimp only[Q]
  rw[spatialDegree_algebraMap,utm bn q qn q2 width O_ne]
  ring
 have Eu:Q*u ≠0:=by rw[uEq];exact mul_ne_zero Qn (mul_ne_zero O_ne (pow_ne_zero _ Rn))
 have rel:Q*u=k+planeMap (C (Ndom.coeff 1))*a^2*R^4:=
  utn S p q r p2 q2 r2 R 0 norm0
 have Ln:planeMap (C (Ndom.coeff 1))≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have b:=ukm (rel ▸ Eu)
 rw[<-rel,eqE,uc8 (mul_ne_zero Ln (pow_ne_zero _ aN)) (pow_ne_zero _ Rn),
  uc8 Ln (pow_ne_zero _ aN),udA aN,udA Rn] at b
 dsimp only[a] at b
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C] at b
 have castb:1048576+2*spatialDegree O+2*spatialDegree R<=
  max (spatialDegree k) (2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R):=by
  simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_add] using b
 exact uDAq t l _ _ _ _ (D.n3:ℤ) gate (by positivity) (by unfold l;positivity) aCap
  φMin kMin mass resCap (le_max_iff.mp castb)
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
local notation (priority:=high) "X" =>Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
 (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
private theorem uBAq {D:ubN} {s:ubh D} {p q r:K[X]}
 (d:NativeNonzeroSquareData s p q r)
 (kn:udG p q r≠0) (un:ud5 s q r≠0)
 (qn:planeMap q≠0) (x:L):
 (ord x (ext (udG p q r))+
  ord x (ext (ud5 s q r))+ord x (ext (planeMap q)))%2=0:=by
 have det:udG p q r=d.determinant^2:=by
  unfold udG
  rw[d.determinant_sq,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have shift:ud5 s q r*planeMap q=(planeMap q*d.T)^2:=by
  unfold ud5
  rw[add_comm,d.centre]
  rw[show planeMap q*(planeMap Ndom)^2*d.T^2=planeMap q*d.T^2*(planeMap Ndom)^2 by ring,
   mul_div_cancel_right₀ _ (pow_ne_zero 2 Mn)]
  ring
 have h:=mul_ne_zero kn (mul_ne_zero un qn)
 have prod:udG p q r*(ud5 s q r*planeMap q)=
  (d.determinant*(planeMap q*d.T))^2:=by rw[det,shift,<-mul_pow]
 have ne:ext (d.determinant*(planeMap q*d.T))≠0:=by
  apply (_root_.map_ne_zero ext).mpr
  intro eq
  rw[eq,zero_pow (by decide:(2:ℕ)≠0)] at prod
  exact h prod
 have eq:=congrArg (fun u:E=>ord x (ext u)) prod
 simp only[map_mul,map_pow] at eq
 rw[ord_mul x ((_root_.map_ne_zero ext).mpr kn)
  (mul_ne_zero ((_root_.map_ne_zero ext).mpr un) ((_root_.map_ne_zero ext).mpr qn)),
  ord_mul x ((_root_.map_ne_zero ext).mpr un) ((_root_.map_ne_zero ext).mpr qn)] at eq
 simp only[map_mul] at ne
 rw[ord_pow x ne] at eq
 omega
private theorem uCek (u c i a:ℤ)
 (hi:0<=i) (hc:0<=c) (par:u%2=0) (raw:5*c+a%2<=u+5*i):
 4*c+2*(a%2)<=u+6*i:=by omega
private theorem uCBB (x:L) {a M Q V P R:G}
 (an:a≠0) (mn:M≠0) (qn:Q≠0) (mo:ord x M=1)
 (ao:ord x a=2) (qo:1<=ord x Q)
 (pn:P=0\/1<=ord x P)
 (vn:V≠0) (vo:ord x V=1-2*ord x Q)
 (ad:rationalDerivative (a*V)=0\/0<=ord x (rationalDerivative (a*V)))
 (line:Q*V+P=M*(a*R^2)):False:=by
 have av:ord x (a*V)=3-2*ord x Q:=by rw[ord_mul x an vn];omega
 obtain ⟨nz',de⟩:=uq2 x (mul_ne_zero an vn) (by omega)
 have pos:=ad.resolve_left nz'
 have q1:ord x Q=1:=by omega
 have qv:ord x (Q*V)=0:=by rw[ord_mul x qn vn];omega
 have val:Q*V+P≠0/\ord x (Q*V+P)=0:=by
  rcases pn with pz|p1
  ·rw[pz,add_zero];exact ⟨mul_ne_zero qn vn,qv⟩
  ·by_cases hp:P=0
   ·rw[hp,add_zero];exact ⟨mul_ne_zero qn vn,qv⟩
   obtain ⟨n,h⟩:=uiJ x (mul_ne_zero qn vn) hp (by omega)
   exact ⟨n,h.trans qv⟩
 rw[line] at val
 have rn:R≠0:=by
  intro eq
  apply val.1
  rw[eq,zero_pow (by decide:(2:ℕ)≠0),mul_zero,mul_zero]
 have zz:=val.2
 rw[ord_mul x mn (mul_ne_zero an (pow_ne_zero _ rn)),
  ord_mul x an (pow_ne_zero _ rn),ord_pow x rn] at zz
 omega
private theorem uCA9 (x:L) {a M Q V P R:G} {m K₀ U₀:ℤ}
 (an:a≠0) (mn:M≠0) (qn:Q≠0) (mo:ord x M=1)
 (ap:1<=ord x a) (aq:ord x a<=2*ord x Q)
 (pn:P=0\/1<=ord x P) (m0:0<=m) (mq:m<=2*ord x Q)
 (kc:2*((m+1)/2)<=K₀) (uc: -U₀<=max 0 (2*m-ord x Q))
 (deep:0<m->V≠0/\ord x V=1-m)
 (ad:rationalDerivative (a*V)=0\/0<=ord x (rationalDerivative (a*V)))
 (line:Q*V+P=M*(a*R^2))
 (odd:ord x a%2<=K₀+U₀+ord x Q)
 (par:(K₀+U₀+ord x Q)%2=0):
 4<=ord x a+2*(K₀+U₀+ord x Q):=by
 by_contra! bad
 have ao:ord x a=2:=by omega
 have me:m=2*ord x Q:=by omega
 obtain ⟨vn,vo⟩:=deep (by omega)
 exact uCBB x an mn qn mo ao (by omega) pn vn (by omega) ad line
private theorem uAuX {D:ubN} {s:ubh D} {p q r:K[X]}
 (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
 (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
 (cap:∀ i,D.k i<=3)
 (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
 (j:I) (ix:x=jK (BinaryIRSProfile.domain j)) (hj:j∈ujU D):
 let k:=ext (udG p q r)
 let u:=ext (ud5 s q r)
 let Q:=ext (planeMap q)
 let a:=ext (planeMap (D.gj 2))
 4<=ord x a+2*(ord x k+ord x u+ord x Q+4*ucY D x-6*udQ D x)/\
  (2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j)\/
   2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let v:=ext (planeValue s)
 let P₀:=ext (planeMap p)
 let Q₀:=ext (planeMap q)
 let B₀:=ext (planeMap r)
 let k:=ext (udG p q r)
 let u:=ext (ud5 s q r)
 let i₀:=ucY D x
 let c₀:=udQ D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 let l:=ext (planeMap (C (Ndom.coeff 1)))
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have lc:ord x l=0:=uiZ x _
 have ab:l*(a*b)=M*Q₀^2:=by
  simpa only [l,a,b,M,Q₀,map_mul,map_pow] using congrArg (fun z =>ext (planeMap z)) d.q_square
 have abOrd:=congrArg (ord x) ab
 rw[ord_mul x ln (mul_ne_zero aN bN),lc,zero_add,ord_mul x aN bN,
  ord_mul x mN (pow_ne_zero 2 qN),ord_pow x qN] at abOrd
 change ord x a+ord x b=ord x M+2*ord x Q₀ at abOrd
 have cs:c₀=0\/c₀=1:=by unfold c₀ udQ;split<;>simp
 have det:M ^ 2*k=P₀ ^ 2+Q₀*B₀:=by
  have h:(planeMap Ndom) ^ 2*udG p q r=(planeMap p) ^ 2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P₀,Q₀,B₀,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M ^ 2*u=B₀+Q₀*v ^ 2:=by
  have h:(planeMap Ndom) ^ 2*ud5 s q r=planeMap r+planeMap q*(planeValue s) ^ 2:=by
   unfold ud5
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,B₀,Q₀,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0<=ord x (ext (planeMap p)):=by rw[ucj];positivity
 have a0:0<=ord x a:=poll _
 have b0:0<=ord x b:=poll _
 let shiftedV (y:K):=ext (planeValue s+planeMap (C y))
 let shiftedP (y:K):=ext (planeMap (p+q*C y))
 let shiftedR (y:K):=ext (planeMap (r+q*(C y) ^ 2))
 obtain ⟨two,root⟩:=(Finset.mem_filter.mp hj).2
 have hi:2<=D.k j:=two.ge
 have me:ord x M=1:=ulo x ⟨j,ix⟩
 have cr:=upg D j x ix
 have low:i₀=0:=by
  unfold i₀ ucY
  apply if_neg
  intro hx
  obtain ⟨i,mi,h⟩:=Finset.mem_map.mp hx
  change jK (BinaryIRSProfile.domain i)=x at h
  have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
  have bad:=(Finset.mem_filter.mp mi).2
  rw[ij] at bad;omega
 let y:=D.y j
 let yy:=ext (planeMap (C y))
 have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
 have pY:shiftedP y=P₀+Q₀*yy:=by simp only[shiftedP,P₀,Q₀,yy,map_add,map_mul]
 have rY:shiftedR y=B₀+Q₀*yy ^ 2:=by simp only[shiftedR,B₀,Q₀,yy,map_add,map_mul,map_pow]
 obtain ⟨e₁,e₂,e₃⟩:=uuy Q₀ P₀ B₀ v yy
 have dY:M ^ 2*k=(shiftedP y) ^ 2+Q₀*shiftedR y:=by rw[pY,rY,e₂];exact det
 have uY:M ^ 2*u=shiftedR y+Q₀*(shiftedV y) ^ 2:=by rw[vY,rY,e₃];exact quo
 have credit:c₀=(if D.k j=3 then 1 else 0):=cr
 have c0:0<=c₀:=by rw[credit];split<;>omega
 have co:=uADj s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
 have co':(shiftedP y=0\/1+2*c₀<=ord x (shiftedP y))/\2*c₀<=ord x Q₀/\
  (shiftedR y=0\/2+2*c₀<=ord x (shiftedR y))/\
  (shiftedV y≠0->ord x (shiftedV y)<=0->
   (shiftedP y=0\/3+4*c₀<=2*ord x (shiftedP y)+ord x (shiftedV y))/\
   1+4*c₀<=2*ord x Q₀+ord x (shiftedV y)/\
    (shiftedR y=0\/5+4*c₀<=2*ord x (shiftedR y)+ord x (shiftedV y))):=by
  rw[credit];exact co
 obtain ⟨pC,qC,rC,mix⟩:=co'
 obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=uADn (p:=shiftedP y) (q:=Q₀)
  (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
  x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
 have b1:1<=ord x b:=by
  dsimp only[b]
  rw[ix,ucj,<- eq_rootMultiplicity_map (jK).injective]
  have d:=(rootMultiplicity_pos bn).mpr (upT j hi)
  omega
 obtain ⟨ad,bd⟩:=u4x s j (cap j)
 have ad':rationalDerivative (a*shiftedV y)=0\/0<=ord x (rationalDerivative (a*shiftedV y)):=by
  dsimp only[a,shiftedV]
  rw[<- map_mul,uh8,ix]
  exact uqD _ _ 0 (ad.imp_right ((Int.natCast_nonneg _).trans ·))
 let R:=ext (planeMap (C d.gamma)*d.R)
 have line:Q₀*shiftedV y+shiftedP y=M*(a*R^2):=by
  rw[vY,pY,e₁]
  have hl:=d.line
  rw[d.polar_eq] at hl
  simpa only [Q₀,v,P₀,M,a,R,map_mul,map_add,map_pow] using congrArg ext hl
 have ap:1<=ord x a:=by
  dsimp only[a]
  rw[ix,ucj,<- eq_rootMultiplicity_map (jK).injective]
  have hh:=(rootMultiplicity_pos D.ucc).mpr (show (D.gj 2).IsRoot (BinaryIRSProfile.domain j) from root)
  omega
 have ze:c₀=0:=by rw[credit,two];decide
 have odd:=(uBOR d p0 bn qn p2 q2 r2 cap primitive x).2.1
 change 5*c₀+ord x a%2<=ord x k+ord x u+ord x Q₀+5*i₀ at odd
 have par:=uBAq d (ukF s p q r p2 q2 r2)
  (ukT s p0 q r q2 r2) (nz _ qn) x
 constructor
 case right =>
  have g:2<=ord x a\/2<=ord x b:=by omega
  dsimp only[a,b] at g
  rw[ix,ucj,ucj,<- eq_rootMultiplicity_map (jK).injective,
   <- eq_rootMultiplicity_map (jK).injective] at g
  omega
 change 4<=ord x a+2*(ord x k+ord x u+ord x Q₀+4*i₀-6*c₀)
 simp only [low,ze,mul_zero,add_zero,zero_add,sub_zero] at odd pC mC kC ⊢
 exact uCA9 x aN mN qN me ap (by clear * - b1 me abOrd;omega) pC m0 mC kC uC deep ad' line odd par
private theorem sqGate_arith_w4 {qa aa i c tv rv kv dh sl:ℤ}
 (q0:0<=qa) (a0:0<=aa) (i01:i=0\/i=1) (c01:c=0\/c=1)
 (kl:2*c-i<=kv) (hi:2*c<=qa) (ha:aa<=2*qa+i-2*c)
 (dh0:0<=dh) (hdh:dh=2*qa+tv+i-3*c)
 (oddb:aa%2<=2*dh+i+c) (sl_eq:sl=2*dh+i-aa%2+2*c)
 (tp:min kv (qa+tv)<=aa+2*rv):
 0<=sl/\dh+c<=sl/\4*rv+aa-3*tv>=-3*sl:=by
 have odd01:aa%2=0\/aa%2=1:=by omega
 have tp1:2*c-i<=aa+2*rv\/qa+tv<=aa+2*rv:=by omega
 rcases tp1 with h1|h1<;>omega
private theorem sqGate_arith_a {qa aa i c tv dh sl j w_ord exact_o:ℤ}
 (q0:0<=qa) (a0:0<=aa) (i01:i=0\/i=1) (c01:c=0\/c=1) (j01:j=0\/j=1)
 (ha:aa<=2*qa+i-2*c) (dh0:0<=dh) (hdh:dh=2*qa+tv+i-3*c)
 (oddb:aa%2<=2*dh+i+c) (sl_eq:sl=2*dh+i-aa%2+2*c)
 (hmx:0<qa-dh-c) (hw:2*w_ord=3*qa-aa+i-3*c-dh)
 (heo:exact_o=j-aa-i+dh+3*c) (hlow:4*exact_o>=-aa-5)
 (ds:2*qa<=2*dh+4*c\/2*qa-aa<=dh+c\/aa<=dh):
 aa<=i+7*sl:=by
 have odd01:aa%2=0\/aa%2=1:=by omega
 have h3a:3*aa<=4*dh+12*c+4*(j-i)+5:=by omega
 by_cases hsl:1<=sl
 ·omega
 ·rcases ds with h1|h1|h1<;>omega
private theorem sqGate_arith_gv {u s du:ℤ} (hs:0<=s) (hu:-3*s<=u) (hgv:u-u%2<=du):
 -4*s<=du:=by omega
private theorem sqGate_arith_deg {U De Dq B loadTotal A_deg t_d dz z_d:ℤ}
 (hsmall:U<10000) (dpos:1<=Dq) (dge:5<=De) (L0:0<=loadTotal)
 (Bbd:B<=10*De-10*Dq-30) (hL:loadTotal=U-De-2*Dq)
 (A_hi:A_deg<=366181) (lo_deg:-4*loadTotal<=dz)
 (hi_deg:dz<=z_d-1) (Z_deg:z_d<=B+A_deg+t_d)
 (ht_d:2*t_d=2*Dq-1048576-De):False:=by omega
set_option maxRecDepth 10000 in
private theorem zn8 {D:ubN} {s:ubh D} {p q r:K[X]}
 (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (cap: ∀ i,D.k i<=3)
 (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
 let t:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let e:=spatialDegree (planeMap q)+spatialDegree (ud5 s q r)
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 (q.natDegree:ℤ)<=t-1->
 2*(q.natDegree:ℤ)-t+2<=(D.gj 2).natDegree->
 5*(D.n3:ℤ)+z<=e+2*(q.natDegree:ℤ)+3*l->
 2*e+ε<=2*(q.natDegree:ℤ)+2*t-2097159->
 240000<=t->10000<=4*t+3*l-z-1048576-4*D.n3:=by
 dsimp only
 intro qcap acap odd capε ht
 let t:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let e:=spatialDegree (planeMap q)+spatialDegree (ud5 s q r)
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let Q_deg:ℤ:=q.natDegree
 let A_deg:ℤ:=(D.gj 2).natDegree
 let v:ℤ:=D.n3
 let U:=4*t+3*l-z-1048576-4*v
 let loadTotal:=e+2*Q_deg+3*l-z-4*v
 let Dq:=t-Q_deg
 let De:=2*t-1048576-e
 let B:=t-A_deg-4+4*ε-4*Dq+2*De
 change Q_deg<=t-1 at qcap
 change 2*Q_deg-t+2<=A_deg at acap
 change 5*v+z<=e+2*Q_deg+3*l at odd
 change 2*e+ε<=2*Q_deg+2*t-2097159 at capε
 change 240000<=t at ht
 change 10000<=U
 by_contra! small
 have dpos:1<=Dq:=by clear*-qcap;unfold Dq;omega
 have ep:0<=ε:=le_max_left _ _
 have dge:5<=De:=by clear*-capε ep qcap;unfold De;omega
 have Bbd:B<=10*De-10*Dq-30:=by clear*-acap capε;unfold B De Dq;omega
 have hL:loadTotal=U-De-2*Dq:=by unfold loadTotal U De Dq;ring
 have v_le_L:v<=loadTotal:=by clear*-odd;unfold loadTotal;omega
 have v0:0<=v:=Int.natCast_nonneg _
 have L0:0<=loadTotal:=by clear*-v_le_L v0;omega
 have A_le_t:A_deg<=t:=by
  have h:=D.uh3 2
  have hlo:=D.hWF_lo
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at h
  change 5242875<=D.W_F+1 at hlo
  clear*-h hlo;unfold A_deg t;omega
 let M:=planeMap Ndom
 let H:=(D.f1.map planeMap).eval (planeValue s)
 let a:=planeMap (D.gj 2)
 let b:=planeMap (D.gj 1)
 let c0:=planeMap (D.gj 0)
 let Q:=planeMap q
 let k:=udG p q r
 let u:=ud5 s q r
 let lam:=planeMap (C (Ndom.coeff 1))
 let w:=d.R/d.T
 have aN:a≠0:=nz _ D.ucc
 have bN:b≠0:=nz _ bn
 have Qn:Q≠0:=nz _ qn
 have mn:M≠0:=Mn
 have lamN:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have md:rationalDerivative M=lam:=by
  dsimp only[M,lam]
  rw[ufU,ue4.1]
 have mDn:rationalDerivative M≠0:=md.symm ▸ lamN
 have mU:ord (0:K) (rationalDerivative M)=0:=by rw[md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have hn:H≠0:=(u4a (0:K) aN mn d.T_ne mDn mU d.normal).1
 have h:=uA9p s hn
 change spatialDegree H<=t+4194300+4*ε at h
 let resid:=w^4+M
 have he:H=(a*M^3*d.T^4)*resid:=by
  have eq:=(div_eq_iff aN).mp d.normal
  change H=((M^3*d.R^4+M^4*d.T^4)*a) at eq
  unfold resid w
  rw[eq,div_pow]
  have tt:d.T^4≠0:=pow_ne_zero _ d.T_ne
  rw[show a*M^3*d.T^4*(d.R^4/d.T^4+M)=a*M^3*(d.R^4+M*d.T^4) by
   rw[mul_add]
   have hr:d.T^4*(d.R^4/d.T^4)=d.R^4:=by rw[mul_comm,div_mul_cancel₀ _ tt]
   rw[mul_assoc (a*M^3),hr]
   ring]
  ring
 have xn:resid≠0:=fun ez=>hn (by rw[he,ez,mul_zero])
 have kn:k≠0:=ukF s p q r p2 q2 r2
 have un:u≠0:=ukT s p0 q r q2 r2
 have ue:u=Q*d.T^2:=by
  unfold u ud5
  rw[add_comm,d.centre]
  change (Q*M^2*d.T^2)/M^2=_
  rw[show Q*M^2*d.T^2=Q*d.T^2*M^2 by ring,mul_div_cancel_right₀ _ (pow_ne_zero 2 mn)]
 have ed:e=2*Q_deg+2*spatialDegree d.T:=by
  unfold e
  change spatialDegree Q+spatialDegree u=_
  rw[ue,uc8 Qn (pow_ne_zero _ d.T_ne),udA d.T_ne,spatialDegree_algebraMap]
  unfold Q_deg
  ring
 have ht_d:2*spatialDegree d.T=2*Dq-1048576-De:=by
  clear*-ed;unfold De Dq;omega
 have Xdeg:spatialDegree resid<=B:=by
  have eq:=congrArg spatialDegree he
  rw[uc8 (mul_ne_zero (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ d.T_ne)) xn,
   uc8 (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ d.T_ne),
   uc8 aN (pow_ne_zero _ mn),udA mn,udA d.T_ne] at eq
  have mdg:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
  have adg:spatialDegree a=A_deg:=spatialDegree_algebraMap _
  rw[mdg,adg] at eq
  clear*-eq h ed
  unfold B De Dq
  push_cast at eq ed
  omega
 have Bsmall:B<2097152:=by clear*-Bbd hL L0 dpos dge small;omega
 have wd:spatialDegree w=524288:=by
  have mdg:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
  have wn0:w≠0:=by
   intro zz
   have XX:resid=M:=by unfold resid;rw[zz,zero_pow (by decide),zero_add]
   rw[XX,mdg] at Xdeg
   clear*-Xdeg Bsmall;omega
  by_contra! e'
  have neq:spatialDegree (w^4)≠spatialDegree M:=by rw[udA wn0,mdg];push_cast;clear*-e';omega
  rcases lt_or_gt_of_ne neq with hlt|hlt
  ·unfold resid at Xdeg
   rw[(usV (pow_ne_zero _ wn0) mn hlt).2,mdg] at Xdeg
   clear*-Xdeg Bsmall;omega
  ·unfold resid at Xdeg
   rw[add_comm,(usV mn (pow_ne_zero _ wn0) hlt).2] at Xdeg
   clear*-Xdeg Bsmall hlt mdg;omega
 have wn:w≠0:=by
  intro zz
  rw[zz] at wd
  have zz0:spatialDegree (0:E)=0:=by simp[spatialDegree]
  clear*-wd zz0;omega
 have Rn:d.R≠0:=fun zz=>wn (by unfold w;rw[zz,zero_div])
 have oe {f:E} (hf:f≠0):ext f≠0:=(_root_.map_ne_zero ext).mpr hf
 have gammaN:d.gamma≠0:=by
  intro ee
  have hg:=d.gamma4
  rw[ee,zero_pow (by decide)] at hg
  exact ue4.2.1 hg.symm
 have gam:planeMap (C d.gamma)≠0:=nz _ (C_ne_zero.mpr gammaN)
 have gam4:(planeMap (C d.gamma))^4=lam:=by
  dsimp only[lam]
  rw[<-map_pow,<-C_pow,d.gamma4]
 have pn:d.polar≠0:=by rw[d.polar_eq];exact mul_ne_zero aN (pow_ne_zero _ (mul_ne_zero gam Rn))
 have ke:k=d.determinant^2:=by
  unfold k udG
  rw[d.determinant_sq,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ mn)]
 have detn:d.determinant≠0:=fun ee=>kn (by rw[ke,ee,zero_pow (by decide)])
 have pe:d.polar=d.determinant+Q*d.T:=by
  rw[d.uAc5,add_comm (Q*d.T) d.polar,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have qsq_ext:ext lam*(ext a*ext b)=ext M*(ext Q)^2:=by
  simpa only[lam,a,b,M,Q,map_mul,map_pow] using congrArg (fun f => ext (planeMap f)) d.q_square
 let lead:=((D.gj 2).map jK).roots.toFinset
 let qa (x:L):ℤ:=ord x (ext Q)
 let aa (x:L):ℤ:=ord x (ext a)
 let odd (x:L):ℤ:=aa x%2
 let slack (x:L):ℤ:=ord x (ext u)+3*qa x+3*ucY D x-4*udQ D x-odd x
 have z_le_A:z<=A_deg:=by
  let set0:=support (ext a) ∪ lead
  have ax0:∑ x∈set0,aa x=A_deg:=by
   have:=ujZ a aN set0 Finset.subset_union_left
   rwa[spatialDegree_algebraMap] at this
  have os0:∑ x∈set0,odd x=z:=by
   have e':=unq jK (D.gj 2) D.ucc set0 Finset.subset_union_right
   unfold z
   rw[e',Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,aa,a]
   rw[ucj];clear*-;omega
  rw[<-os0,<-ax0]
  apply Finset.sum_le_sum
  intro x _
  have a0:0<=aa x:=by unfold aa a;rw[ucj];positivity
  clear*-a0;unfold odd;omega
 have t_hi:t<=366181:=by clear*-z_le_A A_le_t v_le_L hL dpos dge small;unfold U at small hL;have:0<=l:=Int.natCast_nonneg _;omega
 have A_hi:A_deg<=366181:=by clear*-A_le_t t_hi;omega
 have l_hi:l<=126181:=by clear*-z_le_A A_le_t v_le_L hL dpos dge small ht;unfold U at small hL;omega
 have A_lo:230008<=A_deg:=by clear*-acap ht hL L0 dpos dge small;unfold Dq at *;omega
 let yv:=planeValue s
 let yv0:=yv+M*d.T
 have Y0_sq:ext Q*(ext yv0)^2=ext (planeMap r):=by
  have hc:Q*yv^2+Q*(M^2*d.T^2)=planeMap r:=by
   have:=d.centre
   change Q*yv^2+planeMap r=Q*M^2*d.T^2 at this
   linear_combination this+(Q*M^2*d.T^2-planeMap r)*CharTwo.two_eq_zero (R:=E)
  have hY0:Q*yv0^2=planeMap r:=by
   unfold yv0
   rw[add_pow_char _ _ 2,mul_pow,mul_add]
   exact hc
  simpa only[map_mul,map_pow] using congrArg ext hY0
 have loc_j (x:L):ord x (ext M)=0\/ord x (ext M)=1:=by
  by_cases hx:∃ i:I,x=jK (BinaryIRSProfile.domain i)
  ·exact Or.inr (ulo x hx)
  ·exact Or.inl (usX x hx)
 have loc_b (x:L):ord x (ext b)=ord x (ext M)+2*qa x-aa x:=by
  have hord:=congrArg (ord x) qsq_ext
  rw[ord_mul x (oe lamN) (mul_ne_zero (oe aN) (oe bN)),
   ord_mul x (oe aN) (oe bN),ord_mul x (oe mn) (pow_ne_zero 2 (oe Qn)),
   ord_pow x (oe Qn),uiZ] at hord
  dsimp only[qa,aa];clear*-hord;omega
 have loc_Y0 (x:L) (hy:ext yv0≠0):4*ord x (ext yv0)>=ord x (ext M)-aa x-1:=by
  have hr_ne:ext (planeMap r)≠0:=by
   rw[<-Y0_sq];exact mul_ne_zero (oe Qn) (pow_ne_zero 2 hy)
  have r_ne:r≠0:=fun zr=>hr_ne (by simp[zr])
  have bc_deriv_ne:(D.gj 1*D.gj 0).derivative≠0:=by
   intro zd;exact r_ne (mul_self_eq_zero.mp (by rw[<-pow_two,r2,zd]))
  have bc_ne:D.gj 1*D.gj 0≠0:=fun zb=>bc_deriv_ne (by rw[zb,derivative_zero])
  have hc0_ne:ext c0≠0:=oe (nz _ (fun z0=>bc_ne (by simp[z0])))
  have h_eq:rationalDerivative (ext b*ext c0)=(ext (planeMap r))^2:=by
   dsimp only[b,c0]
   rw[<-map_mul,<-map_mul,uh8,ufU,<-r2,map_pow,map_pow]
  have h_dne:rationalDerivative (ext b*ext c0)≠0:=by
   rw[h_eq];exact pow_ne_zero 2 hr_ne
  have h_gv:=ugV x (mul_ne_zero (oe bN) hc0_ne) h_dne
  rw[h_eq,ord_pow x hr_ne,ord_mul x (oe bN) hc0_ne] at h_gv
  have hc0_nn:0<=ord x (ext c0):=by unfold c0;rw[ucj];positivity
  have h_y0:=congrArg (ord x) Y0_sq
  rw[ord_mul x (oe Qn) (pow_ne_zero 2 hy),ord_pow x hy] at h_y0
  have hb:=loc_b x
  dsimp only[qa] at h_y0 hb
  clear*-h_gv hc0_nn h_y0 hb;omega
 have aMT_reg (x:L) (hd:rationalDerivative (ext (a*M*d.T))≠0):
  0<=ord x (rationalDerivative (ext (a*M*d.T))):=by
  have hsplit:ext (a*M*d.T)=ext a*ext yv+ext (a*yv0):=by
   have hm:a*M*d.T=a*yv+a*yv0:=by
    unfold yv0 yv
    linear_combination -(a*planeValue s)*CharTwo.two_eq_zero (R:=E)
   rw[hm,map_add,map_mul]
  rw[hsplit,ufR] at hd ⊢
  have h1:0<=ord x (rationalDerivative (ext a*ext yv)):=u1m s 2 x
  have h2 (hd2:rationalDerivative (ext (a*yv0))≠0):
   0<=ord x (rationalDerivative (ext (a*yv0))):=by
   have hay:ext (a*yv0)≠0:=fun z0=>hd2 (by rw[z0,umm])
   have hy0:ext yv0≠0:=fun z0=>hay (by rw[map_mul,z0,mul_zero])
   have hord:4*ord x (ext (a*yv0))>=3*aa x+ord x (ext M)-1:=by
    rw[map_mul,ord_mul x (oe aN) hy0]
    have ly:=loc_Y0 x hy0
    dsimp only[aa] at ly ⊢;clear*-ly;omega
   have ha0:0<=aa x:=by unfold aa a;rw[ucj];positivity
   have hj0:0<=ord x (ext M):=by rcases loc_j x with h0|h1<;>simp[*]
   have gv:=ugV x hay hd2
   clear*-hord ha0 hj0 gv;omega
  by_cases d1:rationalDerivative (ext a*ext yv)=0
  ·rw[d1,zero_add] at hd ⊢;exact h2 hd
  ·by_cases d2:rationalDerivative (ext (a*yv0))=0
   ·rw[d2,add_zero];exact h1
   ·have tri:=ulG x d1 d2 hd
    have h2':=h2 d2
    clear*-tri h1 h2';omega
 have loc_facts (x:L):
  (0<=slack x)/\
  (4*ord x (ext d.R)+aa x-3*ord x (ext d.T)>=-3*slack x)/\
  (ord x (ext a)<=ucY D x+7*slack x\/rationalDerivative (ext (b*M*d.T))≠ext ((M*Q/(planeMap (C d.gamma)^2*a))^2*(lam*a*d.T/resid))):=by
  have row:=zR1 d p0 bn qn p2 q2 r2 cap primitive x
  change (6*udQ D x<=ord x (ext k)+ord x (ext u)+qa x+4*ucY D x/\
   5*udQ D x+odd x<=ord x (ext k)+ord x (ext u)+qa x+5*ucY D x/\
   6*udQ D x<=ord x (ext u)+3*qa x+2*ucY D x/\
   5*udQ D x+odd x<=ord x (ext u)+3*qa x+3*ucY D x)/\
   (let delta:=ord x (ext u)+3*qa x+2*ucY D x-6*udQ D x
    4*udQ D x-2*ucY D x<=ord x (ext k)/\2*udQ D x<=qa x/\aa x<=2*qa x+ucY D x-2*udQ D x/\
    (2*qa x<=delta+4*udQ D x\/2*qa x-aa x<=delta/2+udQ D x\/aa x<=delta/2)) at row
  let i:=ucY D x
  let c:=udQ D x
  let tv:=ord x (ext d.T)
  let rv:=ord x (ext d.R)
  let kv:=ord x (ext d.determinant)
  let pv:=ord x (ext d.polar)
  let dh:=2*qa x+tv+i-3*c
  have hkv:ord x (ext k)=2*kv:=by rw[ke,map_pow,ord_pow x (oe detn)];rfl
  have htv:ord x (ext u)=qa x+2*tv:=by
   rw[ue,map_mul,map_pow,ord_mul x (oe Qn) (pow_ne_zero _ (oe d.T_ne)),ord_pow x (oe d.T_ne)]
   rfl
  have hpv:pv=aa x+2*rv:=by
   unfold pv
   rw[d.polar_eq,map_mul,map_pow,map_mul,ord_mul x (oe aN) (pow_ne_zero _ (mul_ne_zero (oe gam) (oe Rn))),
    ord_pow x (mul_ne_zero (oe gam) (oe Rn)),ord_mul x (oe gam) (oe Rn),uiZ]
   simp only[zero_add];rfl
  have tp:min kv (qa x+tv)<=aa x+2*rv:=by
   have h':ext d.polar=ext d.determinant+ext Q*ext d.T:=by rw[pe,map_add,map_mul]
   have tri:=ulG x (oe detn) (mul_ne_zero (oe Qn) (oe d.T_ne)) (h' ▸ oe pn)
   rw[ord_mul x (oe Qn) (oe d.T_ne),<-h'] at tri
   exact tri.trans hpv.le
  have i01:i=0\/i=1:=by unfold i ucY;split<;>simp
  have c01:c=0\/c=1:=by unfold c udQ;split<;>simp
  have q0:0<=qa x:=by unfold qa Q;rw[ucj];positivity
  have a0:0<=aa x:=by unfold aa a;rw[ucj];positivity
  have kl:2*c-i<=kv:=by have h':=row.2.1;clear*-h' hkv;omega
  have hi:2*c<=qa x:=row.2.2.1
  have ha:aa x<=2*qa x+i-2*c:=row.2.2.2.1
  have dh0:0<=dh:=by have h':=row.1.2.2.1;clear*-h' htv;unfold dh;omega
  have oddb:aa x%2<=2*dh+i+c:=by have h':=row.1.2.2.2;clear*-h' htv;unfold dh odd at *;omega
  have sl_eq:slack x=2*dh+i-aa x%2+2*c:=by clear*-htv;unfold slack dh odd i c;omega
  have ⟨sl0,sl_ge,w4_bd⟩:=sqGate_arith_w4 q0 a0 i01 c01 kl hi ha dh0 rfl oddb sl_eq tp
  refine ⟨sl0,w4_bd,?_⟩
  by_cases hder:rationalDerivative (ext (b*M*d.T))=ext ((M*Q/(planeMap (C d.gamma)^2*a))^2*(lam*a*d.T/resid))
  ·left
   by_cases hmx:qa x-dh-c<=0
   ·change aa x<=i+7*slack x
    clear*-ha sl0 sl_ge hmx dh0 c01;omega
   ·have hmx':0<qa x-dh-c:=by clear*-hmx;omega
    have large:qa x+tv<kv:=by clear*-hmx' kl;unfold dh at *;omega
    have dp:pv=qa x+tv:=by
     have e':ext d.polar=ext d.determinant+ext Q*ext d.T:=by rw[pe,map_add,map_mul]
     have ordT:=ord_mul x (oe Qn) (oe d.T_ne)
     unfold pv
     rw[e',add_comm]
     exact (uiJ x (mul_ne_zero (oe Qn) (oe d.T_ne)) (oe detn) (by simpa only[ordT] using large)).2.trans ordT
    have hwo:ord x (ext w)=rv-tv:=by unfold w rv tv;rw[map_div₀,ord_div x (oe Rn) (oe d.T_ne)]
    have w_ord:2*ord x (ext w)=3*qa x-aa x+i-3*c-dh:=by clear*-dp hpv hwo;unfold dh;omega
    have w_pos:1<=ord x (ext w):=by clear*-w_ord ha hmx';omega
    have j01:=loc_j x
    have res_ord:ord x (ext resid)=ord x (ext M):=by
     have hres:ext resid=ext M+(ext w)^4:=by unfold resid;rw[map_add,map_pow,add_comm]
     rw[hres]
     have hw4:ord x ((ext w)^4)=4*ord x (ext w):=ord_pow x (oe wn) 4
     exact (uiJ x (oe mn) (pow_ne_zero 4 (oe wn)) (by clear*-j01 w_pos hw4;omega)).2
    have g2a_ne:ext (planeMap (C d.gamma)^2*a)≠0:=
     oe (mul_ne_zero (pow_ne_zero 2 gam) aN)
    have mq_ne:ext (M*Q)≠0:=oe (mul_ne_zero mn Qn)
    have rhs_ne:ext ((M*Q/(planeMap (C d.gamma)^2*a))^2*(lam*a*d.T/resid))≠0:=
     oe (mul_ne_zero (pow_ne_zero 2 (div_ne_zero (mul_ne_zero mn Qn) (mul_ne_zero (pow_ne_zero 2 gam) aN)))
      (div_ne_zero (mul_ne_zero (mul_ne_zero lamN aN) d.T_ne) xn))
    have exact_ord:ord x (rationalDerivative (ext (b*M*d.T)))=ord x (ext M)-aa x-i+dh+3*c:=by
     rw[hder,map_mul,map_pow,map_div₀,map_div₀,
      ord_mul x (pow_ne_zero 2 (div_ne_zero mq_ne g2a_ne))
       (div_ne_zero (oe (mul_ne_zero (mul_ne_zero lamN aN) d.T_ne)) (oe xn)),
      ord_pow x (div_ne_zero mq_ne g2a_ne),
      ord_div x mq_ne g2a_ne,
      ord_div x (oe (mul_ne_zero (mul_ne_zero lamN aN) d.T_ne)) (oe xn),
      map_mul,ord_mul x (oe mn) (oe Qn),
      map_mul,map_pow,ord_mul x (pow_ne_zero 2 (oe gam)) (oe aN),ord_pow x (oe gam),uiZ,
      map_mul,map_mul,ord_mul x (mul_ne_zero (oe lamN) (oe aN)) (oe d.T_ne),
      ord_mul x (oe lamN) (oe aN),uiZ,res_ord]
     dsimp only[qa,aa,tv,dh];ring
    have hsplit_b:ext (b*M*d.T)=ext b*ext yv+ext (b*yv0):=by
     have hm:b*M*d.T=b*yv+b*yv0:=by
      unfold yv0 yv
      linear_combination -(b*planeValue s)*CharTwo.two_eq_zero (R:=E)
     rw[hm,map_add,map_mul]
    have hd_ne:rationalDerivative (ext (b*M*d.T))≠0:=hder.symm ▸ rhs_ne
    have hlow_b:4*ord x (rationalDerivative (ext (b*M*d.T)))>=-aa x-5:=by
     rw[hsplit_b,ufR] at hd_ne ⊢
     have hb1:0<=ord x (rationalDerivative (ext b*ext yv)):=u1m s 1 x
     have hb2 (hd2:rationalDerivative (ext (b*yv0))≠0):
      4*ord x (rationalDerivative (ext (b*yv0)))>=-aa x-5:=by
      have hby:ext (b*yv0)≠0:=fun z0=>hd2 (by rw[z0,umm])
      have hy0:ext yv0≠0:=fun z0=>hby (by rw[map_mul,z0,mul_zero])
      have hb_nn:0<=ord x (ext b):=by unfold b;rw[ucj];positivity
      have ly:=loc_Y0 x hy0
      have hord:4*ord x (ext (b*yv0))>=-aa x-1:=by
       rw[map_mul,ord_mul x (oe bN) hy0];clear*-ly hb_nn j01;omega
      have gv:=ugV x hby hd2
      clear*-hord gv;omega
     by_cases d1:rationalDerivative (ext b*ext yv)=0
     ·rw[d1,zero_add] at hd_ne ⊢;exact hb2 hd_ne
     ·by_cases d2:rationalDerivative (ext (b*yv0))=0
      ·rw[d2,add_zero];clear*-hb1 a0;omega
      ·have tri:=ulG x d1 d2 hd_ne
       have hb2':=hb2 d2
       clear*-tri hb1 hb2' a0;omega
    have ds:2*qa x<=2*dh+4*c\/2*qa x-aa x<=dh+c\/aa x<=dh:=by
     have ds0:=row.2.2.2.2
     have hde:ord x (ext u)+3*qa x+2*ucY D x-6*udQ D x=2*dh:=by clear*-htv;unfold dh i c;omega
     change 2*qa x<=(ord x (ext u)+3*qa x+2*ucY D x-6*udQ D x)+4*c\/
      2*qa x-aa x<=(ord x (ext u)+3*qa x+2*ucY D x-6*udQ D x)/2+c\/
      aa x<=(ord x (ext u)+3*qa x+2*ucY D x-6*udQ D x)/2 at ds0
     rw[hde] at ds0
     clear*-ds0;rcases ds0 with h1|h1|h1<;>[exact Or.inl (by omega);exact Or.inr (Or.inl (by omega));exact Or.inr (Or.inr (by omega))]
    exact sqGate_arith_a q0 a0 i01 c01 j01 ha dh0 rfl oddb sl_eq hmx' w_ord exact_ord hlow_b ds
  ·exact Or.inr hder
 let zrat:=resid*(a*d.T)
 have Z_ne:zrat≠0:=mul_ne_zero xn (mul_ne_zero aN d.T_ne)
 have dZ_zero:rationalDerivative zrat=0:=by
  by_contra dZ_ne
  let setZ:=((support (ext Q) ∪ support (ext u)) ∪
   (support (ext a) ∪ support (ext (rationalDerivative zrat)))) ∪ (lead ∪ uil D)
  have qs:∑ x∈setZ,qa x=Q_deg:=by
   have:=ujZ Q Qn setZ (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
   rwa[spatialDegree_algebraMap] at this
  have us:∑ x∈setZ,ord x (ext u)=spatialDegree u:=ujZ u un setZ
   (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have zs:∑ x∈setZ,ord x (ext (rationalDerivative zrat))=spatialDegree (rationalDerivative zrat):=
   ujZ (rationalDerivative zrat) dZ_ne setZ
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have js:=uo9 D cap setZ (Finset.subset_union_right.trans Finset.subset_union_right)
  have slots:=umP D setZ
  have osum:∑ x∈setZ,odd x=z:=by
   have e':=unq jK (D.gj 2) D.ucc setZ (Finset.subset_union_left.trans Finset.subset_union_right)
   unfold z
   rw[e',Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,aa,a];rw[ucj];clear*-;omega
  have ss:∑ x∈setZ,slack x<=loadTotal:=by
   unfold slack loadTotal e
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,qs,us,js,osum]
   change (∑ x∈setZ,ucY D x)<=l at slots
   have qd:spatialDegree Q=Q_deg:=spatialDegree_algebraMap _
   change spatialDegree u+3*Q_deg+3*(∑ x∈setZ,ucY D x)-4*(D.n3:ℤ)-z<=spatialDegree Q+spatialDegree u+2*Q_deg+3*l-z-4*(D.n3:ℤ)
   clear * - slots qd;omega
  have loc_dZ (x:L):-4*slack x<=ord x (ext (rationalDerivative zrat)):=by
   rw[<-uh8]
   have hZs:ext zrat=ext (a*M*d.T)+ext (w^4*a*d.T):=by
    unfold zrat resid
    have h':(w^4+M)*(a*d.T)=a*M*d.T+w^4*a*d.T:=by ring
    rw[h',map_add]
   have h_dne:rationalDerivative (ext zrat)≠0:=by rw[uh8];exact oe dZ_ne
   rw[hZs,ufR] at h_dne ⊢
   have hw4_d (hd2:rationalDerivative (ext (w^4*a*d.T))≠0):
    -4*slack x<=ord x (rationalDerivative (ext (w^4*a*d.T))):=by
    have hw4_ne:ext (w^4*a*d.T)≠0:=oe (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 wn) aN) d.T_ne)
    have hord_w4:ord x (ext (w^4*a*d.T))=4*ord x (ext d.R)+aa x-3*ord x (ext d.T):=by
     unfold w
     rw[div_pow,map_mul,map_mul,map_div₀,map_pow,map_pow,
      ord_mul x (mul_ne_zero (div_ne_zero (pow_ne_zero 4 (oe Rn)) (pow_ne_zero 4 (oe d.T_ne))) (oe aN)) (oe d.T_ne),
      ord_mul x (div_ne_zero (pow_ne_zero 4 (oe Rn)) (pow_ne_zero 4 (oe d.T_ne))) (oe aN),
      ord_div x (pow_ne_zero 4 (oe Rn)) (pow_ne_zero 4 (oe d.T_ne)),
      ord_pow x (oe Rn),ord_pow x (oe d.T_ne)]
     dsimp only[aa];ring
    have gv:=ugV x hw4_ne hd2
    have lf:=loc_facts x
    exact sqGate_arith_gv lf.1 (by rw[hord_w4];exact lf.2.1) gv
   by_cases d1:rationalDerivative (ext (a*M*d.T))=0
   ·rw[d1,zero_add] at h_dne ⊢;exact hw4_d h_dne
   ·by_cases d2:rationalDerivative (ext (w^4*a*d.T))=0
    ·rw[d2,add_zero];have h1:=aMT_reg x d1;have h2:=(loc_facts x).1;clear*-h1 h2;omega
    ·have tri:=ulG x d1 d2 h_dne
     have h1:=aMT_reg x d1
     have h2:=hw4_d d2
     have h3:=(loc_facts x).1
     clear*-tri h1 h2 h3;omega
  have lo_deg:-4*loadTotal<=spatialDegree (rationalDerivative zrat):=by
   have hsum:=Finset.sum_le_sum (s:=setZ) (fun x _=>loc_dZ x)
   rw[zs,<-Finset.mul_sum] at hsum
   clear * - hsum ss;omega
  have hi_deg:spatialDegree (rationalDerivative zrat)<=spatialDegree zrat-1:=ujh zrat dZ_ne
  have Z_deg:spatialDegree zrat<=B+A_deg+spatialDegree d.T:=by
   have eqZ:spatialDegree zrat=spatialDegree resid+A_deg+spatialDegree d.T:=by
    unfold zrat
    rw[uc8 xn (mul_ne_zero aN d.T_ne),uc8 aN d.T_ne,spatialDegree_algebraMap]
    ring
   clear * - eqZ Xdeg;omega
  exact sqGate_arith_deg small dpos dge L0 Bbd hL A_hi lo_deg hi_deg Z_deg ht_d
 have d_res:rationalDerivative resid=lam:=by
  unfold resid
  rw[ufR,u5L,md,zero_add]
 have d_aT:rationalDerivative (a*d.T)=lam*a*d.T/resid:=by
  have h0:rationalDerivative (resid*(a*d.T))=0:=dZ_zero
  rw[ugO,d_res] at h0
  have h1:resid*rationalDerivative (a*d.T)=lam*(a*d.T):=by
   linear_combination h0-(lam*(a*d.T))*CharTwo.two_eq_zero (R:=E)
  exact eq_div_of_mul_eq xn (by linear_combination h1)
 have bMT_eq:b*M*d.T=(M*Q/(planeMap (C d.gamma)^2*a))^2*(a*d.T):=by
  have hqsq:lam*(a*b)=M*Q^2:=by
   simpa only[lam,a,b,M,Q,map_mul,map_pow] using congrArg planeMap d.q_square
  have g2a:planeMap (C d.gamma)^2*a≠0:=mul_ne_zero (pow_ne_zero 2 gam) aN
  have g2a_sq:(planeMap (C d.gamma)^2*a)^2=lam*a^2:=by
   rw[mul_pow,<-pow_mul,show 2*2=4 by rfl,gam4]
  rw[div_pow,g2a_sq,div_mul_eq_mul_div,eq_div_iff (mul_ne_zero lamN (pow_ne_zero 2 aN))]
  linear_combination (M*a*d.T)*hqsq
 have d_bMT:rationalDerivative (b*M*d.T)=(M*Q/(planeMap (C d.gamma)^2*a))^2*(lam*a*d.T/resid):=by
  rw[bMT_eq,ugO,uhJ,zero_mul,zero_add,d_aT]
 have d_bMT_ext:rationalDerivative (ext (b*M*d.T))=ext ((M*Q/(planeMap (C d.gamma)^2*a))^2*(lam*a*d.T/resid)):=by
  rw[uh8,d_bMT]
 let setF:=((support (ext Q) ∪ support (ext u)) ∪ support (ext a)) ∪ (lead ∪ uil D)
 have qs:∑ x∈setF,qa x=Q_deg:=by
  have:=ujZ Q Qn setF (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  rwa[spatialDegree_algebraMap] at this
 have us:∑ x∈setF,ord x (ext u)=spatialDegree u:=ujZ u un setF
  (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have ax:∑ x∈setF,aa x=A_deg:=by
  have:=ujZ a aN setF (Finset.subset_union_right.trans Finset.subset_union_left)
  rwa[spatialDegree_algebraMap] at this
 have js:=uo9 D cap setF (Finset.subset_union_right.trans Finset.subset_union_right)
 have slots:=umP D setF
 have osum:∑ x∈setF,odd x=z:=by
  have e':=unq jK (D.gj 2) D.ucc setF (Finset.subset_union_left.trans Finset.subset_union_right)
  unfold z
  rw[e',Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,aa,a];rw[ucj];clear*-;omega
 have ss:∑ x∈setF,slack x<=loadTotal:=by
  unfold slack loadTotal e
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,qs,us,js,osum]
  change (∑ x∈setF,ucY D x)<=l at slots
  have qd:spatialDegree Q=Q_deg:=spatialDegree_algebraMap _
  change spatialDegree u+3*Q_deg+3*(∑ x∈setF,ucY D x)-4*(D.n3:ℤ)-z<=spatialDegree Q+spatialDegree u+2*Q_deg+3*l-z-4*(D.n3:ℤ)
  clear * - slots qd;omega
 have final_sum:A_deg<=l+7*loadTotal:=by
  have hsum:=Finset.sum_le_sum (s:=setF) (fun x _=>
   (loc_facts x).2.2.resolve_right (not_not.mpr d_bMT_ext))
  rw[Finset.sum_add_distrib,<-Finset.mul_sum] at hsum
  change ∑ x∈setF,aa x<=_ at hsum
  rw[ax] at hsum
  change A_deg<=(∑ x∈setF,ucY D x)+7*(∑ x∈setF,slack x) at hsum
  change (∑ x∈setF,ucY D x)<=l at slots
  clear * - hsum slots ss;omega
 clear*-final_sum A_lo l_hi hL dpos dge small
 omega
structure qMd (t n m v z exc:ℤ) where
 k:ℤ
 e:ℤ
 width:t+2*(n+m)<529399
 first:6*v<=k+e+4*(n+m)
 pair:4*v+2*z<=k+e+6*(n+m)
 second:5*v+z<=k+e+5*(n+m)
 upper:k+e<=4*t-1047000
 third:6*v<=e+2*t+2*(n+m)
 odd:5*v+z<=e+2*t+3*(n+m)
 noCross:1000000*t+2436490*n+1218181*m-1087331*v-67688*z<298401063142
 noLead:1000000*t+2490636*n+1245221*m-1108016*v-63613*z<300917457693
 noLow:1000000*t+2157363*n+1078506*m-1072975*v-131578*z<279312000000
 ef:1000000*t+1978040*n+988800*m-987960*v-163660*z<274300000000
 strong:4*exc<=t+2*(k+e+4*(n+m)-6*v)
 kcap:k+5<=2*t
 kl: -2*(n+m)<=k
 rdom:e<=2*t-1048576
 gate:t<240000\/10000<=4*t+3*(n+m)-z-1048576-4*v
def zja (D:ubN):Prop:=
 Nonempty (qMd ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
  (uby.denominator (D.gj 2)).natDegree (ujU D).card)/\D.gj 1≠0/\
  ∀ j∈ujU D,2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j)\/
   2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)
private theorem upper {D:ubN} (S:ubh D)
 (q r:K[X]) (qn:q≠0) (un:ud5 S q r≠0)
 (capr:2*(r.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)<=2*((D.W_F:ℤ)-5242874)+6291449)
 (capq:(q.natDegree:ℤ)<=(D.W_F:ℤ)-5242874-1)
 (epcap:max 0 (spatialDegree (planeValue S)-wY)<=1050140)
 (k l:ℤ) (kl: -2*l<=k)
 (kcap:k+max 0 (spatialDegree (planeValue S)-wY)+5<=2*((D.W_F:ℤ)-5242874)):
 k+spatialDegree (planeMap q*ud5 S q r)<=4*((D.W_F:ℤ)-5242874)-1047000/\
 (k+spatialDegree (planeMap q*ud5 S q r)<=6*((D.W_F:ℤ)-5242874)+2*l-2097152\/
  (spatialDegree (planeMap q*ud5 S q r)<=2*((D.W_F:ℤ)-5242874)-1048576/\
  2*spatialDegree (planeMap q*ud5 S q r)+max 0 (spatialDegree (planeValue S)-wY)<=
   2*(q.natDegree:ℤ)+2*((D.W_F:ℤ)-5242874)-2097159)):=by
 let v:=planeValue S
 let p:=planeMap r+planeMap q*v^2
 have pn:p≠0:=fun z=>un (by change p/(planeMap Ndom)^2=0;rw[z,zero_div])
 have de:spatialDegree (planeMap q*ud5 S q r)=
  (q.natDegree:ℤ)+spatialDegree p-4194304:=by
  rw[uc8 (nz _ qn) un,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
  rw[ufz pn (pow_ne_zero _ Mn),udA Mn,spatialDegree_algebraMap,udu]
  norm_num
  ring
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 have hp:spatialDegree p<=r.natDegree\/
  spatialDegree p<=q.natDegree+2*spatialDegree v:=by
  by_cases vn:v=0
  ·left
   unfold p
   rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
  ·have h:=ukm pn
   change spatialDegree p<=max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
   rw[spatialDegree_algebraMap,uc8 (nz _ qn) (pow_ne_zero _ vn),
    spatialDegree_algebraMap,udA vn] at h
   exact le_max_iff.mp h
 rcases hp with first|second
 ·have ep:=le_max_left (0:ℤ) (spatialDegree (planeValue S)-wY)
  refine ⟨?_,Or.inr ⟨?_,?_⟩⟩<;>(clear * - kcap first capr capq nn ep;omega)
 ·have ep:=le_max_right (0:ℤ) (spatialDegree v-wY)
  change k+max 0 (spatialDegree v-wY)+5<=2*((D.W_F:ℤ)-5242874) at kcap
  change max 0 (spatialDegree v-wY)<=1050140 at epcap
  refine ⟨?_,Or.inl ?_⟩<;>(clear * - second capq kcap ep epcap nn kl;omega)
theorem uCbi {D:ubN} {s:ubh D} {p q r:K[X]}
 (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (cap: ∀ i,D.k i<=3)
 (zcap:(uby.denominator (D.gj 2)).natDegree<=D.W_F+1-5242875)
 (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399):
 D.W_F<=5669630->
 1000000*((D.W_F:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-
  163660*((uby.denominator (D.gj 2)).natDegree:ℤ)<274300000000->
 ujH D\/zja D:=by
 intro wt noEF
 let a:=planeMap (D.gj 2)
 let k:=udG p q r
 let u:=ud5 s q r
 let Q:=planeMap q
 let lead:=((D.gj 2).map jK).roots.toFinset
 let set:=(support (ext Q) ∪ (support (ext k) ∪ support (ext u))) ∪
  (support (ext a) ∪ (lead ∪ uil D))
 have kn:=ukF s p q r p2 q2 r2
 have un:=ukT s p0 q r q2 r2
 have cs:support (ext k) ∪ support (ext u) ⊆ set:=
  Finset.subset_union_right.trans Finset.subset_union_left
 have ks:=ujZ k kn set (Finset.subset_union_left.trans cs)
 have us:=ujZ u un set (Finset.subset_union_right.trans cs)
 have qs:=ujZ Q (nz _ qn) set (Finset.subset_union_left.trans Finset.subset_union_left)
 have co:lead ∪ uil D ⊆ set:=
  Finset.subset_union_right.trans Finset.subset_union_right
 have three:=uo9 D cap set (Finset.subset_union_right.trans co)
 have slots:=umP D set
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   (Finset.subset_union_left.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[ucj];omega
 have row (x:L):=uBOR d p0 bn qn p2 q2 r2 cap primitive x
 have pair (x:L):4*udQ D x+2*odd x<=
  ord x (ext k)+ord x (ext u)+ord x (ext Q)+6*ucY D x:=by
  exact uCek _ _ _ (ord x (ext a)) (by unfold ucY;split<;>decide)
   (by unfold udQ;split<;>decide) (uBAq d kn un (nz _ qn) x) (row x).2.1
 let exset:=(ujU D).map uh4
 have aroot (j:I) (hj:j∈ujU D):
  jK (BinaryIRSProfile.domain j)∈lead:=by
  apply Multiset.mem_toFinset.mpr
  exact (mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr D.ucc)).mpr (by
   change eval (jK (BinaryIRSProfile.domain j)) ((D.gj 2).map jK)=0
   rw[eval_map_apply,(Finset.mem_filter.mp hj).2.2,map_zero])
 have es:exset⊆set:=by
  intro x hx
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx
  exact co (Finset.mem_union_left _ (aroot j hj))
 have extra (x:L):(if x∈exset then (4:ℤ) else 0)<=
  ord x (ext a)+2*(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*ucY D x-
   6*udQ D x):=by
  split
  next hx=>
   obtain ⟨j,hj,ix⟩:=Finset.mem_map.mp hx
   exact (uAuX d p0 bn qn p2 q2 r2 cap primitive x j ix.symm hj).1
  next =>
   have aa:0<=ord x (ext a):=by dsimp only[a];rw[ucj];positivity
   exact add_nonneg aa (mul_nonneg (by decide) (sub_nonneg.mpr (row x).1))
 have ax:=ujZ a (nz _ D.ucc) set
  (Finset.subset_union_left.trans Finset.subset_union_right)
 have mass:=Finset.sum_le_sum (s:=set) (fun x _=>extra x)
 rw[<- Finset.sum_filter,show set.filter (fun x=>x∈exset)=exset from
  Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr es),Finset.sum_const,
  nsmul_eq_mul,show exset.card=(ujU D).card from Finset.card_map _] at mass
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,ax,ks,us,qs,three] at mass
 have enough (j:I) (hj:j∈ujU D):
  2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j)\/
  2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j):=
  (uAuX d p0 bn qn p2 q2 r2 cap primitive _ j rfl hj).2
 have joint:=Finset.sum_le_sum (s:=set) (fun x _=>pair x)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ks,us,qs,three,osum] at joint
 have h:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).1)
 have h₂:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).2.1)
 have h₃:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).2.2.1)
 have h₄:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).2.2.2)
 change (∑ x∈set,6*udQ D x)<=
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*ucY D x) at h
 change (∑ x∈set,(5*udQ D x+odd x))<=
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+5*ucY D x) at h₂
 change (∑ x∈set,6*udQ D x)<=
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+2*ucY D x) at h₃
 change (∑ x∈set,(5*udQ D x+odd x))<=
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+3*ucY D x) at h₄
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ks,us,qs,three,osum] at h h₂ h₃ h₄
 let t:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 have w:(wY:ℤ)=1048575:=by decide
 have kc:spatialDegree k+ε+5<=2*t:=by
  have hk:=u4z s kn p2 q2 r2
  change spatialDegree k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at hk
  unfold t;clear * - hk;omega
 have ep:ε<=1050140:=by
  have hk: -2*((D.n0+D.n1:ℕ):ℤ)<=spatialDegree k:=uA9h s p q r p2 q2 r2
  change D.W_F+1-5242875+2*(D.n0+D.n1)<529399 at width
  unfold t at kc
  clear*-kc hk width wt;omega
 have qc:(q.natDegree:ℤ)<=t-1:=by
  have hq:=uCam bn qn d.q_square
  have ha:=D.uh3 2
  have hb:=D.uh3 1
  have lo:=D.hWF_lo
  change 5242875<=D.W_F+1 at lo
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at ha
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at hb
  unfold t;clear*-hq ha hb lo;omega
 have rc:2*(r.natDegree:ℤ)+ε<=2*t+6291449:=by
  by_cases rn:r=0
  ·rw[rn,natDegree_zero,Nat.cast_zero]
   have lo:=D.hWF_lo
   change 5242875<=D.W_F+1 at lo
   unfold t;omega
  ·have rr:=u2V s 1 0 r rn r2
   change 2*(r.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at rr
   unfold t;omega
 have hi:=upper s q r qn un rc qc ep
  (spatialDegree k) l (uA9h s p q r p2 q2 r2) kc
 have hu:spatialDegree k+(spatialDegree Q+spatialDegree u)<=4*t-1047000:=by
  rw[uc8 (nz _ qn) un] at hi;exact hi.1
 change (∑ x∈set,ucY D x)<=l at slots
 rw[uc8 (nz _ qn) un] at hi
 have ql:spatialDegree Q<=t:=by unfold Q;rw[spatialDegree_algebraMap];omega
 have hz:z<=t:=by
  have lo:=D.hWF_lo
  change 5242875<=D.W_F+1 at lo
  unfold z t;clear*-zcap lo;omega
 by_cases matchCross:298401063142<=1000000*t+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
  1087331*(D.n3:ℤ)-67688*z
 ·exact Or.inl (Or.inl matchCross)
 by_cases matchLead:300917457693<=1000000*t+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-1108016*(D.n3:ℤ)-63613*z
 ·exact Or.inl (Or.inr (Or.inl matchLead))
 by_cases matchLow:279312*1000000<=1000000*t+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-1072975*(D.n3:ℤ)-131578*z
 ·left
  right;right;left
  exact le_trans matchLow (le_add_of_nonneg_right (by positivity))
 right
 have leadcap:spatialDegree a<=t:=by
  have ha:=D.uh3 2
  have lo:=D.hWF_lo
  change 5242875<=D.W_F+1 at lo
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at ha
  unfold a t;rw[spatialDegree_algebraMap];omega
 have strong:4*((ujU D).card:ℤ)<=t+2*(spatialDegree k+
  (spatialDegree Q+spatialDegree u)+4*l-6*D.n3):=by
  clear * - mass leadcap slots;omega
 have first:6*(D.n3:ℤ)<=spatialDegree k+(spatialDegree Q+spatialDegree u)+4*l:=by
  clear * - h slots;omega
 have both:4*(D.n3:ℤ)+2*z<=spatialDegree k+(spatialDegree Q+spatialDegree u)+6*l:=by
  clear * - joint slots;omega
 have second:5*(D.n3:ℤ)+z<=spatialDegree k+(spatialDegree Q+spatialDegree u)+5*l:=by
  clear * - h₂ slots;omega
 have third:6*(D.n3:ℤ)<=spatialDegree Q+spatialDegree u+2*t+2*l:=by
  clear * - h₃ slots ql;omega
 have odd:5*(D.n3:ℤ)+z<=spatialDegree Q+spatialDegree u+2*(q.natDegree:ℤ)+3*l:=by
  have qd:spatialDegree Q=(q.natDegree:ℤ):=spatialDegree_algebraMap _
  clear * - h₄ slots qd;omega
 have oddT:5*(D.n3:ℤ)+z<=spatialDegree Q+spatialDegree u+2*t+3*l:=by
  clear * - odd qc;omega
 have wd:t+2*l<529399:=by unfold t l;norm_num[wY] at width;omega
 have kl: -2*l<=spatialDegree k:=uA9h s p q r p2 q2 r2
 have kk:spatialDegree k+5<=2*t:=by
  have base:0<=ε:=le_max_left _ _
  clear * - kc base;omega
 rcases hi.2 with left|⟨rdom,tightR⟩
 ·exfalso
  change spatialDegree k+(spatialDegree Q+spatialDegree u)<=6*t+2*l-2097152 at left
  change 1000000*t+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*z<274300000000 at noEF
  have ln:l=(D.n0:ℤ)+(D.n1:ℤ):=Nat.cast_add _ _
  have nn:0<=(D.n0:ℤ):=Int.natCast_nonneg _
  clear * - left wd first second matchCross noEF nn ln;omega
 have ac:2*(q.natDegree:ℤ)-t+2<=(D.gj 2).natDegree:=by
  have hq:=uCam bn qn d.q_square
  have hb:=D.uh3 1
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at hb
  have lo:=D.hWF_lo
  change 5242875<=D.W_F+1 at lo
  unfold t;clear*-hq hb lo;omega
 have gate:t<240000\/10000<=4*t+3*l-z-1048576-4*D.n3:=by
  by_cases ht:t<240000
  ·exact Or.inl ht
  ·exact Or.inr (zn8 d p0 bn qn p2 q2 r2 cap primitive qc ac odd tightR (le_of_not_gt ht))
 have ln:l=(D.n0:ℤ)+(D.n1:ℤ):=Nat.cast_add _ _
 rw[ln] at wd first both second third oddT strong kl gate
 exact ⟨⟨⟨spatialDegree k,spatialDegree Q+spatialDegree u,wd,first,both,second,hu,third,oddT,
  lt_of_not_ge matchCross,lt_of_not_ge matchLead,lt_of_not_ge matchLow,noEF,strong,kk,kl,rdom,gate⟩⟩,bn,enough⟩
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.uxZ
namespace ProximityPrize.SubmissionBinaryLower.Square6477
open Guard77 Residual6477 udH udo
set_option maxHeartbeats 3500000
set_option maxRecDepth 34000
namespace x5
def plan:Plan:=⟨4400,2800,1260,1100,1,12959,653996505,26143972803,231011923,5936200000000000000,152688173610,5602,44143760⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,883,11007950848,152,143,428022,9073974380,(if q=1 then 20079828076 else 35623767403),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
private def samples:Data:=
 ⟨![36294480,285973279920,3660626200,299864381188914000,2920262478443076708000,55117127417804713100,52563846272000,5125791346200],
  ![36270322,285692257194,3656706200,299569707835948872,2916474338380870217094,55040850479116763100,52491102834800,5118474013800],
  (40634508400,161615010952100,40623545400,161554554554100),
  (40634508400,161615010952100,40602828400,161446178631100),
  (40655237001,161723474877900,40602828400,161446178631100),
  (71195090830,341108654595680,71119441089,340625487270682),
  (66821493950,313202919438400,66722108947,312580488727708)⟩
private theorem computed:inputs plan=samples:=
 readAll 4400 2800 1260 1100 1 12959 samples (by decide +kernel)
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ}
 (w:Domain ⟨t,n,m,v,z,E,0⟩)
 (row:284533000000<=1000000*t+2284487*n+1142110*m-1125920*v-108072*z+117*E):plan.Pass q t n m v E z:=by
 obtain ⟨⟨ht,hn,hm,hv,hz,he,_⟩,pl,ch,mid,top,hd⟩:=w
 dsimp only at ht hn hm hv hz he pl ch mid top hd
 clear * - hq ht hn hm hv hz hd mid ch row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> omega
 all_goals
  rw [<- corner_eq plan _ _ _ ⟨t,n,m,v,z,E,0⟩,computed]
  rcases hq with rfl|rfl <;>
   norm_num [Row.eval,corner,cost,Guard77.slope,intercept,seedSlope,samples,plan,feeRows] <;> omega
end x5
namespace x8
def plan:Plan:=⟨4800,3000,1380,1200,1,14235,610565487,28268640003,247471923,5936200000000000000,199027933430,6002,51725236⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,946,11167826325,162,136,428029,9719007642,(if q=1 then 20884736815 else 36911072302),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
private def samples:Data:=
 ⟨![42715118,368086848806,4502249500,385966603424751450,4116016681594485869500,74285259066844274750,70844020882000,6754499249500],
  ![42688884,367754061660,4497749500,385617651203823384,4111113265293180432660,74189787902600249750,70752972385000,6745499250500],
  (52038721900,224615211223650,52025578600,224536973325850),
  (52038721900,224615211223650,52001281900,224398780662550),
  (52063031201,224753507569950,52001281900,224398780662550),
  (91295568790,475537296877190,91206267069,474917337023392),
  (85527002500,435471746623250,85410029497,434675651528758)⟩
private theorem computed:inputs plan=samples:=
 readAll 4800 3000 1380 1200 1 14235 samples (by decide +kernel)
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ}
 (w:Domain ⟨t,n,m,v,z,E,0⟩)
 (row:284598000000<=1000000*t+2276421*n+1138094*m-1113172*v-105408*z+125*E):plan.Pass q t n m v E z:=by
 obtain ⟨⟨ht,hn,hm,hv,hz,he,_⟩,pl,ch,mid,top,hd⟩:=w
 dsimp only at ht hn hm hv hz he pl ch mid top hd
 clear * - hq ht hn hm hv hz hd mid ch row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> omega
 all_goals
  rw [<- corner_eq plan _ _ _ ⟨t,n,m,v,z,E,0⟩,computed]
  rcases hq with rfl|rfl <;>
   norm_num [Row.eval,corner,cost,Guard77.slope,intercept,seedSlope,samples,plan,feeRows] <;> omega
end x8
namespace heavy
def plan:Plan:=⟨6200,2600,1100,1550,350,17917,365101744,30621814999,414153399,5936200000000000000,191271395150,2065000,22496054175⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,1581,10768115015,182,92,428073,16250667965,(if q=1 then 27016685828 else 45909144655),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
private def samples:Data:=
 ⟨![46595759,477990942522,2931022900,501209291992166150,6476269751671993893600,59062238823033376450,56326199402200,3811062102900],
  ![46567443,477584051308,2927642900,500782636097533543,6469225559547073167208,58980315032943481450,56248070704800,3805203437100],
  (81944616000,415104864363150,81918911100,414943036959750),
  (81944616000,415104864363150,81890056000,414743216254850),
  (92366802425,489104791669700,92276200374,488468537024202),
  (116845471550,676353078219450,116738632749,675536824246452),
  (132936943025,808923538149300,132782919022,807673826773658)⟩
private theorem computed:inputs plan=samples:=
 readAll 6200 2600 1100 1550 350 17917 samples (by decide +kernel)
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ}
 (w:Domain ⟨t,n,m,v,z,E,0⟩)
 (row:297399000000<=1000000*t+2478426*n+1239127*m-1147673*v-72576*z+22780*E):plan.Pass q t n m v E z:=by
 obtain ⟨⟨ht,hn,hm,hv,hz,he,_⟩,pl,ch,mid,top,hd⟩:=w
 dsimp only at ht hn hm hv hz he pl ch mid top hd
 clear * - hq ht hn hm hv he hd mid ch pl row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> omega
 all_goals
  rw [<- corner_eq plan _ _ _ ⟨t,n,m,v,z,E,0⟩,computed]
  rcases hq with rfl|rfl <;>
   norm_num [Row.eval,corner,cost,Guard77.slope,intercept,seedSlope,samples,plan,feeRows] <;> omega
end heavy
namespace x11
def plan:Plan:=⟨3600,2800,1280,900,1,10855,654007391,23743060803,231011923,5936200000000000000,128606506880,5602,38250456⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,883,11173132409,136,141,428024,9073922831,(if q=1 then 20244958088 else 35954048623),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
private def samples:Data:=
 ⟨![30402228,207563609756,3660626200,217645969544377700,1819844243317355035400,47041047306237553100,44861888747200,5125791346200],
  ![30380174,207337091150,3656706200,217408447843151424,1817191498263069252450,46973418678605603100,44797392990000,5118474013800],
  (25846188000,89680099325700,25839385800,89645330500500),
  (25846188000,89680099325700,25823148000,89572783698300),
  (25862435801,89752712370700,25823148000,89572783698300),
  (51228127840,219550410151940,51167250519,219202693355142),
  (42735093450,172707249905400,42659706447,172302908269708)⟩
private theorem computed:inputs plan=samples:=
 readAll 3600 2800 1280 900 1 10855 samples (by decide +kernel)
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ}
 (w:Domain ⟨t,n,m,v,z,E,0⟩)
 (row:278959000000<=1000000*t+2137647*n+1068663*m-1070781*v-129025*z+104*E):plan.Pass q t n m v E z:=by
 obtain ⟨⟨ht,hn,hm,hv,hz,he,_⟩,pl,ch,mid,top,hd⟩:=w
 dsimp only at ht hn hm hv hz he pl ch mid top hd
 clear * - hq ht hn hm hv hz hd mid ch row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> omega
 all_goals
  rw [<- corner_eq plan _ _ _ ⟨t,n,m,v,z,E,0⟩,computed]
  rcases hq with rfl|rfl <;>
   norm_num [Row.eval,corner,cost,Guard77.slope,intercept,seedSlope,samples,plan,feeRows] <;> omega
end x11
namespace x16
def plan:Plan:=⟨6451,2856,1235,1728,1,18769,641198653,32580061339,235620723,5936200000000000000,244282570220,5714,61785482⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,901,11091078384,188,145,428020,9254693704,(if q=1 then 20343674936 else 36061113738),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
private def samples:Data:=
 ⟨![53616505,579715053840,3884645044,607874636029310640,8261333918544156038900,82270291330678635506,78459146604776,5548243773940],
  ![53586313,579254644606,3880566676,607391862486668875,8252914780675815860390,82165607520511183130,78359312237360,5540478562220],
  (96456662102,514035685068506,96429387366,513852814151930),
  (96456662102,514035685068506,96396622645,513615181361540),
  (96489442582,514273474788778,96396622645,513615181361540),
  (141293832337,867459075677236,141172994430,866477894350490),
  (161625858806,1044745710884954,161450354016,1043231325434830)⟩
private theorem computed:inputs plan=samples:=
 readAll 6451 2856 1235 1728 1 18769 samples (by decide +kernel)
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ}
 (w:Domain ⟨t,n,m,v,z,E,0⟩)
 (saved:1000000*t+2434298*n+1217079*m-1122903*v-74742*z+31034*E<295248000000)
 (row:295432000000<=1000000*t+2446384*n+1223102*m-1143624*v-74742*z+147*E):plan.Pass q t n m v E z:=by
 obtain ⟨⟨ht,hn,hm,hv,hz,he,_⟩,pl,ch,mid,top,hd⟩:=w
 dsimp only at ht hn hm hv hz he pl ch mid top hd
 clear * - hq hn hv he hd saved row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> omega
 all_goals
  rw [<- corner_eq plan _ _ _ ⟨t,n,m,v,z,E,0⟩,computed]
  rcases hq with rfl|rfl <;>
   norm_num [Row.eval,corner,cost,Guard77.slope,intercept,seedSlope,samples,plan,feeRows] <;> omega
end x16
namespace x18
def plan:Plan:=⟨4900,2200,923,1200,400,14363,368985541,24867144799,409829599,5936200000000000000,108987887996,2080000,18753586200⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,1565,11051991040,144,88,428077,16081035590,(if q=1 then 27130929478 else 46222437167),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
private def samples:Data:=
 ⟨![31607982,261753599142,1775876300,274468245459442650,2856170915745020804700,28794725240963128150,27460818893200,1953907596300],
  ![31584820,261482826780,1773456300,274184320371223320,2852377567349676773780,28747118244901283150,27415417275400,1950358263700],
  (42756063750,173578118333550,42740409950,173497902642750),
  (42756063750,173578118333550,42721273750,173392301788950),
  (50766543950,219390562186750,50705902549,219042479541752),
  (62302491976,290637235371998,62232581969,290205603001070),
  (68899984350,333971065893150,68800537547,333327133406358)⟩
private theorem computed:inputs plan=samples:=
 readAll 4900 2200 923 1200 400 14363 samples (by decide +kernel)
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ}
 (w:Domain ⟨t,n,m,v,z,E,0⟩)
 (saved:1000000*t+2434298*n+1217079*m-1122903*v-74742*z+31034*E<295248000000)
 (row:294713000000<=1000000*t+2418879*n+1209322*m-1118652*v-76475*z+30003*E):plan.Pass q t n m v E z:=by
 obtain ⟨⟨ht,hn,hm,hv,hz,he,_⟩,pl,ch,mid,top,hd⟩:=w
 dsimp only at ht hn hm hv hz he pl ch mid top hd
 clear * - hq hn hm he hd top mid ch saved row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> omega
 all_goals
  rw [<- corner_eq plan _ _ _ ⟨t,n,m,v,z,E,0⟩,computed]
  rcases hq with rfl|rfl <;>
   norm_num [Row.eval,corner,cost,Guard77.slope,intercept,seedSlope,samples,plan,feeRows] <;> omega
end x18
end ProximityPrize.SubmissionBinaryLower.Square6477
namespace ProximityPrize.SubmissionBinaryLower.uu8
open ubi (rankKerD)
open ueS (localMoment)
open udH (feeRows)
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
attribute [local irreducible] rankKerD localMoment in
private theorem square_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
 (ec:E+3*n₃<=285962) (small:0<=N) (nt:N<=285962)
 (top:t<=426756) (htau:tau<=t)
 (tight:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃)
 (room:0<=(1787065694:ℤ)-t-3288*tau+0*N-2770*n₀-2770*n₁-66*n₃-2770*E)
 (row:293775000000<=1000000*t+2438450*n₀+1219161*n₁-1153087*n₃-81240*tau+0*N):
 udx q t n₀ n₁ n₃ E tau N:=by
 by_cases full:293775836473<=1000000*t+2438450*n₀+1219161*n₁-1153087*n₃-81240*tau+0*N
 ·exact cross_pass q hq t n₀ n₁ n₃ E tau N hn0 hn1 hv he hz ht ec small nt
   (by clear * - hn0 ht he ec tight;omega) (htau.trans top) room full
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;(clear * - room ec ht;omega)
 ·unfold affineWeight;(clear * - room ec hz;omega)
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    uA7H.1,uA7H.2,uA7F.1,uA7F.2,uA7G.1,uA7G.2,uA7E.1,uA7E.2,uA75.1,uA75.2,uA74.1,uA74.2,uA73.1,uA73.2,uA72.1,uA72.2] <;>
   (clear * - ec top htau tight row hn0 hn1 hv he hz room ht;omega)
end ProximityPrize.SubmissionBinaryLower.uu8
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open ucB (planeMap planeValue)
section
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
theorem uCh3 (hq:q=1\/q=2) (window:ResidualWindow f)
 (derivativeGate:ujF.DerivativeGate f)
 (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317345000+1210*count f.k 3)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529398)
 (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322017000+1145*count f.k 3)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (s:ubh d.D) (p0:s.P0=0)
 {p Q r:K[X]} (data:NativeFlatBetaData s p Q r) (G:wfO d.D p Q r)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬ufn.J60.other d.D):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have width:d.D.W_F+1-5*wY+2*(d.D.n0+d.D.n1)<529399:=by
  rw[d.weight,counts.1,counts.2.1]
  norm_num[wY]
  clear * - plane;omega
 exact ufn.uBVA hq f window.lower (window.weightCap.trans (by decide)) window.height cap
  (by clear * - sh69;omega) (by clear * - tight42;omega) (uqZ window)
  den red S P Az native (fun a ha=>(gap a ha).trans (by decide:(82301:ℤ)<85001))
  d s p0 (uA9X s G.middle width) data G stable no
end
section
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
theorem uDAk {p:K[X]} {a:Finset I}
 (d:NativeAt f z p a):ucl.uo7 d.D=une.uo7 f:=by
 ext i
 simp only [ucl.uo7,une.uo7,Finset.mem_filter,d.orders,
  d.slopeFibre i,d.oddStable i 3 (Or.inl rfl),d.oddStable i 5 (Or.inr rfl),d.shift4Stable72 i]
theorem uCcb {p:K[X]} {a:Finset I}
 (d:NativeAt f z p a):ucl.u2S d.D=une.ones f:=by
 ext i
 rw[ucl.u2S,une.ones,Finset.mem_filter,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,ne_eq,d.slopeFibre i,d.oddStable i 5 (.inr rfl)]
 by_cases na:ueK.exceptional f i
 ·simp [na]
 ·rw [d.slopeDegree71 i na]
private theorem squareSlice {u₀ u₁:I->K} {q:ℕ}
 {S Z0:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (exc:Z0.card<=2097152*(42*q))
 (ticket:SliceTicket u₀ u₁ q (S \ Z0) P Az (5936200000000000000*q)):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 refine ⟨Z0,1,fun _=>S \ Z0,fun _=>0x52619e72dbac8000*q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases he:z∈Z0
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];clear * - exc;omega
private theorem squareShort (paid:ueX.uAZE.uj2 u₀ u₁ q S P Az):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 obtain ⟨_,exc,ticket⟩:=paid
 exact finishTicket (squareSlice exc ticket) (by decide)
private theorem squareHighPeak {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (paid:ueX.uAYt.uj2 u₀ u₁ q S P Az):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 obtain ⟨Q,Z0,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ Z0) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 7483 37996 (477508359*q) 40241629219 316608099
   (ueX.uAYt.priceWitness q) (ueX.uAYt.priced q hq) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit z (Finset.mem_sdiff.mp hz).1)
 exact finishTicket (squareSlice exc ticket) (by decide)
private theorem squareShort63 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (paid:ueX.uAZG.uj2 u₀ u₁ q S P Az):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 obtain ⟨Q,Z0,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ Z0) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 7526 38488 (463317397*q) 40900406819 326319499
   (ueX.uAZG.priceWitness q) (ueX.uAZG.priced q hq) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit z (Finset.mem_sdiff.mp hz).1)
 exact finishTicket (squareSlice exc ticket) (by decide)
private theorem squareRaw (hq:q=1\/q=2) (window:ResidualWindow f)
 (native:∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap:∀ z∈S,G_val f.WF f.k (Az z)<82301) (cap:∀ i,f.k i<=3)
 (d:NativeAt f z (P z) (Az z)) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
 (dom:Guard77.Domain ⟨(f.WF:ℤ)-5242874,count f.k 0,count f.k 1,count f.k 3,
  den.natDegree,exceptionalCount f,0⟩)
 (saved:1000000*((f.WF:ℤ)-5242874)+2434298*(count f.k 0:ℤ)+1217079*(count f.k 1:ℤ)-
  1122903*(count f.k 3:ℤ)-74742*(den.natDegree:ℤ)+31034*(exceptionalCount f:ℤ)<295248000000)
 (row:rawZetaFail d.D):FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 obtain ⟨⟨_,hn,hm,hv,hz,he,_⟩,_,ec,mid,_,ht⟩:=dom
 dsimp only at hn hm hv hz he ec mid ht
 have counts:=ueQ d cap
 have h3:count f.k 3<=f.WF-5242874:=by
  rw[<- counts.2.2.2,<- d.weight]
  have bound:=d.D.uA9K
  change d.D.n3+2*d.D.nt<=d.D.W_F+1-5242875 at bound
  clear * - bound;omega
 have pCap:count f.k 0+count f.k 1<=243000+2*count f.k 3:=by
  clear * - saved ht;omega
 have pCap':count f.k 0+count f.k 1<=244600+2*count f.k 3:=by clear * - pCap;omega
 have ev:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card+3*(three f).card<=285962:=by
  rw[ueX.uAZE.exc2_card];exact uqZ window
 have vc:(three f).card<=95320:=by clear * - ev;omega
 have hdegS (z:K) (hz:z∈S):(P z).natDegree<=wY:=by
  obtain ⟨d⟩:=native z hz;exact d.message ▸ d.D.hPdeg
 have hvanS (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
  obtain ⟨d⟩:=native z hz;rw[<- d.message,<- d.contact];unfold ubY.ubN.F;exact d.D.hFvan
 have hmanyS (z:K) (hz:z∈S):1476740<=(Az z).card:=by
  obtain ⟨d⟩:=native z hz;rw[<- d.fitSet];exact d.D.hAz_card
 have hagreeS (z:K) (hz:z∈S) (i:I):
  i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
  obtain ⟨d⟩:=native z hz;rw[<- d.fitSet,d.fullFits,d.message,d.received]
 have hforcedS (z:K) (hz:z∈S):three f ⊆ Az z:=by
  intro i hi;obtain ⟨d⟩:=native z hz;rw[<- d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
 have hgapS (z:K) (hz:z∈S):G_val f.WF f.k (Az z)<=82300:=by have h:=gap z hz;clear * - h;omega
 have hgap0 (z:K) (hz:z∈S):0<=G_val f.WF f.k (Az z):=by
  obtain ⟨d⟩:=native z hz
  rw[<- d.fitSet,<- d.weight,<- d.orders,gap_native]
  have h1:=d.D.uAZT
  have h2:=d.D.hWF_lo
  norm_num[wY] at h1 h2
  clear * - h1 h2;omega
 have wide (a:K) (ha:a∈S):G_val f.WF f.k (Az a)<=92100:=(hgapS a ha).trans (by decide)
 rcases ueX.uAZE.usB hq f window.lower window.weightCap window.height cap h3 pCap ev vc
  S P Az hdegS hvanS hmanyS hagreeS hforcedS hgap0 wide with paid|short
 ·exact squareShort paid
 rcases ueX.uAZE.usB_raw hq f window.lower window.weightCap window.height cap h3 pCap ev vc
  S P Az hdegS hvanS hmanyS hagreeS hforcedS hgap0 wide with paid|⟨r41,r42⟩
 ·exact squareShort paid
 rcases ueX.uAYt.usB_raw hq f window.lower window.weightCap window.height cap h3 pCap' ev vc
  S P Az hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS short with paid|r46
 ·exact squareHighPeak hq paid
 rcases ueX.uAZG.usB_raw hq f window.lower window.weightCap window.height cap h3 pCap' ev vc
  S P Az hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS short with paid|r47
 ·exact squareShort63 hq paid
 by_cases ok:uAC0.plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
  (count f.k 3) (exceptionalCount f) den.natDegree
 ·exact finishTicket (uAC0.pay hq f window cap window.weightCap vc den red S P Az native gap ok) (by decide)
 have width:uAC0.plan.Width ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
  (count f.k 3) (exceptionalCount f) den.natDegree:=by
  unfold Residual6477.Plan.Width Residual6477.Plan.affineWeight
  dsimp only [uAC0.plan]
  clear * - hn hm hv ht ec mid
  constructor <;> omega
 have r50:=uAC0.failure q hq _ _ _ _ _ _ hn hm hv he hz ht width ok
 unfold rawZetaFail at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<- ucu.uss d] at row
 rcases row with r|r|r|r|r
 ·exact (r r41).elim
 ·exact (r r42).elim
 ·exact (r r46).elim
 ·exact (r r47).elim
 ·exact (r r50).elim
set_option maxHeartbeats 4800000 in
theorem uChy (hq:q=1\/q=2) (window:ResidualWindow f)
 (gate:DerivativeGate f)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529398)
 (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322017000+1145*count f.k 3)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
 (clean:uqb.CubicJetsStable f z)
 (ready:uiU.Ready f S) (hzS:z∈S)
 (row:ujH d.D):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have capReady (hE:K[X][X]) (gateE:uiU.Gate f.F hE (ucK.mixed q f.F)):
  hE.natDegree+5242874<=f.WF:=by
  let aa:=uiU.cf f.F 1 4
  have an:aa≠0:=by
   unfold aa uiU.cf
   rw[<-f.quartic,coeff_natDegree]
   apply leadingCoeff_ne_zero.mpr
   intro z73
   have qu:=f.quartic
   rw[z73,natDegree_zero] at qu
   exact (by decide:(0:ℕ) ≠ 4) qu
  have ht73:hE.natDegree<=aa.natDegree:=natDegree_le_of_dvd (gateE.all 4) an
  have bound:aa.natDegree+4*1048575+1048574<=f.WF:=
   (ug4 _ _ _).mp f.fw.le 1 4 aa.natDegree
    (by change aa.coeff _≠0;rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr an)
  omega
 have wl:=window.lower
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n:ℤ:=count f.k 0
 let m:ℤ:=count f.k 1
 let v:ℤ:=count f.k 3
 let ex:ℤ:=exceptionalCount f
 let tau:ℤ:=den.natDegree
 have hn:0<=n:=Int.natCast_nonneg _
 have hm:0<=m:=Int.natCast_nonneg _
 have hv:0<=v:=Int.natCast_nonneg _
 have he:0<=ex:=Int.natCast_nonneg _
 have hz:0<=tau:=Int.natCast_nonneg _
 have ht:tau<=t:=by unfold t tau;clear * - w;omega
 have ht0:=hz.trans ht
 have top:t<=426756:=by unfold t;clear * - upper;omega
 have hp:t+2*(n+m)<=529398:=by unfold t n m;clear * - plane wl;omega
 have mid:1000*t+1317*(n+m)<=322017000+1145*v:=by
  unfold t n m v;clear * - tight42 wl;omega
 have hec:ex+3*v<=285962:=by unfold ex v;clear * - ev threeCount;omega
 have vc:(three f).card<=95320:=by clear * - ev;omega
 have dom:Guard77.Domain ⟨t,n,m,v,tau,ex,0⟩:=
  ⟨⟨ht0,hn,hm,hv,hz,he,le_rfl⟩,hp,hec,mid,top,ht⟩
 unfold ujH at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<- ucu.uss d] at row
 rcases FuG hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 rcases row with r|r|r|r|r|r|r|r|r|(r|r|r|r|r|r|r|r|r|r|r)|(r|r|r|r|r|r|r|ridge|raw)
 ·have pass:=uAQU.cross_pass q hq t n m v ex tau hn hm hv he hz hp hec mid top ht saved r
  exact finishTicket (uAQU.ugZ hq f window cap upper vc den red S P Az native gap pass) (by decide)
 ·have pass:=uAYU.cross_pass q hq t n m v ex tau hn hm hv he hz hp hec mid top ht saved r
  exact finishTicket (uAYU.ugZ hq f window cap upper vc den red S P Az native gap pass) (by decide)
 ·have pass:=uAQX.cross_pass q hq t n m v ex tau hn hm hv he hz hp hec mid top ht saved r
  exact finishTicket (uAQX.ugZ hq f window cap upper vc den red S P Az native gap pass) (by decide)
 ·exact finishTicket (uAQb.pay77_full hq f window cap upper vc den red S P Az native gap
   hp hec mid top ht r) (by decide)
 ·have pass:=uAQY.cross_pass q hq t n m v ex tau hn hm hv he hz hp hec mid top ht r
  exact finishTicket (uAQY.ugZ hq f window cap upper vc den red S P Az native gap pass) (by decide)
 ·have pass:=Square6477.x5.pass hq dom r
  exact finishTicket (Square6477.x5.plan.pay Square6477.x5.valid Square6477.x5.witness
   hq (Square6477.x5.priced q hq) f window cap upper vc den red S P Az native gap pass) (by decide)
 ·have pass:=uAYX.cross_pass q hq t n m v ex tau hn hm hv he hz hp hec mid top ht r
  exact finishTicket (uAYX.ugZ hq f window cap upper vc den red S P Az native gap pass) (by decide)
 ·have pass:=uAC1.cross_pass q hq t n m v ex tau hn hm hv he hz hp hec mid top ht r
  exact finishTicket (uAC1.ugZ hq f window cap upper vc den red S P Az native gap pass) (by decide)
 ·have pass:=Square6477.x8.pass hq dom r
  exact finishTicket (Square6477.x8.plan.pay Square6477.x8.valid Square6477.x8.witness
   hq (Square6477.x8.priced q hq) f window cap upper vc den red S P Az native gap pass) (by decide)
 ·have pass:=Square6477.heavy.pass hq dom r
  exact finishTicket (Square6477.heavy.plan.pay Square6477.heavy.valid Square6477.heavy.witness
   hq (Square6477.heavy.priced q hq) f window cap upper vc den red S P Az native gap pass) (by decide)
 ·exact (not_lt_of_ge r saved).elim
 ·have pass:=Square6477.x11.pass hq dom r
  exact finishTicket (Square6477.x11.plan.pay Square6477.x11.valid Square6477.x11.witness
   hq (Square6477.x11.priced q hq) f window cap upper vc den red S P Az native gap pass) (by decide)
 ·have pass:=uAQP.cross_pass q hq t n m v ex tau hn hm hv he hz hp hec mid top ht saved r
  exact finishTicket (uAQP.ugZ hq f window cap upper vc den red S P Az native gap pass) (by decide)
 ·rcases r with r|r
  ·exact finishTicket (uAQN.pay77_proj hq f window cap upper vc den red S P Az native gap
    hp hec mid top ht r) (by decide)
  ·exact finishTicket (uAQN.pay77_full hq f window cap upper vc den red S P Az native gap
    hp hec mid top ht r) (by decide)
 ·have pass:=uAQO.cross_pass q hq t n m v ex tau hn hm hv he hz hp hec mid top ht r
  exact finishTicket (uAQO.ugZ hq f window cap upper vc den red S P Az native gap pass) (by decide)
 ·exact finishTicket (uAQM.pay77_full hq f window cap upper vc den red S P Az native gap
   hp hec mid top ht r) (by decide)
 ·have pass:=Square6477.x16.pass hq dom saved r
  exact finishTicket (Square6477.x16.plan.pay Square6477.x16.valid Square6477.x16.witness
   hq (Square6477.x16.priced q hq) f window cap upper vc den red S P Az native gap pass) (by decide)
 ·have pass:=uAQe.cross_pass q hq t n m v ex tau hn hm hv he hz hp hec mid top ht saved r
  exact finishTicket (uAQe.ugZ hq f window cap upper vc den red S P Az native gap pass) (by decide)
 ·have pass:=Square6477.x18.pass hq dom saved r
  exact finishTicket (Square6477.x18.plan.pay Square6477.x18.valid Square6477.x18.witness
   hq (Square6477.x18.priced q hq) f window cap upper vc den red S P Az native gap pass) (by decide)
 ·have pass:=uAC2.cross_pass q hq t n m v ex tau hn hm hv he hz hp hec mid top ht r
  exact finishTicket (uAC2.ugZ hq f window cap upper vc den red S P Az native gap pass) (by decide)
 ·exact finishTicket (uAYV.pay77 hq f window cap upper vc den red S P Az native gap
   hp hec mid top ht r) (by decide)
 ·exact finishTicket (uAYZ.pay77 hq f window cap upper vc den red S P Az native gap
   hp hec mid top ht r) (by decide)
 ·rw[u52.FGi d] at r
  exact finishTicket (u52.pay77_full hq f window cap upper vc den red S P Az native gap
   hp hec mid top ht r) (by decide)
 ·rw[uAC4.FGi d] at r
  exact finishTicket (uAC4.pay77 hq f window cap upper vc den red S P Az native gap
   hp hec mid top ht r) (by decide)
 ·rw[u52.FGi d,uCcb d,uDAk d] at r
  obtain ⟨hE,gateE,hd,safe⟩:=ready
  have oc:((uiU.spots d.D).card:ℤ)<=hE.natDegree:=
   Int.ofNat_le.mpr (uiU.qaC d (safe z hzS).1 (safe z hzS).2)
  have capE:=capReady hE gateE
  have ones:=une.wua f
  rcases r with ⟨small,line,room,cut⟩|⟨small,line,room,cut⟩
  ·have size:(une.extra f).card<=51000:=by rw[une.wpL];clear * - ones small;omega
   have lineCost:7296*(une.extra f).card+320*hE.natDegree<=450000000:=by
    rw[une.wpL];clear * - ones line capE;omega
   have mix:=lineCost
   rw[une.wpL] at mix
   have pass:=une.cross_pass q hq t n m v ex tau (udc f).card (une.ones f).card
    (une.uo7 f).card hE.natDegree hn hm hv he hz ht0 hec (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by clear * - small;omega) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by clear * - ones small;omega) (Int.ofNat_le.mpr hd)
    (by exact_mod_cast mix) (by clear * - room oc;omega) (by clear * - cut oc;omega)
   exact finishTicket (une.ugZ hq f window cap upper vc den red S P Az native gap size
    hE gateE hd lineCost (fun a ha=>(safe a ha).1) pass) (by decide)
  ·have size:(une.extra f).card<=51000:=by rw[une.wpL];clear * - ones small;omega
   have lineCost:7296*(une.extra f).card+600*hE.natDegree<=450000000:=by
    rw[une.wpL];clear * - ones line capE;omega
   have mix:=lineCost
   rw[une.wpL] at mix
   have pass:=une.qhc q hq t n m v ex tau (udc f).card (une.ones f).card
    (une.uo7 f).card hE.natDegree hn hm hv he hz ht0 hec (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by clear * - small;omega) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by clear * - ones small;omega) (Int.ofNat_le.mpr hd)
    (by exact_mod_cast mix) (by clear * - room oc;omega) (by clear * - cut oc;omega)
   exact finishTicket (une.ugZ75 hq f window cap upper vc den red S P Az native gap size
    hE gateE hd lineCost (fun a ha=>(safe a ha).1) pass) (by decide)
 ·rw[u52.FGi d] at r
  rcases r with ⟨small,room,cut⟩|⟨small,line,room,cut⟩
  ·have size:(udc f).card<=80000:=by clear * - small;omega
   have pass:=u1U.cross_pass q hq t n m v ex tau (udc f).card hn hm hv he hz ht0 hec
    (Int.natCast_nonneg _) (Int.ofNat_le.mpr size) room cut
   exact finishTicket (u1U.ugZ hq f window cap upper vc den red S P Az native gap size pass) (by decide)
  ·obtain ⟨hE,gateE,hd,safe⟩:=ready
   have oc:((uiU.spots d.D).card:ℤ)<=hE.natDegree:=
    Int.ofNat_le.mpr (uiU.qaC d (safe z hzS).1 (safe z hzS).2)
   have capE:=capReady hE gateE
   have size:(udc f).card<=80000:=by clear * - small;omega
   have mix:2702*(udc f).card+600*hE.natDegree<=270000000:=by clear * - capE line;omega
   have pass:=u1U.qlH q hq t n m v ex tau (udc f).card hE.natDegree hn hm hv he hz ht0 hec
    (Int.natCast_nonneg _) (Int.ofNat_le.mpr size) (Int.natCast_nonneg _) room
    (by clear * - cut oc;omega)
   exact finishTicket (u1U.ugZ76 hq f window cap upper vc den red S P Az native gap size
    hE gateE hd mix (fun a ha=>(safe a ha).1) pass) (by decide)
 ·obtain ⟨room,cut⟩:=r
  have thin:=u52.uAmp f
  have size:(udc f).card<=285962:=by clear * - thin ev;omega
  have pass:=uu8.square_pass q hq t n m v ex tau (udc f).card hn hm hv he hz ht0 hec
   (Int.natCast_nonneg _) (Int.ofNat_le.mpr size) top ht mid
   (by have h:=room hec;clear * - h;omega) (by clear * - cut;omega)
  exact finishTicket (uu8.ugZ hq f window cap upper vc den red S P Az native gap size pass) (by decide)
 ·exact ut2.ugZ hq f window cap den red S P Az native gap (ridge hec)
 ·exact squareRaw hq window native gap cap d den red stable dom saved raw
end
section
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open ufn
open BetaKernel.NativeTypes in
private theorem uDdl {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
 (ujU d.D).card<=(umK f).card+(denominator (d.D.gj 2)).natDegree:=by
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
  have miss:=(Finset.mem_sdiff.mp hi).2
  have hole:¬2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
   intro n
   apply miss
   change i∈ujU d.D at ht
   rw[urY] at ht
   obtain ⟨two,ex⟩:=(Finset.mem_filter.mp ht).2
   exact Finset.mem_union_left _ (uAzv d i (by rw[<-d.orders];exact two) ((d.slopeFibre i).mp ex) n)
  unfold p at pos ⊢
  rw[show uh4 i=g (BinaryIRSProfile.domain i) from rfl,
   <-eq_rootMultiplicity_map g.injective] at pos ⊢
  clear*-pos hole
  omega
 have eq:=unq g (D.gj 2) D.ucc p.roots.toFinset
  (Finset.Subset.refl _)
 have low:V.card<=(denominator (D.gj 2)).natDegree:=by
  rw[eq,<-show S.card=V.card from Finset.card_map _]
  exact bound.trans (Finset.sum_le_sum_of_subset sub)
 have partition:U.card=V.card+(U ∩ umK f).card:=(Finset.card_sdiff_add_card_inter U (umK f)).symm
 have lr:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=U) (s₂:=umK f)))
 change U.card<=(umK f).card+(denominator (D.gj 2)).natDegree
 omega
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
private theorem zIJ {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
 (uoD f).card<=(ujU d.D).card+count f.k 1:=by
 have deep:(udc f).card<=(ujU d.D).card:=by
  apply Finset.card_le_card
  rw[urY]
  intro i hi
  obtain ⟨ord,ex,_⟩:=ukj.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ ord,(d.slopeFibre i).mpr ex⟩
 have shallow:(wel f).card<=count f.k 1:=by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp hi).1⟩
 rw[uBFq]
 refine (min_le_right _ _).trans (Finset.card_union_le _ _ |>.trans ?_)
 exact Nat.add_le_add deep shallow
private theorem zEe {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (cap:∀ i,d.D.k i<=3):
 let D:=d.D
 G_val D.W_F D.k D.Az<=
  (D.W_F:ℤ)-5242874+4*(D.n0:ℤ)+2*(D.n1:ℤ)-2*(D.n3:ℤ)-235920:=by
 dsimp only
 let D:=d.D
 change G_val D.W_F D.k D.Az<=(D.W_F:ℤ)-5242874+4*(D.n0:ℤ)+2*(D.n1:ℤ)-2*(D.n3:ℤ)-235920
 have a3:D.a3=D.n3:=by
  unfold ubN.a3 ubN.n3
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_iff_right_iff_imp]
  exact fun h=>d.forcedFits i (Nat.le_antisymm (cap i) h)
 have h:1476740<=D.Az.card:=(by decide:1476740<=ubx.A).trans D.hAz_card
 have a:=D.u9z
 have b:=D.a_le_n.1
 have c:=D.a_le_n.2.1
 rw[gap_native]
 push_cast
 omega
set_option maxHeartbeats 900000 in
theorem uCiB (hq:q=1\/q=2) (window:ResidualWindow f)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529398)
 (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318339000+1197*count f.k 3)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
 (row:uxZ.zja d.D):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 unfold uxZ.zja at row
 obtain ⟨⟨row⟩,bn,enough⟩:=row
 have ex:(ujU d.D).card=exceptionalCount f:=by
  rw[urY,ucu.uss d]
  rfl
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,ex] at row
 have height:=window.height
 have ht:=window.lower
 have eq:(three f).card=count f.k 3:=rfl
 have cov:(ujU d.D).card<=(udc f).card:=by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨two,root⟩:=(Finset.mem_filter.mp hi).2
  rcases enough i hi with aa|bb
  ·rw[urY] at hi
   exact uAzv d i (by rw[<-d.orders];exact two)
    ((d.slopeFibre i).mp (Finset.mem_filter.mp hi).2.2) aa
  ·have pos:=(rootMultiplicity_pos d.D.ucc).mpr (show (d.D.gj 2).IsRoot (BinaryIRSProfile.domain i) from root)
   exact uAzx d i two bn (by omega) bb
 rw[ex] at cov
 have en:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962:=by clear*-ev eq;omega
 have cash:(exceptionalCount f:ℤ)<=(uoD f).card:=by
  have sub:udc f⊆umK f:=fun _ hi=>Finset.mem_union_left _ hi
  have h:=Finset.card_le_card sub
  rw[uBFq]
  clear*-en cov h;omega
 have twoBound:(exceptionalCount f:ℤ)<=(upS f).card:=by
  have h:min 285963 (udc f).card<=(upS f).card:=(VEV f).choose_spec.2.2
  clear*-en cov h;omega
 have deep:(udc f).card<=(ujU d.D).card:=by
  apply Finset.card_le_card
  rw[urY]
  intro i hi
  obtain ⟨ord,ex,_⟩:=ukj.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ ord,(d.slopeFibre i).mpr ex⟩
 have twoEq:(upS f).card=exceptionalCount f:=by
  have rhs:(upS f).card<=(udc f).card:=Finset.card_le_card Finset.inter_subset_right
  rw[ex] at deep
  omega
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n:ℤ:=count f.k 0
 let m:ℤ:=count f.k 1
 let v:ℤ:=count f.k 3
 let exc:ℤ:=exceptionalCount f
 let finite:ℤ:=(uoD f).card
 let tau:ℤ:=den.natDegree
 have hn:0<=n:=Int.natCast_nonneg _
 have hm:0<=m:=Int.natCast_nonneg _
 have hv:0<=v:=Int.natCast_nonneg _
 have he:0<=exc:=Int.natCast_nonneg _
 have nf:0<=finite:=Int.natCast_nonneg _
 have fc:finite<=exc+m:=by
  have b:=zIJ d
  rw[ex] at b
  change ((uoD f).card:ℤ)<=(exceptionalCount f:ℤ)+(count f.k 1:ℤ)
  rw[<-Nat.cast_add]
  exact Int.ofNat_le.mpr b
 have smallOnes:count f.k 1<=262535:=by
  have room:=row.width
  have hi:=row.rdom
  have lo:=row.third
  have msmall:m<=262535:=by
   clear * - room hi lo hn hv;omega
  exact Int.ofNat_le.mp msmall
 have gapCap (zz:K) (hz:zz∈S):G_val f.WF f.k (Az zz)<=t+4*n+2*m-2*v-235920:=by
  obtain ⟨data⟩:=native zz hz
  have cap' (i:I):data.D.k i<=3:=data.orders.symm ▸ cap i
  have c:=ueQ data cap
  have bound:=zEe data cap'
  dsimp only at bound
  rw[data.weight,data.orders,data.fitSet,c.1,c.2.1,c.2.2.2] at bound
  exact bound
 obtain ⟨topT,topV,topF,topGap,paid⟩:=uARVExc.wi1 q hq t row.k row.e n m v tau exc finite
  hn hm hv he nf row.first row.pair row.third row.odd row.strong cash row.kcap row.rdom row.ef fc row.gate
 have pass:uARVExc.wc4 f den.natDegree false:=by
  unfold uARVExc.wc4
  rw[twoEq]
  exact paid
 exact uARVExc.uzB hq f ht (by unfold t at topT;omega) height den red cap (by omega) smallOnes
  (by unfold v at topV;omega) (Int.ofNat_le.mp topF) S P Az native
  (fun zz hz=>(gapCap zz hz).trans_lt (by omega))
  (uARVExc.uzX hq f ht height cap den red pass)
theorem uCh9 (hq:q=1\/q=2) (window:ResidualWindow f)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529398)
 (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318339000+1197*count f.k 3)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
 (row:uxZ.uAQ9 d.D):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 unfold uxZ.uAQ9 at row
 obtain ⟨bill,⟨rows⟩⟩:=row
 have height:=window.height
 have ht:=window.lower
 have eq:(three f).card=count f.k 3:=rfl
 have ex:(ujU d.D).card=exceptionalCount f:=by
  rw[urY,ucu.uss d]
  rfl
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,ex] at bill rows
 have cov:=uDdl d
 rw[ex,stable] at cov
 have cash:(241132:ℤ)<=(uns f).card\/
  (exceptionalCount f:ℤ)-den.natDegree<=(uns f).card:=by
  rw[uBFp]
  clear*-cov;omega
 let t:ℤ:=(f.WF:ℤ)-5242874
 have ht0:0<=t:=by unfold t;omega
 let n:ℤ:=count f.k 0
 let m:ℤ:=count f.k 1
 let v:ℤ:=count f.k 3
 let tau:ℤ:=den.natDegree
 let exc:ℤ:=exceptionalCount f
 let finite:ℤ:=(uns f).card
 let refund:ℤ:=(uri f).card
 have hn:0<=n:=Int.natCast_nonneg _
 have hm:0<=m:=Int.natCast_nonneg _
 have hv:0<=v:=Int.natCast_nonneg _
 have sz:0<=tau:=Int.natCast_nonneg _
 have nn:0<=exc:=Int.natCast_nonneg _
 have nf:0<=finite:=Int.natCast_nonneg _
 have gapCap (zz:K) (hz:zz∈S):G_val f.WF f.k (Az zz)<=t+4*n+2*m-2*v-235920:=by
  obtain ⟨data⟩:=native zz hz
  have cap' (i:I):data.D.k i<=3:=data.orders.symm ▸ cap i
  have counts:=ueQ data cap
  have b:=zEe data cap'
  dsimp only at b
  rw[data.weight,data.orders,data.fitSet,counts.1,counts.2.1,counts.2.2.2] at b
  exact b
 have degree:1048576<=3*t+4*rows.a-5*rows.k\/74500<rows.a\/t<190000\/
  275000<t\/rows.k< -50000\/23100<rows.k:=by
  by_cases ha:rows.a<=74500
  ·by_cases tl:190000<=t
   ·by_cases th:t<=275000
    ·by_cases kl: -50000<=rows.k
     ·by_cases kh:rows.k<=23100
      ·exact Or.inl (rows.degree ha tl th kl kh)
      ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (lt_of_not_ge kh)))))
     ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lt_of_not_ge kl)))))
    ·exact Or.inr (Or.inr (Or.inr (Or.inl (lt_of_not_ge th))))
   ·exact Or.inr (Or.inr (Or.inl (lt_of_not_ge tl)))
  ·exact Or.inr (Or.inl (lt_of_not_ge ha))
 by_cases wide:308000<=t+4*n+2*m-2*v
 ·obtain ⟨topT,topV,paid⟩:=uARWHigh.wi1 q hq t rows.k rows.a n m v tau exc finite refund
   ht0 hn hm hv sz nn nf rows.apos rows.res rows.lower rows.finite rows.parity
   rows.joint rows.den rows.cross rows.short41b wide cash degree
  exact uARWHigh.uzB (marks:=false) hq f ht (by unfold t at topT;omega) height den red cap (by clear*-ev;omega)
   (by unfold v at topV;omega) S P Az native
   (fun zz hz => (gap zz hz).trans (by decide:(82301:ℤ) < 85001))
   (uARWHigh.uzX hq f ht height cap den red paid)
 ·obtain ⟨topT,topV,topGap,paid⟩:=uARWLow.wi1 q hq t rows.k rows.a n m v tau exc finite refund
   ht0 hn hm hv sz nn nf rows.apos rows.res rows.lower rows.finite rows.parity
   rows.joint rows.den rows.cross rows.short41b (le_of_lt (lt_of_not_ge wide)) cash degree
  exact uARWLow.uzB (marks:=false) hq f ht (by unfold t at topT;omega) height den red cap (by clear*-ev;omega)
   (by unfold v at topV;omega) S P Az native (fun zz hz => (gapCap zz hz).trans_lt (by omega))
   (uARWLow.uzX hq f ht height cap den red paid)
