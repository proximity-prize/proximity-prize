import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.SharpSmall78Core
import ProximityPrize.SubmissionBinaryLower.E8Pay78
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
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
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
local notation "P" => ContactPoly (Polynomial K)
private theorem paidThin76 {f:P} {h:B} {w W s q T H b M N J D:ℕ}
 (hw:0<w)
 (hs:f.natDegree=1) (hi:contactDeriv f=0) (cap:∀i,(f.coeff i).natDegree<=5)
 (hc:(f.coeff 1).natDegree=4) (ht:mixed q f<=H)
 (hwf:wdeg w f<=D+5*w) (gate:Gate f h H)
 (lm:W+(J-4)*D<2*M) (ln:T+(J-4)*H<N)
 (u:Slots w W s q T->K) (ut:totalDegree (source q T u)<=J)
 (eu:checkMap f h w W s q T H b M N J u=0):
 Paid f (source q T u) h b:=by
 constructor;intro z hl p hr
 rcases gate.top with e|e
 .simp[e,atSeed]
 have hf:Five f:=⟨hi,hs.le,e,fun i j hj=>coeff_eq_zero_of_natDegree_lt ((cap i).trans_lt hj),hc.le⟩
 have hg:Cap (source q T u) (J-4+4):=by
  intro r y hy
  exact (upw.mp ut) r y (by omega)
 have hit:batch h s b M N H (reduce f (J-4) (source q T u))=0:=by
  unfold checkMap filterMap at eu
  rw[dif_pos hf] at eu
  exact eu
 obtain ⟨inv,sl,fw,fm⟩:=unI hw u
 exact at_message z p (force_all hf (fits_of hwf ht) (fits_of fw fm) gate.ht gate.all sl hg inv lm ln hit) hl hr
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
theorem uCPP76 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<= s) (hH:H<= T) (hJB:W/(w-1)<= JB\/J+s<= JB)
  (x:I-> K) (y:I-> K[X]) (hy:∀ i,(y i).natDegree<= q)
  (orders primaryOrder:I->ℕ) (reg:R-> I) (bad:B-> I) (regularDepth regularPrimary:R->ℕ) (exceptionalDepth:B->ℕ)
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree<=5) (quartic:(F.coeff 1).natDegree=4)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B-> Fibre K) (db:B->ℕ)
  (hd:∀ i,db i<= JB) (hLne:∀ i,L i≠0)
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
    Fintype.card (ud7 B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   uiU.Paid F (source q T u) hE bd /\
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) /\
   (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)-> K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ud7 B s JB T H exceptionalDepth db-> K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)-> ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)-> K) :=
  LinearMap.pi (fun i =>
   (ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ut0 K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs49 K s JB T H (exceptionalDepth i) :=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ud2 B s JB T H exceptionalDepth-> K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let ERows:=(uiU.checkMap F hE w W s q T H bd Mx Nz JB).comp sourceRead
 let rows:=primaryRows.prod (regularRows.prod (BRows.prod ERows))
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  umH.Sharp.uAHz (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have unique:∀ u,rows u=0 -> out u=0 -> u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (gradedNative d w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2.1) eq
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
 have sz :
   Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)-> ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)-> K)×((ud2 B s JB T H exceptionalDepth-> K)×uiU.Batch hE s bd Mx Nz H)))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)-> K)<Module.finrank K ((U×V)×C):=by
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
 have totalBound : udH.totalDegree (source q T U') <= JB := by
  rcases hJB with wBound | jBound
  .let restricted := udH.restrict w W s q T JB U'
   have enlarge : udH.extend w W s q T JB restricted = U' := by
    funext i
    change (if h : uck.grade i.1.val <= JB then U' i else 0) = U' i
    rw [dif_pos ((unw.u7P w W s hw i.1).trans wBound)]
   simpa only [enlarge] using udH.u5o hw0 restricted
  .change udH.totalDegree (source q T (gradedNative d w W s q T J u)) <= JB
   rw [r]
   apply udH.upw.mpr
   intro k j large
   change ((∑ g : Grades w W s q T J d.natDegree (seedDegree d),
     nativeLinear d d.derivative ^ ucF.cut J g.val.val * gradedSlice d w W s q T J u g).coeff k).coeff j = 0
   simp only [finsetSum_coeff]
   apply Finset.sum_eq_zero
   intro g _
   apply grade_term d w W s q T J hw0 u g
   have h := g.property.2.1
   unfold ucF.cut at h
   omega
 have hit : ERows ((u,v),z) = 0 := congrArg (fun p => p.2.2.2) zero
 have pay := uiU.paidThin76 (b:=bd) (M:=Mx) (N:=Nz) (w:=w) (W:=W) (s:=s)
  (q:=q) (T:=T) hw0 slope inv fdeg quartic height wCap gate lm ln U' totalBound hit
 refine ⟨U',v,pay,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 .exact uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 .have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact ubo.uAms F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 .have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   .exact (uAW9 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   .exact (uAlw dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact ug8.uAS7 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem uCPT76 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<= s) (hH:H<= T) (hJB:W/(w-1)<= JB\/J+s<= JB)
  (x:I-> K) (y:I-> K[X]) (hy:∀ i,(y i).natDegree<= q)
  (orders primaryOrder:I->ℕ) (reg:R-> I) (bad:B-> I) (regularDepth:R->ℕ) (exceptionalDepth:B->ℕ)
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree<=5) (quartic:(F.coeff 1).natDegree=4)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B-> Fibre K) (db:B->ℕ)
  (hd:∀ i,db i<= JB) (hLne:∀ i,L i≠0)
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
    Fintype.card (ud7 B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   uiU.Paid F (source q T u) hE bd /\
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) /\
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)) :=
 uCPP76 hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
  (fun r => primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
  cap fdeg quartic ord exactOrd a L db hd hLne ha hL bad0 gate wCap lm ln surplus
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
private theorem uCIb76 (n:ℕ) (h:n<=5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem uAFu76 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<= s) (hH:H<= T) (hJB:W/(w-1)<= JB\/J+s<= JB)
  (x:I↪K) (y:I-> K[X]) (reg:R-> I) (ex:E-> I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
  (mark: ∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F<= WF) (hwf:w-1<= WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree<= q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E-> Fibre K) (db:E->ℕ)
  (hd: ∀ i,db i<= JB) (hLne: ∀ i,L i≠0)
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
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<= J+4*s /\
   excluded.card<= Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q' w+2*depth*regularSites.card<= W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) /\
   ∀ z∉excluded,uiU.Clear x F hE z->∀ (P:K[X]) (fits:Finset I),P.natDegree<= w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<2*bd*hE.natDegree+(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,pay,proper,capG,primary,rtests,etests⟩:=uCPT76 hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg quartic ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=> uCIb76 (er i) (er5 i)) hL bad0 gate wCap lm ln surplus
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<= J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 have regular (r:R) : ∀ l<br r,∀ j,resultantOrder (m (reg r)) (k (reg r)) s<=2*l+j ->
   j<=J+4*s -> ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0 := by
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ufw76 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (de:ℕ) (dBound:de<=428636) (mix:2702*(udc f).card+600*de<=270000000)
  (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (wt:ubm Q wY+2*1293*(regular f).card<=weight f+600*de+2820*(f.WF-(wY-1))):
  ubm Q wY<=30223297908:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 have up:f.WF-1048574<=4622936:=Nat.sub_le_sub_right hi 1048574
 have top:ubm Q wY+2*1293*(regular f).card<=
   2*(5552*1476660+1293*(regular f).card+2694*(three f).card+1351*(udc f).card)+
   600*de+2820*4622936:=
  wt.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 2820 up))
 linarith only[top,mix,n3]
theorem ufv76 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (de:ℕ) (dBound:de<=428636) (mix:2702*(udc f).card+600*de<=270000000)
  (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az)
  (wt:ubm Q wY+2*1293*(regular f).card<=weight f+600*de+2820*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2820<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2586 else 0))
  (gapHi:G_val f.WF f.k Az<83301):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(5552:ℤ)*((Az.card:ℤ)-(A:ℤ))<=504906000:=by
 classical
 have site (i:I):
   (11104:ℤ)+(if i∈three f then (5388:ℤ) else 0)+(if i∈udc f then (2702:ℤ) else 0)+2820*(2*(f.k i:ℤ)-1) <=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1293 else 0) (if i∈three f then 2694 else 0)
   (if i∈udc f then 1351 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2586*((regular f).card:ℤ) <=
   2*(5552*1476660+1293*((regular f).card:ℤ)+2694*((three f).card:ℤ)+1351*((udc f).card:ℤ))-1+600*(de:ℤ)+2820*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(5552*1476660+1293*(regular f).card+2694*(three f).card+1351*(udc f).card):=
   (fun r t e=> (by lia:1<=2*(5552*1476660+1293*r+2694*t+1351*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5552*1476660+1293*((regular f).card:ℤ)+2694*((three f).card:ℤ)+1351*((udc f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=83300:=by omega
 have hEC:2702*((udc f).card:ℤ)+600*(de:ℤ)<=270000000:=by exact_mod_cast mix
 have hFitExc:(0:ℤ)<=((Az ∩ udc f).card:ℤ):=by positivity
 change _-_+2*(5552:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(504906000:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
def priceWitness76 (q:ℕ):CapWitness:=
 ⟨true,1840,11245806902,172,81,428004,18921365953,(if q=1 then 30165075703 else 50870574651),0,0⟩
theorem priced76 (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5552 27783 30223297908 504906000 q (313655545*q)
   (5936200000000000000*q) (priceWitness76 q)=true:=by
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def sourcePart76 (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=313537105*q
 (W+1)*((T+1)*46549532-q*449726663972-h*3739615630) -
  (T+1)*471572071051235100+q*5696263094940615633040+h*70242635883645069815 -
  tau*((T+1)*3739615630-q*66988669186720-h*5273792444830)
def cofactorPart76 (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=313537105*q
 (W-WF+2)*((T-H+1)*46521750-q*449341950750-h*3735639430) -
  (T-H+1)*471168670446903000+q*5689947675951385365750+h*70150322454190932215 -
  tau*((T-H+1)*3735639430-q*66900632145340-h*5266317189770)
def groupedDebt76 (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=313537105*q
 n₀*localCost q T H 5552 0 +
 n₁*localCost q T H 5552 1 +
 (E-N)*localCost q T H 5552 2 +
 N*localCost q T H 6903 2 +
 nᵣ*localCost q T H 6845 2 +
 n₃*localCost q T H 8246 3 +
 nᵣ*((feeRows 6845 2820 1293 16503)*((T:ℤ)+2820*H+1)-217437528175*q) +
 N*(5635021*((T:ℤ)+1)+134178826054*H)
def outerCost76 (q:ℕ) (de:ℤ):ℤ:=3420*5*(300*de*(314348503*q+1)+15445336173*(600*42*q))
def rawMargin76 (q H h:ℕ) (t n₀ n₁ n₃ E tau N de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N+600*de
 sourcePart76 q h W tau-cofactorPart76 q H h W (t+5242874) tau -
  2*groupedDebt76 q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N - 2*outerCost76 q de
def udx76 (q:ℕ) (t n₀ n₁ n₃ E tau N de:ℤ):Prop:=
 1048575*19323+2820*tau<=affineWeight n₀ n₁ n₃ E N+600*de /\
 1048575*19318+2819*tau<=affineWeight n₀ n₁ n₃ E N+600*de-(t+5242874) /\
 0 < rawMargin76 q (5*q) 0 t n₀ n₁ n₃ E tau N de /\
 0 < rawMargin76 q (42*q) 0 t n₀ n₁ n₃ E tau N de /\
 0 < rawMargin76 q (42*q) (37*q) t n₀ n₁ n₃ E tau N de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass76 (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N de:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
  (ec:E+3*n₃<=289412) (small:0<=N) (nt:N<=80000) (dn:0<=de)
  (room:0<=(1558452986:ℤ)-t-2820*tau+2702*N-2586*n₀-2586*n₁+2802*n₃-2586*E+600*de)
  (row:291913860000<=1000000*t+2349900*n₀+1174830*n₁-1187820*n₃-85480*tau+155800*N+137100*de):
  udx76 q t n₀ n₁ n₃ E tau N de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold affineWeight;linarith only[dn,room,ec,ht,he,hv,hz,nt]
 .unfold affineWeight;linarith only[dn,room,ec,hz,he,hv,ht,nt]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin76,outerCost76,affineWeight,sourcePart76,cofactorPart76,groupedDebt76,localCost,feeRows,
    uA5h.1,uA5h.2,uA5f.1,uA5f.2,uA5g.1,uA5g.2,uA5e.1,uA5e.2,uA67.1,uA67.2,uA66.1,uA66.2,uA65.1,uA65.2,uA64.1,uA64.2,uA71.1,uA71.2,uA70.1,uA70.2] <;>
   linarith only[dn,small,nt,row,hn0,hn1,hv,he,hz,ht,room,ec]
theorem ugr76 (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N de:ℤ) (pass:udx76 q t n₀ n₁ n₃ E tau N de):
  0 < rawMargin76 q H h t n₀ n₁ n₃ E tau N de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin76 q (5*q) 0 t n₀ n₁ n₃ E tau N de:=c0
 have p1:0 < rawMargin76 q (42*q) 0 t n₀ n₁ n₃ E tau N de:=c1
 have p2:0 < rawMargin76 q (42*q) (37*q) t n₀ n₁ n₃ E tau N de:=c2
 have eq:37*(q:ℤ)*rawMargin76 q H h t n₀ n₁ n₃ E tau N de =
   (42*(q:ℤ)-H)*rawMargin76 q (5*q) 0 t n₀ n₁ n₃ E tau N de +
   ((H:ℤ)-5*q-h)*rawMargin76 q (42*q) 0 t n₀ n₁ n₃ E tau N de +
   (h:ℤ)*rawMargin76 q (42*q) (37*q) t n₀ n₁ n₃ E tau N de:=by
  unfold rawMargin76 outerCost76 sourcePart76 cofactorPart76 groupedDebt76 localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem hT_aux76 {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=313537105*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugw76 {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(16503+2820)+h*2820<=313537105*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv76 {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(16503+2820-5)+h*2819<=313537105*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugp76 {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=10890):
  q*(2820+2*pd)<=313537105*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq76 {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=10890):
  q*(2819+2*(pd-k))<=313537105*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt76 {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=313537105*q+2820*H):d<=313655545*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem lmAux76 (r t m d:ℕ)
 (hx:2702*m+600*d<=270000000) (hy:t<=96471) (hz:r<=2097152) :
 2*(5552*1476660+1293*r+2694*t+1351*m)-1+600*d+(19323-4)*428636<2*15445336173:=by lia
theorem ugZ76 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (hexc:(udc f).card<=80000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree<=428636) (mix:2702*(udc f).card+600*hE.natDegree<=270000000)
  (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:udx76 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=313537105*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux76 hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (udc f).card:=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+600*hE.natDegree
 have weq:(W:ℤ)=(weight f:ℤ)+600*hE.natDegree:=by unfold W;push_cast;rfl
 have roomS:1048575*(16503+2820)+2820*d.natDegree<=W:=by
  have:=pass.1;rw[<- hW_eq,<- weq] at this;exact_mod_cast this
 have hWF_le:f.WF<=W:=by
  apply le_trans (b:=weight f) _ (Nat.le_add_right _ _)
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(16503+2820-5)+2819*d.natDegree<=W-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq,<- weq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(16503+2820)+h*2820<=T+1:=ugw76 hq height hseed
 have cr:q*(16503+2820-5)+h*2819<=T-H+1:=ugv76 hq height hseed
 have lowG:rectangleDimension 1048575 (W) 2820 q T 16503 d.natDegree h 1 <=
   2*(Fintype.card (GradedSlots wY (W) 2820 q T 16503 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W) 2820 q T 16503 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (W-f.WF) 2819 q (T-H) 16499 d.natDegree h):ℤ) <=
   rectangleDimension 1048575 (W-f.WF) 2819 q (T-H) 16499 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W-f.WF) 2819 q (T-H) 16499 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (W) 2820 q T 16503 d.natDegree h 1=sourcePart76 q h (W) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart76,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (W-f.WF) 2819 q (T-H) 16499 d.natDegree h 2=cofactorPart76 q H h (W) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart76,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr76 q H h hq hlo height hseed _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2820 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2819 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2820+2*primaryDepth f i)<=T+1:=ugp76 hq hd
  have r2:q*(2819+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq76 hq height hd
  have a:=udb (primaryDepth f i) 2820 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2819 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (W-f.WF) 2819 q (T-H) 16499 d.natDegree h 2 +
   2*outerCost76 q hE.natDegree +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 6845 2820 1293 16503)*((T:ℤ)+2820*H+1)-217437528175*q)+
    ((udc f).card:ℤ)*(5635021*((T:ℤ)+1)+134178826054*H)) <
   rectangleDimension 1048575 (W) 2820 q T 16503 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin76 groupedDebt76 at pos;rw[<- hW_eq,<- weq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 6845 2820 1293 16503 q (T+2820*H)):ℤ) =
   (feeRows 6845 2820 1293 16503:ℤ)*((T:ℤ)+2820*H+1)-217437528175*q:=by
  have hc:q*(16503+4*2820)<=T+2820*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 6845 2820 1293 16503 q (T+2820*H) (by decide) (by decide) hc
  have tm:ubo.usd 6845 2820 1293 16503=1304625169050:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 6845 2820 1293 16503 q (T+2820*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f T H hT
 have nr:Module.finrank K (uiU.Batch hE 2820 300 15445336173 (314348503*q+1) H)<=
   3420*5*(300*hE.natDegree*(314348503*q+1)+15445336173*(600*(42*q))):=by
  exact (uiU.batch_rank gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 600 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 2820 300 15445336173 (314348503*q+1) H):ℤ)<=outerCost76 q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold outerCost76;push_cast at p;linarith only[p]
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2820 q T)) +
    (regular f).card*Fintype.card (ubo.TightTests 6845 2820 1293 16503 q (T+2820*H)) +
    Fintype.card (ud2 ↥(udc f) 2820 19323 T H (fun _=> 1351)) +
    Module.finrank K (uiU.Batch hE 2820 300 15445336173 (314348503*q+1) H)+
    Fintype.card (GradedSlots wY (W-f.WF) 2819 q (T-H) 16499 d.natDegree h) <
   Fintype.card (GradedSlots wY (W) 2820 q T 16503 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2819 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 2820 19323 T H (fun _=> 1351) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)->I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 1 H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2820 q T)) +
    (∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2820 1293 16503 q (T+2820*H))) +
    Fintype.card (ud2 ↥(udc f) 2820 19323 T H (fun _=> 1351)) +
    Module.finrank K (uiU.Batch hE 2820 300 15445336173 (314348503*q+1) H)+
    Fintype.card (GradedSlots wY (W-wdeg wY f.F) 2819 q (T-mixed q f.F) 16499 d.natDegree h) <
   Fintype.card (GradedSlots wY (W) 2820 q T 16503 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2819 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 2820 19323 T H (fun _=> 1351) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2820 1293 16503 q (T+2820*H))) =
    (regular f).card*Fintype.card (ubo.TightTests 6845 2820 1293 16503 q (T+2820*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (W-wdeg wY f.F) 2819 q (T-mixed q f.F) 16499 d.natDegree h) =
    Fintype.card (GradedSlots wY (W-f.WF) 2819 q (T-H) 16499 d.natDegree h):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1293:ℕ)=1293:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\1293=missDepth f i)\/(∃ j,e j=i/\1351=missDepth f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  .simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 have lm:W+(19323-4)*428636<2*15445336173:=by
  exact lmAux76 _ _ _ _ mix n3 rcap
 have ln:T+(19323-4)*H<314348503*q+1:=by
  unfold T;clear * - height;omega
 have hwcap:wdeg wY f.F<=428636+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uAFu76
  (J:=16503) (JB:=19323) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1293 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1293) (fun _=> 1351) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=>1) (fun _=> by decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) gate hwcap lm ln num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=313655545*q:=fun j a=>
  ugt76 hq height (sc j a)
 have hcharge: (udc f).card<=80000 /\ (three f).card<=96471:=⟨hexc,n3⟩
 have qw:ubm Q wY<=30223297908:=ufw76 hE.natDegree deg mix hi n3 wt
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
   (by have t:=ugs f (Az z) many (forced z hzS); unfold W; rw[Nat.add_comm (weight f)]; exact Nat.add_lt_add_left t _)
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(5552:ℤ)*((Az z).card-(A:ℤ))<=504906000:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv76 hE.natDegree deg mix kcap (forced z hzS) wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5552 27783 (313655545*q) 30223297908 504906000
   (priceWitness76 q) (priced76 q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.u1U
namespace ProximityPrize.SubmissionBinaryLower.SharpSmall78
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open u1U (charge_gap excTwo ue9 ud4 uoc)
theorem ufw76 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (de:ℕ) (dBound:de<=428636) (mix:1328*(udc f).card+586*de<=90000000)
  (hi:f.WF<=5671510) (n3:(three f).card<=10000)
  (wt:ubm Q wY+2*671*(regular f).card<=weight f+586*de+1459*(f.WF-(wY-1))):
  ubm Q wY<=15181159344:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 have up:f.WF-1048574<=4622936:=Nat.sub_le_sub_right hi 1048574
 have top:ubm Q wY+2*671*(regular f).card<=
   2*(2821*1476660+671*(regular f).card+749*(three f).card+664*(udc f).card)+
   586*de+1459*4622936:=
  wt.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 1459 up))
 linarith only[top,mix,n3]
theorem ufv76 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (de:ℕ) (dBound:de<=428636) (mix:1328*(udc f).card+586*de<=90000000)
  (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az)
  (wt:ubm Q wY+2*671*(regular f).card<=weight f+586*de+1459*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 1459<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1342 else 0))
  (gapHi:G_val f.WF f.k Az<83301):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2821:ℤ)*((Az.card:ℤ)-(A:ℤ))<=211534700:=by
 classical
 have site (i:I):
   (5642:ℤ)+(if i∈three f then (1498:ℤ) else 0)+(if i∈udc f then (1328:ℤ) else 0)+1459*(2*(f.k i:ℤ)-1) <=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 671 else 0) (if i∈three f then 749 else 0)
   (if i∈udc f then 664 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+1342*((regular f).card:ℤ) <=
   2*(2821*1476660+671*((regular f).card:ℤ)+749*((three f).card:ℤ)+664*((udc f).card:ℤ))-1+586*(de:ℤ)+1459*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(2821*1476660+671*(regular f).card+749*(three f).card+664*(udc f).card):=
   (fun r t e=> (by lia:1<=2*(2821*1476660+671*r+749*t+664*e))) _ _ _
  have hW:(weight f:ℤ)=2*(2821*1476660+671*((regular f).card:ℤ)+749*((three f).card:ℤ)+664*((udc f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=83300:=by omega
 have hEC:1328*((udc f).card:ℤ)+586*(de:ℤ)<=90000000:=by exact_mod_cast mix
 have hFitExc:(0:ℤ)<=((Az ∩ udc f).card:ℤ):=by positivity
 change _-_+2*(2821:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(211534700:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
def priceWitness76 (q:ℕ):CapWitness:=
 ⟨true,773,10676762152,91,153,427932,7939144274,if q=1 then 18613809274 else 33259123942,0,0⟩
theorem priced76 (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 2821 14208 15181159344 211534700 q (747658514*q)
   (5936200000000000000*q) (priceWitness76 q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel

end ProximityPrize.SubmissionBinaryLower.SharpSmall78

namespace ProximityPrize.SubmissionBinaryLower.SharpSmall78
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def sourcePart76 (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=747597236*q
 (W+1)*((T+1)*12220394-q*60066293020-h*518156920) -
  (T+1)*62984004291722764+q*386719499817052885490+h*4945220843704291025 -
  tau*((T+1)*518156920-q*4716135145920-h*378125411680)
def cofactorPart76 (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=747597236*q
 (W-WF+2)*((T-H+1)*12206187-q*59965946595-h*517092579) -
  (T-H+1)*62878783555591938+q*385880899605137667342+h*4932622968809083578 -
  tau*((T-H+1)*517092579-q*4704120863253-h*377090162181)
def groupedDebt76 (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=747597236*q
 n₀*localCost q T H 2821 0 +
 n₁*localCost q T H 2821 1 +
 (E-N)*localCost q T H 2821 2 +
 N*localCost q T H 3485 2 +
 nᵣ*localCost q T H 3492 2 +
 n₃*localCost q T H 3570 3 +
 nᵣ*((feeRows 3492 1459 671 8372)*((T:ℤ)+1459*H+1)-29337663971*q) +
 N*(1409672*((T:ℤ)+1)+16956486992*H)
def outerCost76 (q:ℕ) (de:ℤ):ℤ:=2045*5*(293*de*(748009970*q+1)+7731654157*(586*42*q))
def rawMargin76 (q H h:ℕ) (t n₀ n₁ n₃ E tau N de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N+586*de
 sourcePart76 q h W tau-cofactorPart76 q H h W (t+5242874) tau -
  2*groupedDebt76 q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N - 2*outerCost76 q de
def udx76 (q:ℕ) (t n₀ n₁ n₃ E tau N de:ℤ):Prop:=
 1048575*9831+1459*tau<=affineWeight n₀ n₁ n₃ E N+586*de /\
 1048575*9826+1458*tau<=affineWeight n₀ n₁ n₃ E N+586*de-(t+5242874) /\
 0 < rawMargin76 q (5*q) 0 t n₀ n₁ n₃ E tau N de /\
 0 < rawMargin76 q (42*q) 0 t n₀ n₁ n₃ E tau N de /\
 0 < rawMargin76 q (42*q) (37*q) t n₀ n₁ n₃ E tau N de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass76 (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N de:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
  (ec:E+3*n₃<=289412) (small:0<=N) (nt:N<=80000) (dn:0<=de)
  (room:0<=(837152878:ℤ)-t-1459*tau+1328*N-1342*n₀-1342*n₁+156*n₃-1342*E+586*de)
  (row:(0<(-290841694849505)+1000000000*t+2347598262*n₀+1173560531*n₁-1108896337*n₃+754*E-87196386*tau+152512834*N+190897331*de /\ 0<(-290851728508936)+1000000000*t+2347604063*n₀+1173566332*n₁-1108866505*n₃+6555*E-87198487*tau+152397287*N+190926343*de /\ 0<(-290860350371806)+1000000000*t+2347614777*n₀+1173574585*n₁-1108869503*n₃+12347*E-87194472*tau+152391876*N+190924214*de /\ 0<(-290841694849797)+1000000000*t+2347598262*n₀+1173560531*n₁-1108896337*n₃+754*E-87196386*tau+152512834*N+190897331*de /\ 0<(-290851728509234)+1000000000*t+2347604063*n₀+1173566332*n₁-1108866505*n₃+6555*E-87198487*tau+152397287*N+190926343*de /\ 0<(-290860350372110)+1000000000*t+2347614777*n₀+1173574585*n₁-1108869503*n₃+12347*E-87194472*tau+152391876*N+190924214*de)):
  udx76 q t n₀ n₁ n₃ E tau N de:=by
 obtain ⟨ep0,ep1,ep2,ep3,ep4,ep5⟩:=row
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold affineWeight;linarith only[dn,room,ec,ht,he,hv,hz,nt]
 .unfold affineWeight;linarith only[dn,room,ec,hz,he,hv,ht,nt]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin76,outerCost76,affineWeight,sourcePart76,cofactorPart76,groupedDebt76,localCost,feeRows,
    uA5h.1,uA5h.2,uA5f.1,uA5f.2,uA5g.1,uA5g.2,uA5e.1,uA5e.2,uA67.1,uA67.2,uA66.1,uA66.2,uA65.1,uA65.2,uA64.1,uA64.2,uA71.1,uA71.2,uA70.1,uA70.2] <;>
   linarith only[dn,small,nt,ep0,ep1,ep2,ep3,ep4,ep5,hn0,hn1,hv,he,hz,ht,room,ec]
theorem ugr76 (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N de:ℤ) (pass:udx76 q t n₀ n₁ n₃ E tau N de):
  0 < rawMargin76 q H h t n₀ n₁ n₃ E tau N de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin76 q (5*q) 0 t n₀ n₁ n₃ E tau N de:=c0
 have p1:0 < rawMargin76 q (42*q) 0 t n₀ n₁ n₃ E tau N de:=c1
 have p2:0 < rawMargin76 q (42*q) (37*q) t n₀ n₁ n₃ E tau N de:=c2
 have eq:37*(q:ℤ)*rawMargin76 q H h t n₀ n₁ n₃ E tau N de =
   (42*(q:ℤ)-H)*rawMargin76 q (5*q) 0 t n₀ n₁ n₃ E tau N de +
   ((H:ℤ)-5*q-h)*rawMargin76 q (42*q) 0 t n₀ n₁ n₃ E tau N de +
   (h:ℤ)*rawMargin76 q (42*q) (37*q) t n₀ n₁ n₃ E tau N de:=by
  unfold rawMargin76 outerCost76 sourcePart76 cofactorPart76 groupedDebt76 localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega

end ProximityPrize.SubmissionBinaryLower.SharpSmall78

namespace ProximityPrize.SubmissionBinaryLower.SharpSmall78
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem hT_aux76 {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=747597236*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugw76 {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(8372+1459)+h*1459<=747597236*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv76 {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(8372+1459-5)+h*1458<=747597236*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugp76 {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=4905):
  q*(1459+2*pd)<=747597236*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq76 {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=4905):
  q*(1458+2*(pd-k))<=747597236*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt76 {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=747597236*q+1459*H):d<=747658514*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem lmAux76 (r t m d:ℕ)
 (hx:1328*m+586*d<=90000000) (hy:t<=10000) (hz:r<=2097152) :
 2*(2821*1476660+671*r+749*t+664*m)-1+586*d+(9831-4)*428636<2*7731654157:=by lia
theorem ugZ76 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=10000)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (hexc:(udc f).card<=80000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree<=428636) (mix:1328*(udc f).card+586*hE.natDegree<=90000000)
  (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:udx76 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=747597236*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux76 hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (udc f).card:=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+586*hE.natDegree
 have weq:(W:ℤ)=(weight f:ℤ)+586*hE.natDegree:=by unfold W;push_cast;rfl
 have roomS:1048575*(8372+1459)+1459*d.natDegree<=W:=by
  have:=pass.1;rw[<- hW_eq,<- weq] at this;exact_mod_cast this
 have hWF_le:f.WF<=W:=by
  apply le_trans (b:=weight f) _ (Nat.le_add_right _ _)
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(8372+1459-5)+1458*d.natDegree<=W-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq,<- weq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(8372+1459)+h*1459<=T+1:=ugw76 hq height hseed
 have cr:q*(8372+1459-5)+h*1458<=T-H+1:=ugv76 hq height hseed
 have lowG:rectangleDimension 1048575 (W) 1459 q T 8372 d.natDegree h 1 <=
   2*(Fintype.card (GradedSlots wY (W) 1459 q T 8372 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W) 1459 q T 8372 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (W-f.WF) 1458 q (T-H) 8368 d.natDegree h):ℤ) <=
   rectangleDimension 1048575 (W-f.WF) 1458 q (T-H) 8368 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W-f.WF) 1458 q (T-H) 8368 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (W) 1459 q T 8372 d.natDegree h 1=sourcePart76 q h (W) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart76,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (W-f.WF) 1458 q (T-H) 8368 d.natDegree h 2=cofactorPart76 q H h (W) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart76,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr76 q H h hq hlo height hseed _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 1459 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 1458 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(1459+2*primaryDepth f i)<=T+1:=ugp76 hq hd
  have r2:q*(1458+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq76 hq height hd
  have a:=udb (primaryDepth f i) 1459 q T r1
  have b:=udb (primaryDepth f i-f.k i) 1458 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (W-f.WF) 1458 q (T-H) 8368 d.natDegree h 2 +
   2*outerCost76 q hE.natDegree +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 3492 1459 671 8372)*((T:ℤ)+1459*H+1)-29337663971*q)+
    ((udc f).card:ℤ)*(1409672*((T:ℤ)+1)+16956486992*H)) <
   rectangleDimension 1048575 (W) 1459 q T 8372 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin76 groupedDebt76 at pos;rw[<- hW_eq,<- weq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 3492 1459 671 8372 q (T+1459*H)):ℤ) =
   (feeRows 3492 1459 671 8372:ℤ)*((T:ℤ)+1459*H+1)-29337663971*q:=by
  have hc:q*(8372+4*1459)<=T+1459*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 3492 1459 671 8372 q (T+1459*H) (by decide) (by decide) hc
  have tm:ubo.usd 3492 1459 671 8372=176025983826:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 3492 1459 671 8372 q (T+1459*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f T H hT
 have nr:Module.finrank K (uiU.Batch hE 1459 293 7731654157 (748009970*q+1) H)<=
   2045*5*(293*hE.natDegree*(748009970*q+1)+7731654157*(586*(42*q))):=by
  exact (uiU.batch_rank gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 586 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 1459 293 7731654157 (748009970*q+1) H):ℤ)<=outerCost76 q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold outerCost76;push_cast at p;linarith only[p]
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1459 q T)) +
    (regular f).card*Fintype.card (ubo.TightTests 3492 1459 671 8372 q (T+1459*H)) +
    Fintype.card (ud2 ↥(udc f) 1459 9831 T H (fun _=> 664)) +
    Module.finrank K (uiU.Batch hE 1459 293 7731654157 (748009970*q+1) H)+
    Fintype.card (GradedSlots wY (W-f.WF) 1458 q (T-H) 8368 d.natDegree h) <
   Fintype.card (GradedSlots wY (W) 1459 q T 8372 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1458 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 1459 9831 T H (fun _=> 664) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)->I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 1 H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1459 q T)) +
    (∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 1459 671 8372 q (T+1459*H))) +
    Fintype.card (ud2 ↥(udc f) 1459 9831 T H (fun _=> 664)) +
    Module.finrank K (uiU.Batch hE 1459 293 7731654157 (748009970*q+1) H)+
    Fintype.card (GradedSlots wY (W-wdeg wY f.F) 1458 q (T-mixed q f.F) 8368 d.natDegree h) <
   Fintype.card (GradedSlots wY (W) 1459 q T 8372 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1458 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 1459 9831 T H (fun _=> 664) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 1459 671 8372 q (T+1459*H))) =
    (regular f).card*Fintype.card (ubo.TightTests 3492 1459 671 8372 q (T+1459*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (W-wdeg wY f.F) 1458 q (T-mixed q f.F) 8368 d.natDegree h) =
    Fintype.card (GradedSlots wY (W-f.WF) 1458 q (T-H) 8368 d.natDegree h):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(671:ℕ)=671:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\671=missDepth f i)\/(∃ j,e j=i/\664=missDepth f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  .simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 have lm:W+(9831-4)*428636<2*7731654157:=by
  exact lmAux76 _ _ _ _ mix n3 rcap
 have ln:T+(9831-4)*H<748009970*q+1:=by
  unfold T;clear * - height;omega
 have hwcap:wdeg wY f.F<=428636+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uAFu76
  (J:=8372) (JB:=9831) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 671 f.k (primaryDepth f) (missDepth f)
  (fun _=> 671) (fun _=> 664) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=>1) (fun _=> by decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) gate hwcap lm ln num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=747658514*q:=fun j a=>
  ugt76 hq height (sc j a)
 have hcharge: (udc f).card<=80000 /\ (three f).card<=10000:=⟨hexc,n3⟩
 have qw:ubm Q wY<=15181159344:=ufw76 hE.natDegree deg mix hi n3 wt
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
   (by have t:=ugs f (Az z) many (forced z hzS); unfold W; rw[Nat.add_comm (weight f)]; exact Nat.add_lt_add_left t _)
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(2821:ℤ)*((Az z).card-(A:ℤ))<=211534700:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv76 hE.natDegree deg mix kcap (forced z hzS) wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 2821 14208 (747658514*q) 15181159344 211534700
   (priceWitness76 q) (priced76 q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost

end ProximityPrize.SubmissionBinaryLower.SharpSmall78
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
local notation "M" => planeMap Ndom
attribute [local irreducible] Ndom
theorem squareRatioRoot (w:E) (wn:w≠0) (wd:spatialDegree w=524288):
  ∃ j<20,∃ W:E,rationalDerivative W≠0/\w=W^(2^j):=by
 rcases u84 w 20 with ⟨W,eq⟩|h
 .have nz:W≠0:=fun z=>wn (by simp[eq,z])
  have deg:=udA nz (n:=2^20)
  rw[<-eq,wd] at deg
  norm_num at deg
  omega
 .exact h
end ProximityPrize.SubmissionBinaryLower.uxZ
set_option Elab.async false
theorem squareRatioPole {a q u r T k p j i c : ℤ}
    (a0 : 0 <= a) (hi : i = 0 \/ i = 1) (hc : c = 0 \/ c = 1)
    (middle : 2*c <= q) (leading : a <= 2*q+i-2*c)
    (determinant : 2*c-i <= k)
    (centre : u = q+2*T) (polar : p = a+2*r)
    (triangle : min k (q+T) <= p)
    (bill : 6*c <= u+3*q+2*i) (ratio : j = r-T)
    (odd : a%2<=u+3*q+3*i-5*c) :
    2*max 0 (-j) <= u+3*q+3*i-4*c-a%2 := by
  by_cases hj : 0 <= -j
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
private theorem uABa (p:Fld[X]) (h:p≠0):planeMap p≠0:=
 fun e=> h ((IsFractionRing.injective Fld[X] E) (by simpa using e))
private theorem uA8N:Ndom≠0:=fun z=> by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
noncomputable def kval (p q r:Fld[X]):E:=
 ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2
noncomputable def polarValue {D:ubN} (R:E) (scale:Fld):E:=
 planeMap (C scale)*(planeMap (D.gj 2))^2*R^4
theorem nonzero_k {D:ubN} (S:ubh D) (p q r:Fld[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):kval p q r≠0:=by
 have Mn:=uABa _ uA8N
 have sat:(planeMap Ndom)^2*kval p q r=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold kval
  field_simp
 have vol:=u4q S (planeMap p) (planeMap q) (planeMap r)
  (planeMap Ndom) (kval p q r)
  (by rw[<- map_pow,p2]) (by rw[<- map_pow,q2]) (by rw[<- map_pow,r2]) sat
 have pn:=uABa _ (mt (uhb _).mp S.hp)
 have qn:=uABa _ (mt (uhb _).mp S.ut9)
 intro e
 exact (mul_ne_zero (pow_ne_zero 2 pn) qn) (by simpa [e] using vol.symm)
theorem uAtO {D:ubN} (S:ubh D) (p q r:Fld[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  (S.Q2.natDegree:ℤ)=spatialDegree (kval p q r)+4194304-2*S.p.natDegree:=by
 have mn:=uABa _ uA8N
 have dn:=uABa _ (mt (uhb _).mp S.hp)
 have qn:=uABa _ (mt (uhb _).mp S.ut9)
 have kn:=nonzero_k S p q r p2 q2 r2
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
local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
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
 fourth:(planeMap q*planeValue S+planeMap p)^2 =
  (planeMap Ndom)^2*polarValue (D:=D) R scale
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.ubN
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
attribute [local irreducible] Ndom
private noncomputable def uAHL (u:FractionRing L[X]):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem uAkH (u:FractionRing L[X]) (A:Finset L) (h:uAHL u⊆A):
  (∑ x∈A,ord x u)=spatialDegree u:=
 ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private theorem nz (a:K[X]) (an:a≠0):planeMap a≠0:=
 fun z=> an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem mn₀:Ndom≠0:=fun z=> by
 have d:=udu
 rw[z,natDegree_zero] at d
 omega
private theorem mn:planeMap Ndom≠0:=nz _ mn₀
private theorem uDAq (t l a φ ρ k v:ℤ)
  (strict:1000*t+1360*l<334947001+1053*v) (v0:0<= v) (l0:0<= l) (aCap:a<= t)
  (φMin:v-l<=φ) (kMin:4*v-2*l<= k)
  (mass:4*v<=k+2*(a+2*ρ)+4*l) (res:a+4*ρ+4*k+2097152<=9*t-24)
  (degree:1048576+2*φ+2*ρ<= k\/1048576+2*φ+2*ρ<=2*a+4*ρ):False:=by
 rcases degree with h|h<;>linarith
theorem uCaN {D:ubN}
  (bn:D.gj 1≠0) (cap: ∀ i,D.k i<=3) (O₀:rationalOdd (udN D)≠0):
  (D.n3:ℤ)-((D.n0+D.n1:ℕ):ℤ)<= spatialDegree (rationalOdd (udN D)):=by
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
  have a0:0<= ord x a:=by dsimp only[a];rw[ucj];positivity
  have b0:0<= ord x b:=by dsimp only[b];rw[ucj];positivity
  have fdeg:ord x f=ord x a+ord x b-ord x M:=by
   rw[fEq,ord_div x (mul_ne_zero an bn') Mn',ord_mul x an bn']
  have contact (i:I) (ix:x=jK (BinaryIRSProfile.domain i)):
    ((2*D.k i-3:ℕ):ℤ)<= ord x b:=by
   dsimp only[b]
   rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
   have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i)
   change 2*D.k i-3<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at h
   omega
  have nn:0<= ucY D x:=by
   unfold ucY
   split<;>omega
  let m:=2*(uk3 D x-ucY D x)
  have h:m<=ord x f:=by
   unfold m uk3
   by_cases hx:x∈uqV D
   .rw[if_pos hx]
    obtain ⟨i,hi,ix'⟩:=Finset.mem_map.mp hx
    have hk:D.k i=3:=(Finset.mem_filter.mp hi).2
    have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
    have mo:ord x M=1:=ulo x ⟨i,ix⟩
    have u:=contact i ix
    omega
   rw[if_neg hx]
   by_cases site: ∃ i:I,x=jK (BinaryIRSProfile.domain i)
   .obtain ⟨i,ix⟩:=site
    have mo:ord x M=1:=ulo x ⟨i,ix⟩
    by_cases hi:2<= D.k i
    .have u:=contact i ix
     omega
    .have allow:ucY D x=1:=by
      unfold ucY
      apply if_pos
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
     omega
   .have mo:ord x M=0:=usX x site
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
  4*(D.n3:ℤ)-2*((D.n0+D.n1:ℕ):ℤ)<= spatialDegree (udG p q r):=by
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
  -2*((D.n0+D.n1:ℕ):ℤ)<= spatialDegree (udG p q r):=by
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
  (cap: ∀ i,D.k i<=3) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ)):False:=by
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
 have Rn:R≠0:=fun z=> nz _ D.ResY_ne_zero (by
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
 change 5242875<= D.W_F+1 at wf
 change D.ResY.natDegree<=9*D.W_F-26214375+5 at rp
 have resCap:((D.gj 2).natDegree:ℤ)+4*spatialDegree R+4*spatialDegree k+2097152<=9*t-24:=by
  unfold t
  omega
 have aB:=D.uh3 2
 change (D.gj 2).natDegree<= D.W_F+1-5242875 at aB
 have aCap:((D.gj 2).natDegree:ℤ)<= t:=by unfold t;omega
 have norm0:H/a=M^3*R^4+M^4*(0:E)^4:=by
  change (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=_
  rw[norm,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero]
 obtain ⟨γ,g4,gl⟩:=u0r S p q p2 q2 R 0 norm0
 let g:=planeMap (C γ)
 have gn:g≠0:=nz _ (C_ne_zero.mpr (fun z=> ue4.2.1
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
 have kMin:4*(D.n3:ℤ)-2*l<= spatialDegree k:=uCZ0 S p q r p2 q2 r2
 have φMin:(D.n3:ℤ)-l<= spatialDegree O:=uCaN bn cap O_ne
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
private theorem ratioLocal77 {q a i c d h y n L D K : ℤ}
    (hi : i=0\/i=1) (hc : c=0\/c=1) (a0 : 0<=a) (q0 : 2*c<=q)
    (hd : 0<=d) (he : d%2=0) (ho : a%2<=d+i+c) (ha : a<=2*q+i-2*c)
    (hh : h=3*q+i-a-d/2-3*c) (hy : y>=h+2*q-d-4*c)
    (hl : L=d+i-a%2+2*c) (hp : D=2*q-a+a%2)
    (cases : 2*q<=d+4*c \/ 2*q-a<=d/2+c \/ a<=d/2 /\ h=2*K*n) :
    0<=L /\ -3*L<=y /\ 2*h+4*q<=2*y+8*L /\
    (D<=4*L \/ (0<h /\ 2*y>=5*D-10*L /\ 3*D<=2*h+4*L /\
      2*h<=3*D+4*L /\ 2*q<=D+2*L /\ h=2*K*n)) := by
  refine ⟨by omega,by omega,by omega,?_⟩
  rcases cases with s|s|⟨s,r⟩
  . left;omega
  . left;omega
  by_cases h0:D<=4*L
  . exact Or.inl h0
  right
  refine ⟨?_,?_,?_,?_,?_,r⟩ <;> omega
private theorem ratioY77 {q h y n L D K u b : ℤ}
    (kp : 0<K) (l0 : 0<=L) (hy : 2*h+4*q<=2*y+8*L)
    (cases : D<=4*L \/ (0<h /\ 2*y>=5*D-10*L /\ 3*D<=2*h+4*L /\
      2*h<=3*D+4*L /\ 2*q<=D+2*L /\ h=2*K*n))
    (bw : -L<=K*b) (dw : n-1<=b) (yu : y=4*K*u) :
    2*h+4*q+D<=2*y+24*L+4*(K*b) := by
  rcases cases with low|⟨pos,y0,a,c,e,ord⟩
  . omega
  have np:1<=n:=by
    by_contra! hx
    have := mul_nonpos_of_nonneg_of_nonpos (show 0<=2*K by omega) (show n<=0 by omega)
    omega
  by_cases n1:n=1
  . rw [n1,mul_one] at ord
    by_cases lt:D<=8*L
    . omega
    have up:1<=u:=by
      by_contra! hu
      have := mul_nonpos_of_nonneg_of_nonpos (show 0<=4*K by omega) (show u<=0 by omega)
      omega
    have := mul_le_mul_of_nonneg_left up (show 0<=4*K by omega)
    omega
  . have nb:n<=2*b:=by omega
    have hnb:=mul_le_mul_of_nonneg_left nb kp.le
    rw [mul_assoc] at ord
    rw [show K*(2*b)=2*(K*b) by ring] at hnb
    omega
private theorem ratioD77 {h y n L D K E u b v : ℤ}
    (kp : 0<K) (ep : 0<E)
    (scale : E=2*K \/ E=K \/ 2*E=K \/ 4*E<=K)
    (l0 : 0<=L) (yn : -3*L<=y)
    (cases : D<=4*L \/ (0<h /\ 2*y>=5*D-10*L /\ 3*D<=2*h+4*L /\ 2*h<=3*D+4*L /\ h=2*K*n))
    (bw : -L<=K*b) (dw : n-1<=b) (yu : y=E*u) (du : u-u%2<=v) :
    9*D<=4*(E*v)+120*L+8*(K*b) := by
  have de:y-E<=E*v:=by
    have := mul_le_mul_of_nonneg_left (show u-1<=v by omega) ep.le
    rw [mul_sub,mul_one] at this
    omega
  have neg: -6*L<=E*v:=by
    by_cases hn:0<=u
    . have := mul_nonneg ep.le (show 0<=v by omega)
      omega
    . have :=mul_le_mul_of_nonneg_left (show 2*u<=v by omega) ep.le
      rw [show E*(2*u)=2*(E*u) by ring] at this
      omega
  rcases cases with low|⟨pos,y0,a,c,ord⟩
  . omega
  have np:1<=n:=by
    by_contra! hx
    have := mul_nonpos_of_nonneg_of_nonpos (show 0<=2*K by omega) (show n<=0 by omega)
    omega
  by_cases n1:n=1
  . rw [n1,mul_one] at ord
    by_cases low:D<=12*L
    . by_cases sn:D<=4*L
      . omega
      have hn:0<=u:=by
        by_contra! hu
        have :=mul_nonpos_of_nonneg_of_nonpos ep.le (show u<=0 by omega)
        omega
      have :=mul_nonneg ep.le (show 0<=v by omega)
      omega
    have big:5*K<2*y:=by omega
    rcases scale with r|r|r|r
    . have hh:2<=u:=by
        by_contra! hh
        have :=mul_le_mul_of_nonneg_left (show u<=1 by omega) ep.le
        omega
      have :=mul_le_mul_of_nonneg_left (show 2<=v by omega) ep.le
      omega
    . by_cases good:4<=v
      . have :=mul_le_mul_of_nonneg_left good ep.le
        omega
      have hh:3<=u:=by
        by_contra! hh
        have :=mul_le_mul_of_nonneg_left (show u<=2 by omega) ep.le
        omega
      have hv:=mul_le_mul_of_nonneg_left (show 2<=v by omega) ep.le
      have hu:=mul_le_mul_of_nonneg_left (show u<=3 by omega) ep.le
      omega
    . have hh:6<=u:=by
        by_contra! hh
        have :=mul_le_mul_of_nonneg_left (show u<=5 by omega) ep.le
        omega
      have :=mul_le_mul_of_nonneg_left (show 6<=v by omega) ep.le
      omega
    . omega
  . have :=mul_le_mul_of_nonneg_left (show 1<=b by omega) kp.le
    rcases scale with r|r|r|r <;>omega
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z=> by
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
  rw[d.determinant_sq,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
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
  (hi:0<= i) (hc:0<= c) (par:u%2=0) (raw:5*c+a%2<=u+5*i):
  4*c+2*(a%2)<=u+6*i:=by lia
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
 have val:Q*V+P≠0 /\ ord x (Q*V+P)=0:=by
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
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  (j:I) (ix:x=jK (BinaryIRSProfile.domain j)) (hj:j∈ujU D):
  let k:=ext (udG p q r)
  let u:=ext (ud5 s q r)
  let Q:=ext (planeMap q)
  let a:=ext (planeMap (D.gj 2))
  4<=ord x a+2*(ord x k+ord x u+ord x Q+4*ucY D x-6*udQ D x) /\
   (2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) \/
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
  simpa only [l,a,b,M,Q₀,map_mul,map_pow] using congrArg (fun z => ext (planeMap z)) d.q_square
 have abOrd:=congrArg (ord x) ab
 rw[ord_mul x ln (mul_ne_zero aN bN),lc,zero_add,ord_mul x aN bN,
  ord_mul x mN (pow_ne_zero 2 qN),ord_pow x qN] at abOrd
 change ord x a+ord x b=ord x M+2*ord x Q₀ at abOrd
 have cs:c₀=0\/c₀=1:=by unfold c₀ udQ; split<;>simp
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
 have poll (p:K[X]):0<=ord x (ext (planeMap p)):=by rw[ucj]; positivity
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
  rw[ij] at bad; omega
 let y:=D.y j
 let yy:=ext (planeMap (C y))
 have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
 have pY:shiftedP y=P₀+Q₀*yy:=by simp only[shiftedP,P₀,Q₀,yy,map_add,map_mul]
 have rY:shiftedR y=B₀+Q₀*yy ^ 2:=by simp only[shiftedR,B₀,Q₀,yy,map_add,map_mul,map_pow]
 obtain ⟨e₁,e₂,e₃⟩:=uuy Q₀ P₀ B₀ v yy
 have dY:M ^ 2*k=(shiftedP y) ^ 2+Q₀*shiftedR y:=by rw[pY,rY,e₂]; exact det
 have uY:M ^ 2*u=shiftedR y+Q₀*(shiftedV y) ^ 2:=by rw[vY,rY,e₃]; exact quo
 have credit:c₀=(if D.k j=3 then 1 else 0):=cr
 have c0:0 <= c₀:=by rw[credit]; split<;>omega
 have co:=uADj s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
 have co':(shiftedP y=0\/1+2*c₀<=ord x (shiftedP y))/\2*c₀<=ord x Q₀ /\
   (shiftedR y=0\/2+2*c₀<=ord x (shiftedR y)) /\
   (shiftedV y≠0 -> ord x (shiftedV y)<=0 ->
    (shiftedP y=0\/3+4*c₀<=2*ord x (shiftedP y)+ord x (shiftedV y)) /\
    1+4*c₀<=2*ord x Q₀+ord x (shiftedV y) /\
     (shiftedR y=0\/5+4*c₀<=2*ord x (shiftedR y)+ord x (shiftedV y))):=by
  rw[credit]; exact co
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
 have odd:= (uBOR d p0 bn qn p2 q2 r2 cap primitive x).2.1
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
 exact uCA9 x aN mN qN me ap (by linarith only[b1,me,abOrd]) pC m0 mC kC uC deep ad' line odd par
private theorem ratioPrimitive77 (Y₀ H W:E) (j:ℕ)
    (yn:Y₀≠0) (hn:H≠0) (hd:spatialDegree H<1048576)
    (wd:spatialDegree (W^(2^(j+1)))=1048576)
    (eq:Y₀=H+W^(2^(j+1)))
    (bd:(2:ℤ)^(j+1)*spatialDegree (rationalDerivative W)<=spatialDegree H) :
    ∃ (u:ℕ) (Z₀ F:E), Z₀≠0 /\ F≠0 /\ Y₀=Z₀^(2^u) /\
     ((2:ℤ)^u=4*(2:ℤ)^j /\ (2:ℤ)^u*spatialDegree Z₀=1048576 \/
       (((2:ℤ)^u=2*(2:ℤ)^j \/ (2:ℤ)^u=(2:ℤ)^j \/
        2*(2:ℤ)^u=(2:ℤ)^j \/ 4*(2:ℤ)^u<=(2:ℤ)^j) /\
        F=rationalDerivative Z₀ /\ (2:ℤ)^u*spatialDegree F<=spatialDegree H)) := by
  rcases u84 Y₀ (j+2) with ⟨Z₀,yz⟩|⟨u,hu,Z₀,dz,yz⟩
  . have zn:Z₀≠0:=fun z=>yn (by simp [yz,z])
    refine ⟨j+2,Z₀,Z₀,zn,zn,yz,.inl ⟨by rw[pow_add];ring,?_⟩⟩
    have wn:W^(2^(j+1))≠0:=fun z=>by rw[z] at wd;simp[spatialDegree] at wd
    have ydeg:= (usV hn wn (hd.trans_eq wd.symm)).2
    rw[<-eq,wd,yz,udA zn] at ydeg
    simpa only[Nat.cast_pow,Nat.cast_ofNat] using ydeg
  have zn:Z₀≠0:=fun z=>dz (by rw[z,umm])
  refine ⟨u,Z₀,rationalDerivative Z₀,zn,dz,yz,.inr ⟨?_,rfl,?_⟩⟩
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
  have eqh:H=(Z₀+V)^(2^u):=by
    rw[add_pow_char_pow,<-yz,vp,eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have nzv:Z₀+V≠0:=fun h=> hn (by rw[eqh,h,zero_pow (by positivity)])
  have hdg:=congrArg spatialDegree eqh
  rw[udA nzv] at hdg
  push_cast at hdg
  have small (d:rationalDerivative (Z₀+V)≠0):
      (2:ℤ)^u*spatialDegree (rationalDerivative (Z₀+V))<=spatialDegree H:=by
    have h:=mul_le_mul_of_nonneg_left (ujh _ d) (show 0<=(2:ℤ)^u by positivity)
    rw[mul_sub,mul_one] at h
    have hz:0<=(2:ℤ)^u:=by positivity
    omega
  have diff:rationalDerivative Z₀=rationalDerivative (Z₀+V)+rationalDerivative V:=by
    rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  by_cases dv:rationalDerivative V=0
  . rw[diff,dv,add_zero] at dz ⊢
    exact small dz
  have uh:u=j+1:=by
    by_contra h
    obtain ⟨r,hr⟩:=Nat.exists_eq_succ_of_ne_zero (show j+1-u≠0 by omega)
    apply dv
    unfold V
    rw[hr,pow_succ, pow_mul, uhJ]
  have vd:(2:ℤ)^u*spatialDegree (rationalDerivative V)<=spatialDegree H:=by
    simpa [V,uh] using bd
  by_cases de:rationalDerivative (Z₀+V)=0
  . rw[diff,de,zero_add]
    exact vd
  have hsum:=ukm (diff ▸ dz)
  rw[<-diff] at hsum
  rcases le_max_iff.mp hsum with h|h
  . exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (small de)
  . exact (mul_le_mul_of_nonneg_left h (by positivity)).trans vd
private theorem ratioBounds77 {t l v z Q A e B U De Dq L₀ H : ℤ}
    (z0:0<=z) (t0:240000<=t) (v0:0<=v) (a1:A<=t) (a2:2*Q-t+2<=A)
    (dq:Dq=t-Q) (dp:1<=Dq) (de:De=2*t-1048576-e) (df:5<=De)
    (eq:U=4*t+3*l-z-1048576-4*v) (small:U<15000) (small2:120*U<9*t+8*z-2097152)
    (third:6*v<=e+2*t+2*l)
    (b:B<=10*De-10*Dq-30) (loss:L₀=U-De-2*Dq) (l0:0<=L₀)
    (hd:2*H=4*Q-2*A-e) :
    H<1048576 /\ max 0 B<=H /\
    ¬(2*H+4*Q+(2*Q-A+z)<=2097152+24*L₀+max 0 B \/
      9*(2*Q-A+z)<=4*H+120*L₀+2*max 0 B) := by
  have gain:524288<=2*t+z+U:=by omega
  have bu:max 0 B<=10*De:=by omega
  refine ⟨by omega,by omega,?_⟩
  rintro (h|h) <;> omega
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem ratioMass77 {D:ubN} {s:ubh D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (Rn:d.R≠0)
  (W:E) (j:ℕ) (B:ℤ) (Wn:W≠0)
  (gen:d.R/d.T=W^(2^j)) (dW:rationalDerivative W≠0)
  (bound:8*(2:ℤ)^j*spatialDegree (rationalDerivative W)<=2*max 0 B)
  (wd:spatialDegree (d.R/d.T)=524288)
  (H₀:ℤ) (h₀:H₀=(q.natDegree:ℤ)-(D.gj 2).natDegree-spatialDegree d.T)
  (bh:max 0 B<=H₀) (hiH:H₀<1048576) :
  let loss:=spatialDegree (planeMap q)+spatialDegree (ud5 s q r)+2*(q.natDegree:ℤ)+3*((D.n0+D.n1:ℕ):ℤ)-
    (uby.denominator (D.gj 2)).natDegree-4*D.n3
  let gain:=2*(q.natDegree:ℤ)-(D.gj 2).natDegree+(uby.denominator (D.gj 2)).natDegree
  2*H₀+4*q.natDegree+gain<=2097152+24*loss+max 0 B \/
   9*gain<=4*H₀+120*loss+2*max 0 B :=by
 dsimp only
 let a:=planeMap (D.gj 2)
 let Q:=planeMap q
 let k:=udG p q r
 let u:=ud5 s q r
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let lead:=((D.gj 2).map jK).roots.toFinset
 let F:=rationalDerivative W
 have aN:a≠0:=nz _ D.ucc
 have Qn:Q≠0:=nz _ qn
 have kn:k≠0:=ukF s p q r p2 q2 r2
 have un:u≠0:=ukT s p0 q r q2 r2
 have oe {f:E} (h:f≠0):ext f≠0:=(_root_.map_ne_zero ext).mpr h
 have gammaN:d.gamma≠0:=by
  intro e
  have h:=d.gamma4
  rw[e,zero_pow (by decide)] at h
  exact ue4.2.1 h.symm
 have gam:planeMap (C d.gamma)≠0:=nz _ (C_ne_zero.mpr gammaN)
 have pn:d.polar≠0:=by rw[d.polar_eq];exact mul_ne_zero aN (pow_ne_zero _ (mul_ne_zero gam Rn))
 have ke:k=d.determinant^2:=by
  unfold k udG
  rw[d.determinant_sq,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have detn:d.determinant≠0:=fun e=>kn (by rw[ke,e,zero_pow (by decide)])
 have ue:u=Q*d.T^2:=by
  unfold u ud5
  rw[add_comm,d.centre]
  change (Q*(planeMap Ndom)^2*d.T^2)/(planeMap Ndom)^2=_
  rw[show Q*(planeMap Ndom)^2*d.T^2=Q*d.T^2*(planeMap Ndom)^2 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 Mn)]
 have pe:d.polar=d.determinant+Q*d.T:=by
  rw[d.uAc5,add_comm (Q*d.T) d.polar,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 let γ:=planeMap (C d.gamma)
 let J:=a*γ^2
 let H:=Q/(J*d.T)
 let Y₀:=d.determinant/(J*d.T^2)
 have jn:J≠0:=mul_ne_zero aN (pow_ne_zero _ gam)
 have hn:H≠0:=div_ne_zero Qn (mul_ne_zero jn d.T_ne)
 have yn:Y₀≠0:=div_ne_zero detn (mul_ne_zero jn (pow_ne_zero _ d.T_ne))
 have heq:spatialDegree H=H₀:=by
  unfold H J γ a Q
  rw[ufz Qn (mul_ne_zero jn d.T_ne),uc8 jn d.T_ne,
     uc8 aN (pow_ne_zero _ gam),udA gam,spatialDegree_algebraMap,
     spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,h₀]
  push_cast
  ring
 have yeq:Y₀=H+W^(2^(j+1)):=by
  rw[pow_succ,pow_mul,<-gen]
  have pp:d.polar=J*d.R^2:=by rw[d.polar_eq,mul_pow];unfold J γ a;ring
  unfold Y₀ H
  rw[d.uAc5,pp]
  field_simp
  <;>ring
 have weq:spatialDegree (W^(2^(j+1)))=1048576:=by
  rw[pow_succ,pow_mul,<-gen,udA (div_ne_zero Rn d.T_ne),wd]
  norm_num
 obtain ⟨u₀,Z₀,F₀,zn,fn,yz,mode⟩:=ratioPrimitive77 Y₀ H W j yn hn (by rw[heq];exact hiH) weq yeq
   (by rw[heq,pow_succ'];linarith only[bound,bh,le_max_left (0:ℤ) B])
 let set₀:=((support (ext Q) ∪ support (ext u)) ∪
   (support (ext a) ∪ support (ext F))) ∪ (lead ∪ uil D)
 let set:=set₀ ∪ (support (ext H) ∪ (support (ext Z₀) ∪ support (ext F₀)))
 have sub:set₀⊆set:=Finset.subset_union_left
 let η (x:L):ℤ:=ord x (ext H)
 let rr (x:L):ℤ:=ord x (ext Z₀)
 let dv (x:L):ℤ:=ord x (ext F₀)
 let qa (x:L):ℤ:=ord x (ext Q)
 let aa (x:L):ℤ:=ord x (ext a)
 let odd (x:L):ℤ:=aa x%2
 let slack (x:L):ℤ:=ord x (ext u)+3*qa x+3*ucY D x-4*udQ D x-odd x
 let rt (x:L):ℤ:=ord x (ext W)
 let dt (x:L):ℤ:=ord x (ext F)
 have df:rationalDerivative (ext W)=ext F:=uh8 jK W
 have facts (x:L):
    ((2:ℤ)^u₀=4*(2:ℤ)^j ->
     2*η x+4*qa x+(2*qa x-aa x+odd x)<=2*((2:ℤ)^u₀*rr x)+24*slack x+4*((2:ℤ)^j*dt x)) /\
    ((((2:ℤ)^u₀=2*(2:ℤ)^j \/ (2:ℤ)^u₀=(2:ℤ)^j \/ 2*(2:ℤ)^u₀=(2:ℤ)^j \/ 4*(2:ℤ)^u₀<=(2:ℤ)^j)) ->
     F₀=rationalDerivative Z₀ ->
     9*(2*qa x-aa x+odd x)<=4*((2:ℤ)^u₀*dv x)+120*slack x+8*((2:ℤ)^j*dt x)):=by
  clear mode bh hiH bound
  have row:=uBORSquare d p0 bn qn p2 q2 r2 cap primitive x
  change (6*udQ D x<=ord x (ext k)+ord x (ext u)+qa x+4*ucY D x /\
   5*udQ D x+odd x<=ord x (ext k)+ord x (ext u)+qa x+5*ucY D x /\
   6*udQ D x<=ord x (ext u)+3*qa x+2*ucY D x /\
   5*udQ D x+odd x<=ord x (ext u)+3*qa x+3*ucY D x) /\
   (let delta:=ord x (ext u)+3*qa x+2*ucY D x-6*udQ D x
    4*udQ D x-2*ucY D x<=ord x (ext k) /\ 2*udQ D x<=qa x /\ aa x<=2*qa x+ucY D x-2*udQ D x /\
    (2*qa x<=delta+4*udQ D x \/ 2*qa x-aa x<=delta/2+udQ D x \/ aa x<=delta/2)) at row
  let i:=ucY D x
  let c:=udQ D x
  let delta:=ord x (ext u)+3*qa x+2*i-6*c
  let tv:=ord x (ext d.T)
  let rv:=ord x (ext d.R)
  let kv:=ord x (ext d.determinant)
  let pv:=ord x (ext d.polar)
  have hkv:ord x (ext k)=2*kv:=by rw[ke,map_pow,ord_pow x (oe detn)];rfl
  have htv:ord x (ext u)=qa x+2*tv:=by
   rw[ue,map_mul,map_pow,ord_mul x (oe Qn) (pow_ne_zero _ (oe d.T_ne)),ord_pow x (oe d.T_ne)]
   rfl
  have hpv:pv=aa x+2*rv:=by
   unfold pv
   rw[d.polar_eq,map_mul,map_pow,map_mul,ord_mul x (oe aN) (pow_ne_zero _ (mul_ne_zero (oe gam) (oe Rn))),
    ord_pow x (mul_ne_zero (oe gam) (oe Rn)),ord_mul x (oe gam) (oe Rn),uiZ]
   simp only[zero_add]
   rfl
  have tp:min kv (qa x+tv)<=pv:=by
   have h:ext d.polar=ext d.determinant+ext Q*ext d.T:=by rw[pe,map_add,map_mul]
   have tri:=ulG x (oe detn) (mul_ne_zero (oe Qn) (oe d.T_ne)) (h ▸ oe pn)
   rw[ord_mul x (oe Qn) (oe d.T_ne),<-h] at tri
   exact tri
  have wr:rv-tv=(2:ℤ)^j*rt x:=by
   have eq:=congrArg (ord x ∘ ext) gen
   dsimp only[Function.comp_apply] at eq
   rw[map_div₀,map_pow,ord_div x (oe Rn) (oe d.T_ne),ord_pow x (oe Wn),Nat.cast_pow,Nat.cast_ofNat] at eq
   exact eq
  have i01:i=0\/i=1:=by unfold i ucY;split<;>omega
  have c01:c=0\/c=1:=by unfold c udQ;split<;>omega
  have q0:0<=qa x:=by unfold qa Q;rw[ucj];positivity
  have a0:0<=aa x:=by unfold aa a;rw[ucj];positivity
  have even:delta % 2=0:=by
   have delEq:delta=2*(2*qa x+tv+i-3*c):=by unfold delta;linarith only[htv]
   rw[delEq,Int.mul_emod_right]
  have kl:2*c-i<=kv:=by have h:=row.2.1;clear * - h hkv;omega
  have oddb:odd x<=delta+i+c:=by have h:=row.1.2.2.2;clear * - h;unfold delta;omega
  have d0:0<=delta:=by have h:=row.1.2.2.1;clear * - h;unfold delta;omega
  have O:=ugV x (oe Wn) (df.symm ▸ oe dW)
  rw[df] at O
  have cases:2*qa x<=delta+4*c \/ 2*qa x-aa x<=delta/2+c \/
      aa x<=delta/2/\2*(rv-tv)=3*qa x+i-3*c-aa x-delta/2:=by
   have ds:=row.2.2.2.2
   change 2*qa x<=delta+4*c \/ 2*qa x-aa x<=delta/2+c \/ aa x<=delta/2 at ds
   rcases ds with h|h|h
   .exact Or.inl h
   .exact Or.inr (Or.inl h)
   by_cases hsmall:2*qa x<=delta+4*c
   .exact Or.inl hsmall
   right; right
   have large:qa x+tv<kv:=by clear * - hsmall htv kl c01;unfold delta at hsmall;omega
   have dp:pv=qa x+tv:=by
    have e:ext d.polar=ext d.determinant+ext Q*ext d.T:=by rw[pe,map_add,map_mul]
    have ordT:=ord_mul x (oe Qn) (oe d.T_ne)
    unfold pv
    rw[e,add_comm]
    exact (uiJ x (mul_ne_zero (oe Qn) (oe d.T_ne)) (oe detn) (by simpa only[ordT] using large)).2.trans ordT
   exact ⟨h,by clear * - dp hpv htv;unfold delta;omega⟩
  have form:slack x=delta+i-odd x+2*c:=by unfold slack delta i c;ring
  have kp:0<(2:ℤ)^j:=by positivity
  have hpole:2*max 0 (-(rv-tv))<=slack x:=by
   change 2*max 0 (-(rv-tv))<=ord x (ext u)+3*qa x+3*i-4*c-aa x%2
   have hi:2*c<=qa x:=row.2.2.1
   have ha:aa x<=2*qa x+i-2*c:=row.2.2.2.1
   have hz:6*c<=ord x (ext u)+3*qa x+2*i:=row.1.2.2.1
   have ho:aa x%2<=ord x (ext u)+3*qa x+3*i-5*c:=by
    have r:=row.1.2.2.2
    change 5*c+aa x%2<=ord x (ext u)+3*qa x+3*i at r
    clear * - r
    omega
   exact squareRatioPole a0 i01 c01 hi ha kl htv hpv tp hz (Eq.refl (rv-tv)) ho
  have pole:2*(2:ℤ)^j*max 0 (-rt x)<=slack x:=by
   rw[wr] at hpole
   by_cases hpos:0<=rt x
   .rw[max_eq_left (by clear * - hpos;omega),mul_zero]
    exact le_trans (by positivity) hpole
   .have hm:0<=-((2:ℤ)^j*rt x):=by exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by clear * - hpos;omega))
    rw[max_eq_right hm,neg_mul_eq_mul_neg,<-mul_assoc] at hpole
    rw[max_eq_right (by clear * - hpos;omega)]
    exact hpole
  have wder:rt x-rt x%2<=dt x:=O
  have debt: -slack x<=(2:ℤ)^j*dt x:=by
    have tt: -2*max 0 (-rt x)<=dt x:=by clear * - wder; omega
    have mm:=mul_le_mul_of_nonneg_left tt kp.le
    rw[show (2:ℤ)^j*(-2*max 0 (-rt x))= -(2*2^j*max 0 (-rt x)) by ring] at mm
    clear * - mm pole
    omega
  have ja:ord x (ext J)=aa x:=by
    unfold J γ
    rw[map_mul,map_pow,ord_mul x (oe aN) (pow_ne_zero _ (oe gam)),ord_pow x (oe gam),uiZ,mul_zero,add_zero]
  have hs:η x=qa x-aa x-tv:=by
    unfold η H
    rw[map_div₀,ord_div x (oe Qn) (oe (mul_ne_zero jn d.T_ne)),
      map_mul,ord_mul x (oe jn) (oe d.T_ne),ja]
    unfold qa tv
    ring
  have ys:(2:ℤ)^u₀*rr x=kv-aa x-2*tv:=by
    have e:=congrArg (ord x ∘ ext) yz
    dsimp only[Function.comp_apply,Y₀] at e
    rw[map_div₀,ord_div x (oe detn) (oe (mul_ne_zero jn (pow_ne_zero _ d.T_ne))),
      map_mul,map_pow,ord_mul x (oe jn) (pow_ne_zero _ (oe d.T_ne)),ord_pow x (oe d.T_ne),ja,
      map_pow,ord_pow x (oe zn),Nat.cast_pow,Nat.cast_ofNat] at e
    change kv-(aa x+2*tv)=(2:ℤ)^u₀*rr x at e
    linarith only[e]
  have ηeq:η x=3*qa x+i-aa x-delta/2-3*c:=by
    clear * - hs htv
    unfold delta
    omega
  have ylo:(2:ℤ)^u₀*rr x>=η x+2*qa x-delta-4*c:=by
    have add:=row.1.1
    change 6*c<=ord x (ext k)+ord x (ext u)+qa x+4*i at add
    clear * - add hkv htv ys hs c01
    unfold delta
    omega
  have ratio : 2*qa x<=delta+4*c \/ 2*qa x-aa x<=delta/2+c \/
      aa x<=delta/2 /\ η x=2*(2:ℤ)^j*rt x:=by
    rcases cases with g|g|⟨a0,r⟩
    . exact .inl g
    . exact .inr (.inl g)
    right;right
    refine ⟨a0,?_⟩
    rw[mul_assoc,<-wr,r];linarith only[ηeq]
  obtain ⟨l0,low,sub,rest⟩:=ratioLocal77 i01 c01 a0 row.2.2.1 d0 even oddb row.2.2.2.1
     ηeq ylo form (show 2*qa x-aa x+odd x=2*qa x-aa x+aa x%2 by rfl) ratio
  constructor
  . intro eu
    exact ratioY77 (u:=rr x) kp l0 sub rest debt (by clear * - wder; omega) (by rw[eu])
  . intro scale fde
    have dfZ:rationalDerivative (ext Z₀)=ext F₀:=by rw[fde,uh8]
    have oo:=ugV x (oe zn) (dfZ.symm ▸ oe fn)
    rw[dfZ] at oo
    exact ratioD77 (u:=rr x) kp (show 0<(2:ℤ)^u₀ by positivity) scale l0 low
      (rest.imp_right fun r=>⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.2⟩)
      debt (by clear * - wder; omega) rfl oo
 have qs:∑ x∈set,qa x=spatialDegree Q:=ujZ Q Qn _ (by
   apply Finset.Subset.trans _ sub
   unfold set₀
   exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have us:∑ x∈set,ord x (ext u)=spatialDegree u:=ujZ u un _ (by
   apply Finset.Subset.trans _ sub
   unfold set₀
   exact Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have ax:∑ x∈set,aa x=spatialDegree a:=ujZ a aN _ (by
   apply Finset.Subset.trans _ sub
   unfold set₀
   exact Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have fs:∑ x∈set,dt x=spatialDegree F:=ujZ F dW _ (by
   apply Finset.Subset.trans _ sub
   unfold set₀
   exact Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have js:=uo9 D cap set ((Finset.subset_union_right.trans Finset.subset_union_right).trans sub)
 have slots:=umP D set
 have osum:∑ x∈set,odd x=z:=by
  have e:=unq jK (D.gj 2) D.ucc set
   ((Finset.subset_union_left.trans Finset.subset_union_right).trans sub)
  unfold z
  rw[e,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,aa,a]
  rw[ucj];clear * - x;omega
 have ss:∑ x∈set,slack x<=
    spatialDegree Q+spatialDegree u+2*(q.natDegree:ℤ)+3*l-z-4*D.n3:=by
  unfold slack
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,qs,us,js,osum]
  change (∑ x∈set,ucY D x)<=l at slots
  have qd:spatialDegree Q=(q.natDegree:ℤ):=spatialDegree_algebraMap _
  linarith only [slots,qd]
 have hs:∑ x∈set,η x=H₀:=(ujZ H hn _ (Finset.subset_union_left.trans Finset.subset_union_right)).trans heq
 have zs:∑ x∈set,rr x=spatialDegree Z₀:=ujZ Z₀ zn _
   (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 have ds:∑ x∈set,dv x=spatialDegree F₀:=ujZ F₀ fn _
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 have qdeg:spatialDegree Q=(q.natDegree:ℤ):=spatialDegree_algebraMap _
 have adeg:spatialDegree a=((D.gj 2).natDegree:ℤ):=spatialDegree_algebraMap _
 rw[qdeg] at qs
 rw[adeg] at ax
 rcases mode with ⟨eu,hh⟩|⟨scale,fd,hh⟩
 . left
   have tot:=Finset.sum_le_sum (s:=set) (fun x _=>(facts x).1 eu)
   simp only[mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,hs,qs,ax,zs,osum,fs] at tot
   unfold F at tot
   linarith only[ss,tot,hh,bound]
 . right
   have tot:=Finset.sum_le_sum (s:=set) (fun x _=>(facts x).2 scale fd)
   simp only[mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,qs,ax,ds,osum,fs] at tot
   unfold F at tot
   rw[heq] at hh
   linarith only[ss,tot,hh,bound]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem nativeSquareRatioGate {D:ubN} {s:ubh D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  let t:=(D.W_F:ℤ)-5242874
  let l:ℤ:=(D.n0+D.n1:ℕ)
  let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
  let e:=spatialDegree (planeMap q)+spatialDegree (ud5 s q r)
  let ε:=max 0 (spatialDegree (planeValue s)-wY)
  (q.natDegree:ℤ)<=t-1 ->
  2*(q.natDegree:ℤ)-t+2<=(D.gj 2).natDegree ->
  6*(D.n3:ℤ)<=e+2*t+2*l ->
  5*(D.n3:ℤ)+z<=e+2*(q.natDegree:ℤ)+3*l ->
  2*e+ε<=2*(q.natDegree:ℤ)+2*t-2097159 ->
  240000<=t -> 15000<=4*t+3*l-z-1048576-4*D.n3 \/ 123731968<=471*t+360*l-128*z-480*D.n3:=by
 dsimp only
 intro qcap acap third odd capε ht
 let t:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let e:=spatialDegree (planeMap q)+spatialDegree (ud5 s q r)
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let Q:ℤ:=q.natDegree
 let A:ℤ:=(D.gj 2).natDegree
 let v:ℤ:=D.n3
 let U:=4*t+3*l-z-1048576-4*v
 let loadTotal:=e+2*Q+3*l-z-4*v
 let Dq:=t-Q
 let De:=2*t-1048576-e
 let B:=t-A-4+4*ε-4*Dq+2*De
 change Q<=t-1 at qcap
 change 2*Q-t+2<=A at acap
 change 6*v<=e+2*t+2*l at third
 change 5*v+z<=e+2*Q+3*l at odd
 change 2*e+ε<=2*Q+2*t-2097159 at capε
 change 240000<=t at ht
 change 15000<=U \/ 123731968<=471*t+360*l-128*z-480*v
 by_contra! hsm
 obtain ⟨small,small2_raw⟩:=hsm
 have small2:120*U<9*t+8*z-2097152:=by unfold U;omega
 have dpos:1<=Dq:=by unfold Dq;omega
 have ep:0<=ε:=le_max_left _ _
 have dge:5<=De:=by unfold De Dq at *;omega
 have Bbd:B<=10*De-10*Dq-30:=by unfold B De Dq;omega
 have hL:loadTotal=U-De-2*Dq:=by unfold loadTotal U De Dq;ring
 have L0:0<=loadTotal:=by unfold loadTotal;omega
 have Bsmall:B<2097152:=by omega
 let M:=planeMap Ndom
 let H:=(D.f1.map planeMap).eval (planeValue s)
 let a:=planeMap (D.gj 2)
 let w:=d.R/d.T
 have aN:a≠0:=nz _ D.ucc
 have mn:M≠0:=Mn
 have md:rationalDerivative M=planeMap (C (Ndom.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have mDn:rationalDerivative M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr ue4.2.1)
 have mU:ord (0:K) (rationalDerivative M)=0:=by rw[md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have hn:H≠0:=(u4a (0:K) aN mn d.T_ne mDn mU d.normal).1
 have h:=uA9p s hn
 change spatialDegree H<=t+4194300+4*ε at h
 let resid:=w^4+M
 have he:H = (a*M^3*d.T^4)*resid:=by
  have eq:= (div_eq_iff aN).mp d.normal
  change H=((M^3*d.R^4+M^4*d.T^4)*a) at eq
  unfold resid w
  rw[eq,div_pow]
  have tt:d.T^4≠0:=pow_ne_zero _ d.T_ne
  rw[show a*M^3*d.T^4*(d.R^4/d.T^4+M)=a*M^3*(d.R^4 + M*d.T^4) by
   rw[mul_add]
   have hr:d.T^4*(d.R^4/d.T^4)=d.R^4:=by rw[mul_comm,div_mul_cancel₀ _ tt]
   rw[mul_assoc (a*M^3),hr]
   ring]
  ring
 have xn:resid≠0:=fun ez=>hn (by rw[he,ez,mul_zero])
 have Xdeg:spatialDegree resid<=B:=by
  have eq:=congrArg spatialDegree he
  rw[uc8 (mul_ne_zero (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ d.T_ne)) xn,
    uc8 (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ d.T_ne),
    uc8 aN (pow_ne_zero _ mn),udA mn,udA d.T_ne] at eq
  have mdg:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
  have adg:spatialDegree a=A:=spatialDegree_algebraMap _
  rw[mdg,adg] at eq
  have un:ud5 s q r≠0:=ukT s p0 q r q2 r2
  have Qn:planeMap q≠0:=nz _ qn
  have ue:ud5 s q r=planeMap q*d.T^2:=by
   unfold ud5
   rw[add_comm,d.centre]
   change (planeMap q*M^2*d.T^2)/M^2=_
   rw[show planeMap q*M^2*d.T^2=planeMap q*d.T^2*M^2 by ring,
     mul_div_cancel_right₀ _ (pow_ne_zero 2 mn)]
  have ed:e=2*Q+2*spatialDegree d.T:=by
   unfold e
   rw[ue,uc8 Qn (pow_ne_zero _ d.T_ne),udA d.T_ne,spatialDegree_algebraMap]
   unfold Q
   ring
  clear * - eq h ed
  unfold B De Dq
  push_cast at eq ed
  omega
 have wd:spatialDegree w=524288:=by
  have mdg:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
  have wn:w≠0:=by
   intro z
   have XX:resid=M:=by unfold resid;rw[z,zero_pow (by decide),zero_add]
   rw[XX,mdg] at Xdeg
   omega
  by_contra! e
  have neq:spatialDegree (w^4)≠spatialDegree M:=by rw[udA wn,mdg];push_cast;omega
  rcases lt_or_gt_of_ne neq with hlt|hlt
  .unfold resid at Xdeg
   rw[(usV (pow_ne_zero _ wn) mn hlt).2,mdg] at Xdeg
   omega
  .unfold resid at Xdeg
   rw[add_comm,(usV mn (pow_ne_zero _ wn) hlt).2] at Xdeg
   omega
 have wn:w≠0:=by
  intro zz
  rw[zz] at wd
  have zz0:spatialDegree (0:E)=0:=by simp[spatialDegree]
  omega
 have Rn:d.R≠0:=fun zz=>wn (by unfold w;rw[zz,zero_div])
 obtain ⟨j,jl,W,dW,eq⟩:=squareRatioRoot w wn wd
 have Wn:W≠0:=fun zz=>dW (by rw[zz,umm])
 have Xeq:resid=W^(2^(j+2))+M:=by unfold resid;rw[eq,<-pow_mul,pow_add];rfl
 have deriv:=(squareRatioInfinity W j B dW (Xeq ▸ xn) (Xeq ▸ Xdeg)).1
 have ac:A<=t:=by
  have h:=D.uh3 2
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at h
  unfold A t;omega
 let H₀:=Q-A-spatialDegree d.T
 have hd:2*H₀=4*Q-2*A-e:=by
  have un:ud5 s q r≠0:=ukT s p0 q r q2 r2
  have Qn:planeMap q≠0:=nz _ qn
  have ue:ud5 s q r=planeMap q*d.T^2:=by
   unfold ud5
   rw[add_comm,d.centre]
   change (planeMap q*M^2*d.T^2)/M^2=_
   rw[show planeMap q*M^2*d.T^2=planeMap q*d.T^2*M^2 by ring,
     mul_div_cancel_right₀ _ (pow_ne_zero 2 mn)]
  unfold H₀ e Q
  rw[ue,uc8 Qn (pow_ne_zero _ d.T_ne),udA d.T_ne,spatialDegree_algebraMap]
  push_cast
  ring
 obtain ⟨hhi,bh,bad⟩:=ratioBounds77 (show 0<=z by unfold z;positivity)
   ht (show 0<=v by unfold v;positivity) ac acap (show Dq=t-Q by rfl) dpos
   (show De=2*t-1048576-e by rfl) dge (show U=4*t+3*l-z-1048576-4*v by rfl)
   small small2 third Bbd hL L0 hd
 apply bad
 exact ratioMass77 d p0 bn qn p2 q2 r2 cap primitive Rn W j B Wn eq dW deriv wd H₀ rfl bh hhi
structure SquareRows (t n m v z exc:ℤ) where
  k : ℤ
  e : ℤ
  width : t+2*(n+m)<531402
  first : 6*v<=k+e+4*(n+m)
  pair : 4*v+2*z<=k+e+6*(n+m)
  second : 5*v+z<=k+e+5*(n+m)
  upper : k+e<=4*t-1047000
  third : 6*v<=e+2*t+2*(n+m)
  odd : 5*v+z<=e+2*t+3*(n+m)
  noCross : 1000000*t+2436490*n+1218181*m-1087331*v-67688*z<299369000000
  noLead : 1000000*t+2490636*n+1245221*m-1108016*v-63613*z<301897000000
  noLow : 1000000*t+2157363*n+1078506*m-1072975*v-131578*z<280163000000
  ef : 1000000*t+1978040*n+988800*m-987960*v-163660*z<274041000000
  strong : 4*exc<=t+2*(k+e+4*(n+m)-6*v)
  kcap : k+5<=2*t
  kl : -2*(n+m)<=k
  rdom : e<=2*t-1048576
  gate : (t < 240000) \/ (15000 <= 4*t+3*(n+m)-z-1048576-4*v) \/ (123731968 <= 471*t+360*(n+m)-128*z-480*v)
def BetaObjective (D:ubN):Prop:=
  Nonempty (SquareRows ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (uby.denominator (D.gj 2)).natDegree (ujU D).card) /\ D.gj 1≠0 /\
   ∀ j∈ujU D, 2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) \/
      2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)
private theorem upper {D:ubN} (S:ubh D)
  (q r:K[X]) (qn:q≠0) (un:ud5 S q r≠0)
  (capr:2*(r.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)<=2*((D.W_F:ℤ)-5242874)+6291449)
  (capq:(q.natDegree:ℤ)<=(D.W_F:ℤ)-5242874-1)
  (epcap:max 0 (spatialDegree (planeValue S)-wY)<=1050140)
  (k l:ℤ) (kl: -2*l<= k)
  (kcap:k+max 0 (spatialDegree (planeValue S)-wY)+5<=2*((D.W_F:ℤ)-5242874)):
  k+spatialDegree (planeMap q*ud5 S q r)<=4*((D.W_F:ℤ)-5242874)-1047000 /\
  (k+spatialDegree (planeMap q*ud5 S q r)<=6*((D.W_F:ℤ)-5242874)+2*l-2097152 \/
   (spatialDegree (planeMap q*ud5 S q r)<=2*((D.W_F:ℤ)-5242874)-1048576 /\
   2*spatialDegree (planeMap q*ud5 S q r)+max 0 (spatialDegree (planeValue S)-wY)<=
    2*(q.natDegree:ℤ)+2*((D.W_F:ℤ)-5242874)-2097159)):=by
 let v:=planeValue S
 let p:=planeMap r+planeMap q*v^2
 have pn:p≠0:=fun z=> un (by change p/(planeMap Ndom)^2=0;rw[z,zero_div])
 have de:spatialDegree (planeMap q*ud5 S q r)=
   (q.natDegree:ℤ)+spatialDegree p-4194304:=by
  rw[uc8 (nz _ qn) un,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
  rw[ufz pn (pow_ne_zero _ Mn),udA Mn,spatialDegree_algebraMap,udu]
  norm_num
  ring
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 have hp:spatialDegree p<= r.natDegree \/
   spatialDegree p<= q.natDegree+2*spatialDegree v:=by
  by_cases vn:v=0
  .left
   unfold p
   rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
  .have h:=ukm pn
   change spatialDegree p<= max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
   rw[spatialDegree_algebraMap,uc8 (nz _ qn) (pow_ne_zero _ vn),
    spatialDegree_algebraMap,udA vn] at h
   exact le_max_iff.mp h
 rcases hp with first|second
 .have ep:=le_max_left (0:ℤ) (spatialDegree (planeValue S)-wY)
  refine ⟨?_,Or.inr ⟨?_,?_⟩⟩<;>linarith only[kcap,first,capr,capq,nn,ep]
 .have ep:=le_max_right (0:ℤ) (spatialDegree v-wY)
  change k+max 0 (spatialDegree v-wY)+5<=2*((D.W_F:ℤ)-5242874) at kcap
  change max 0 (spatialDegree v-wY)<=1050140 at epcap
  refine ⟨?_,Or.inl ?_⟩<;>linarith only[second,capq,kcap,ep,epcap,nn,kl]
theorem uCbi {D:ubN} {s:ubh D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cap: ∀ i,D.k i<=3)
  (zcap:(uby.denominator (D.gj 2)).natDegree<=D.W_F+1-5242875)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402):
  D.W_F<=5671510 ->
  1000000*((D.W_F:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-
    163660*((uby.denominator (D.gj 2)).natDegree:ℤ)<274041000000 ->
  ujH D\/BetaObjective D:=by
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
 have extra (x:L): (if x∈exset then (4:ℤ) else 0) <=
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
 rw[<- Finset.sum_filter,show set.filter (fun x=> x∈exset)=exset from
   Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr es),Finset.sum_const,
   nsmul_eq_mul,show exset.card=(ujU D).card from Finset.card_map _] at mass
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,ax,ks,us,qs,three] at mass
 have enough (j:I) (hj:j∈ujU D):
    2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) \/
    2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j):=
  (uAuX d p0 bn qn p2 q2 r2 cap primitive _ j rfl hj).2
 have joint:=Finset.sum_le_sum (s:=set) (fun x _=>pair x)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ks,us,qs,three,osum] at joint
 have h:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).1)
 have h₂:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.1)
 have h₃:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2.1)
 have h₄:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2.2)
 change (∑ x∈set,6*udQ D x) <=
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*ucY D x) at h
 change (∑ x∈set,(5*udQ D x+odd x)) <=
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+5*ucY D x) at h₂
 change (∑ x∈set,6*udQ D x) <=
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+2*ucY D x) at h₃
 change (∑ x∈set,(5*udQ D x+odd x)) <=
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+3*ucY D x) at h₄
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ks,us,qs,three,osum] at h h₂ h₃ h₄
 let t:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 have w:(wY:ℤ)=1048575:=by decide
 have kc:spatialDegree k+ε+5<=2*t:=by
  have hk:=u4z s kn p2 q2 r2
  change spatialDegree k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at hk
  unfold t;linarith only[hk]
 have ep:ε<=1050140:=by
  have hk: -2*((D.n0+D.n1:ℕ):ℤ)<= spatialDegree k:=uA9h s p q r p2 q2 r2
  change D.W_F+1-5242875+2*(D.n0+D.n1)<531402 at width
  unfold t at kc
  clear * - kc hk width wt;omega
 have qc:(q.natDegree:ℤ)<= t-1:=by
  have hq:=uCam bn qn d.q_square
  have ha:=D.uh3 2
  have hb:=D.uh3 1
  have lo:=D.hWF_lo
  change 5242875<= D.W_F+1 at lo
  change (D.gj 2).natDegree<= D.W_F+1-5242875 at ha
  change (D.gj 1).natDegree<= D.W_F+1-3145725 at hb
  unfold t;clear * - hq ha hb lo;omega
 have rc:2*(r.natDegree:ℤ)+ε<=2*t+6291449:=by
  by_cases rn:r=0
  . rw[rn,natDegree_zero,Nat.cast_zero]
    have lo:=D.hWF_lo
    change 5242875<=D.W_F+1 at lo
    unfold t;omega
  . have rr:=u2V s 1 0 r rn r2
    change 2*(r.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at rr
    unfold t;omega
 have hi:=upper s q r qn un rc qc ep
  (spatialDegree k) l (uA9h s p q r p2 q2 r2) kc
 have hu:spatialDegree k+(spatialDegree Q+spatialDegree u)<=4*t-1047000:=by
  rw[uc8 (nz _ qn) un] at hi;exact hi.1
 change (∑ x∈set,ucY D x)<= l at slots
 rw[uc8 (nz _ qn) un] at hi
 have ql:spatialDegree Q<=t:=by unfold Q;rw[spatialDegree_algebraMap];omega
 have hz:z<=t:=by
  have lo:=D.hWF_lo
  change 5242875<=D.W_F+1 at lo
  unfold z t;clear * - zcap lo;omega
 by_cases matchCross:299369*1000000<=1000000*t+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*z
 .exact Or.inl (Or.inl matchCross)
 by_cases matchLead:301897*1000000<=1000000*t+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-1108016*(D.n3:ℤ)-63613*z
 .exact Or.inl (Or.inr (Or.inl matchLead))
 by_cases matchLow:280163*1000000<=1000000*t+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-1072975*(D.n3:ℤ)-131578*z
 . left
   right;right;left
   exact le_trans matchLow (le_add_of_nonneg_right (by positivity))
 right
 have leadcap:spatialDegree a<=t:=by
  have ha:=D.uh3 2
  have lo:=D.hWF_lo
  change 5242875<= D.W_F+1 at lo
  change (D.gj 2).natDegree<= D.W_F+1-5242875 at ha
  unfold a t;rw[spatialDegree_algebraMap];omega
 have strong:4*((ujU D).card:ℤ)<=t+2*(spatialDegree k+
     (spatialDegree Q+spatialDegree u)+4*l-6*D.n3):=by
  linarith only [mass,leadcap,slots]
 have first:6*(D.n3:ℤ)<=spatialDegree k+(spatialDegree Q+spatialDegree u)+4*l:=by
  linarith only[h,slots]
 have both:4*(D.n3:ℤ)+2*z<=spatialDegree k+(spatialDegree Q+spatialDegree u)+6*l:=by
  linarith only[joint,slots]
 have second:5*(D.n3:ℤ)+z<=spatialDegree k+(spatialDegree Q+spatialDegree u)+5*l:=by
  linarith only[h₂,slots]
 have third:6*(D.n3:ℤ)<=spatialDegree Q+spatialDegree u+2*t+2*l:=by
  linarith only[h₃,slots,ql]
 have odd:5*(D.n3:ℤ)+z<=spatialDegree Q+spatialDegree u+2*(q.natDegree:ℤ)+3*l:=by
  have qd:spatialDegree Q=(q.natDegree:ℤ):=spatialDegree_algebraMap _
  linarith only[h₄,slots,qd]
 have oddT:5*(D.n3:ℤ)+z<=spatialDegree Q+spatialDegree u+2*t+3*l:=by
  linarith only[odd,qc]
 have wd:t+2*l<531402:=by unfold t l;norm_num[wY] at width;omega
 have kl: -2*l<=spatialDegree k:=uA9h s p q r p2 q2 r2
 have kk:spatialDegree k+5<=2*t:=by
  have base:0<=ε:=le_max_left _ _
  linarith only[kc,base]
 rcases hi.2 with left|⟨rdom,tightR⟩
 . exfalso
   change spatialDegree k+(spatialDegree Q+spatialDegree u)<=6*t+2*l-2097152 at left
   change 1000000*t+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*z<274041000000 at noEF
   have ln:l=(D.n0:ℤ)+(D.n1:ℤ):=Nat.cast_add _ _
   have nn:0<=(D.n0:ℤ):=Int.natCast_nonneg _
   linarith only[left,wd,first,second,lt_of_not_ge matchCross,noEF,nn,ln]
 have ac:2*(q.natDegree:ℤ)-t+2<=(D.gj 2).natDegree:=by
  have hq:=uCam bn qn d.q_square
  have hb:=D.uh3 1
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at hb
  have lo:=D.hWF_lo
  change 5242875<=D.W_F+1 at lo
  unfold t;clear * - hq hb lo;omega
 have gate:(t < 240000) \/ (15000 <= 4*t+3*l-z-1048576-4*D.n3) \/ (123731968 <= 471*t+360*l-128*z-480*D.n3):=by
  by_cases ht:t<240000
  . exact Or.inl ht
  . exact Or.inr (nativeSquareRatioGate d p0 bn qn p2 q2 r2 cap primitive qc ac third odd tightR (le_of_not_gt ht))
 have ln:l=(D.n0:ℤ)+(D.n1:ℤ):=Nat.cast_add _ _
 rw[ln] at wd first both second third oddT strong kl gate
 exact ⟨⟨⟨spatialDegree k,spatialDegree Q+spatialDegree u,wd,first,both,second,hu,third,oddT,
  lt_of_not_ge matchCross,lt_of_not_ge matchLead,lt_of_not_ge matchLow,noEF,strong,kk,kl,rdom,gate⟩⟩,bn,enough⟩
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.uxZ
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
private theorem squareSmallOnes (window:ResidualWindow f)
  (d:NativeAt f z (P z) (Az z))
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (short:1250*(2*count f.k 0+count f.k 1)<=318000000+1250*count f.k 3):
  count f.k 0+count f.k 1<=262535:=by
 have sites (i:I) (hi:i∈three f):(Polynomial.X-C (BinaryIRSProfile.domain i))^1∣d.D.gj 2:=by
  have eq:f.k i=3:=(Finset.mem_filter.mp hi).2
  rw[<-d.orders] at eq
  exact (pow_dvd_pow _ (by omega : 1<=2*d.D.k i-5)).trans (d.D.utB i)
 have roots:=utE (three f) BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
   (d.D.gj 2) d.D.ucc (fun _=>1) sites
 have th:(three f).card=count f.k 3:=rfl
 have cnt:(three f).card=∑ _i∈three f,(1:ℕ):=by simp
 rw[<-cnt,th] at roots
 have hi:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at hi
 rw[d.weight] at hi
 have lo:=window.lower
 clear * - plane short roots hi lo
 lia
theorem uCh3 (hq:q=1\/q=2) (window:ResidualWindow f)
  (derivativeGate:ujF.DerivativeGate f)
  (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317877000+1210*count f.k 3)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:ubh d.D) (p0:s.P0=0)
  {p Q r:K[X]} (data:NativeFlatBetaData s p Q r) (G:PlaceInputs d.D p Q r)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬ufn.J60.other d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have width:d.D.W_F+1-5*wY+2*(d.D.n0+d.D.n1)<531402:=by
  rw[d.weight,counts.1,counts.2.1]
  norm_num[wY]
  omega
 have threeCount:(three f).card=count f.k 3:=rfl
 have triples:count f.k 3<=96471:=by clear * - threeCount ev;omega
 have small:=squareSmallOnes window d plane (by clear * - sh69;omega)
 exact ufn.uBVA hq f window.lower window.weightCap
  window.height cap sh69 plane tight42 (by clear * - ev;omega) derivativeGate small
  (by clear * - ev;omega) (threeCount.symm ▸ triples) den red S P Az native gap d s p0
  (uA9X s G.middle width) data G stable no
end
section
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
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
 .simp [na]
 .rw [d.slopeDegree71 i na]
theorem uChy (hq:q=1\/q=2) (window:ResidualWindow f)
  (gate:DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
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
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have capReady (hE:K[X][X]) (gateE:uiU.Gate f.F hE (ucK.mixed q f.F)) :
   hE.natDegree+5242874<=f.WF:=by
  let aa:=uiU.cf f.F 1 4
  have an:aa≠0:=by
   unfold aa uiU.cf
   rw[<-f.quartic,coeff_natDegree]
   apply leadingCoeff_ne_zero.mpr
   intro z73
   have qu:=f.quartic
   rw[z73,natDegree_zero] at qu
   exact (by decide : (0:ℕ) ≠ 4) qu
  have ht73:hE.natDegree<=aa.natDegree:=natDegree_le_of_dvd (gateE.all 4) an
  have bound:aa.natDegree+4*1048575+1048574<=f.WF:=
   (ug4 _ _ _).mp f.fw.le 1 4 aa.natDegree
     (by change aa.coeff _≠0;rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr an)
  omega
 unfold DerivativeGate at gate
 unfold ujH at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<- ucu.uss d] at row
 rcases uAFH hq window plane tight42 native gap cap den red with paid|saved
 .exact paid
 rcases row with row | row | row | row | row | row | row | row | row | (row | row | row | row | row | row | row | row | row | row | row) | (row | row | row | row | row | row | row)
 .have pass:=uAQU.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQU.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAYU.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAYU.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAQX.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by lia) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQX.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAQb.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQb.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAQY.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by lia) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQY.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAQZ.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by lia) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQZ.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAYX.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by lia) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAYX.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAC1.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAC1.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAQa.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by lia) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQa.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uACy.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uACy.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAC0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAC0.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAYW.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAYW.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAQP.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQP.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAQN.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQN.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAQO.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQO.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAQM.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQM.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAQL.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQL.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAQe.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQe.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAYb.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAYb.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAC2.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAC2.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAYV.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAYV.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=uAYZ.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by lia) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAYZ.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .rcases row with row | row
  .rw[u52.uAGX d] at row
   have pass:=u52.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (udc f).card (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) (u52.uAmp f) row
   obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
    u52.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
   refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
   unfold uhT escapeReserve denominatorReserve
   omega
  .have pass:=E8Pay78x0.cross_pass q hq _ _ _ _ (exceptionalCount f) den.natDegree (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
   obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
    E8Pay78x0.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
   refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
   unfold uhT escapeReserve denominatorReserve
   omega
 .rw[uAC4.uAGX d] at row
  have pass:=uAC4.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (udc f).card (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) (uAC4.uAmp f) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAC4.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .rw[u52.uAGX d,uCcb d,uDAk d] at row
  rcases row with row | row
  .obtain ⟨small,line73,room,cut⟩:=row
   have size:(une.extra f).card<=51000:=by
    rw[une.extra_card]
    have:=une.ones_count f
    omega
   obtain ⟨hE,gateE,hd,safe⟩:=ready
   have oe:((uiU.spots d.D).card:ℤ)=hE.natDegree:=
     congrArg (fun n:ℕ=>(n:ℤ)) (uiU.spot_eq_degree d gateE (safe z hzS).1 (safe z hzS).2)
   have oc:=oe.le
   have mm:(une.ones f).card<=51000:=by
     rw[une.extra_card] at size;clear * - size;omega
   have cap73:=capReady hE gateE
   have lineCost73:7296*(une.extra f).card+320*hE.natDegree<=450000000:=by
    rw[une.extra_card]
    have:=une.ones_count f
    omega
   have mcost:=lineCost73
   rw[une.extra_card] at mcost
   have pass:=une.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card (une.ones f).card (une.uo7 f).card hE.natDegree
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast mm) (by exact_mod_cast hd) (by omega)
    (by linarith only[room,oc]) (by linarith only[cut,oc])
   obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
    une.ugZ hq f window cap upper (by omega) den red S P Az native gap size hE gateE hd lineCost73 (fun z hz=>(safe z hz).1) pass
   refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
   unfold uhT escapeReserve denominatorReserve
   omega
  .obtain ⟨small,line73,room,cut⟩:=row
   have size:(une.extra f).card<=51000:=by
    rw[une.extra_card]
    have:=une.ones_count f
    omega
   obtain ⟨hE,gateE,hd,safe⟩:=ready
   have oe:((uiU.spots d.D).card:ℤ)=hE.natDegree:=
     congrArg (fun n:ℕ=>(n:ℤ)) (uiU.spot_eq_degree d gateE (safe z hzS).1 (safe z hzS).2)
   have oc:=oe.le
   have mm:(une.ones f).card<=51000:=by
     rw[une.extra_card] at size;clear * - size;omega
   have cap73:=capReady hE gateE
   have lineCost73:7296*(une.extra f).card+600*hE.natDegree<=450000000:=by
    rw[une.extra_card]
    have:=une.ones_count f
    omega
   have mcost:=lineCost73
   rw[une.extra_card] at mcost
   rcases cut with cut | ⟨tight77,back77⟩
   .have pass:=une.cross_pass75 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card (une.ones f).card (une.uo7 f).card hE.natDegree
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast mm) (by exact_mod_cast hd) (by clear * - cap73; omega) (by omega)
     (by linarith only[room,oc]) (by linarith only[cut,oc])
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
     une.ugZ75 hq f window cap upper (by omega) den red S P Az native gap size hE gateE hd lineCost73 (fun z hz=>(safe z hz).1) pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold uhT escapeReserve denominatorReserve
    omega
   .by_cases lo77:7296*(une.extra f).card+600*hE.natDegree<=170000000
    .have budget77:=lo77
     rw[une.extra_card] at budget77
     have pass:=une.LowCost77.cross_pass75 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card (une.ones f).card (une.uo7 f).card hE.natDegree
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast mm) (by exact_mod_cast hd) (by clear * - cap73; omega) (by omega)
      (by linarith only[room,oc]) (by linarith only[tight77,oc])
     obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
      une.LowCost77.ugZ75 hq f window cap upper (by omega) den red S P Az native gap size hE gateE hd lo77 (fun z hz=>(safe z hz).1) pass
     refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
     unfold uhT escapeReserve denominatorReserve
     omega
    .have more77:=lt_of_not_ge lo77
     rw[une.extra_card] at more77
     zify at more77
     have pass:=une.cross_pass75 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card (une.ones f).card (une.uo7 f).card hE.natDegree
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast mm) (by exact_mod_cast hd) (by clear * - cap73; omega) (by omega)
      (by linarith only[room,oc]) (by linarith only[back77,more77])
     obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
      une.ugZ75 hq f window cap upper (by omega) den red S P Az native gap size hE gateE hd lineCost73 (fun z hz=>(safe z hz).1) pass
     refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
     unfold uhT escapeReserve denominatorReserve
     omega
 .rw[u52.uAGX d] at row
  rcases row with ⟨small,room,cut⟩ | ⟨small,line76,room,cut⟩ | ⟨small,smallThree,line76,room,cut⟩
  .have pass:=u1U.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by omega) (by linarith only[room]) (by linarith only[cut])
   obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
    u1U.ugZ hq f window cap upper (by omega) den red S P Az native gap (by omega) pass
   refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
   unfold uhT escapeReserve denominatorReserve
   omega
  .obtain ⟨hE,gateE,hd,safe⟩:=ready
   have oe:((uiU.spots d.D).card:ℤ)=hE.natDegree:=
     congrArg (fun n:ℕ=>(n:ℤ)) (uiU.spot_eq_degree d gateE (safe z hzS).1 (safe z hzS).2)
   have oc:=oe.le
   have cap73:=capReady hE gateE
   have mix76:2702*(udc f).card+600*hE.natDegree<=270000000:=by
    clear * - cap73 line76 oe
    omega
   have pass:=u1U.cross_pass76 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
    (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card hE.natDegree
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by lia)
    (Int.natCast_nonneg _) (by linarith only[room,oe]) (by linarith only[cut,oc])
   obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
    u1U.ugZ76 hq f window cap upper (by omega) den red S P Az native gap (by lia)
      hE gateE hd mix76 (fun z hz=>(safe z hz).1) pass
   refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
   unfold uhT escapeReserve denominatorReserve
   lia

  .obtain ⟨hE,gateE,hd,safe⟩:=ready
   have oe:((uiU.spots d.D).card:ℤ)=hE.natDegree:=
     congrArg (fun n:ℕ=>(n:ℤ)) (uiU.spot_eq_degree d gateE (safe z hzS).1 (safe z hzS).2)
   have n3small : (three f).card≤10000:=by rw[threeCount];exact_mod_cast smallThree
   have mix76:1328*(udc f).card+586*hE.natDegree≤90000000:=by omega
   have pass:=SharpSmall78.cross_pass76 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
    (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card hE.natDegree
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by lia)
    (Int.natCast_nonneg _) (by linarith only[room,oe]) (by rw [← oe];exact cut)
   obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
    SharpSmall78.ugZ76 hq f window cap upper n3small den red S P Az native gap (by lia)
      hE gateE hd mix76 (fun z hz=>(safe z hz).1) pass
   refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
   unfold uhT escapeReserve denominatorReserve
   omega
 .rcases row with row|ridge
  .obtain ⟨room,cut⟩:=row
   have thin:=Finset.card_le_card (uu8.uoc f)
   rw[uu8.ud4] at thin
   have small:(udc f).card<=289412:=by lia
   have pass:=uu8.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by omega) (by omega) (by omega)
    (by have hroom:=room (by omega); linarith only[hroom]) (by linarith only[cut])
   obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
    uu8.ugZ hq f window cap upper (by omega) den red S P Az native gap small pass
   refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
   unfold uhT escapeReserve denominatorReserve
   omega
  have thin:=Finset.card_le_card (uu8.uoc f)
  rw[uu8.ud4] at thin
  have small:(udc f).card<=289412:=by omega
  have rr:=ridge (by omega)
  have pays:FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
   by_cases hh:ucK.mixed q f.F<=37*q
   .have pass:=ut2.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card
     (Int.natCast_nonneg _) (by have lo:=window.lower;omega) rr
    exact ut2.ugZ hq f window cap upper (by omega) den red S P Az native gap small hh pass
   exact uAnu.pay hq f window cap (by omega) rr.1 S P Az native
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=pays
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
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
private theorem uDdl {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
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
  clear * - pos hole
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
private theorem squareFiniteCap {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  (uoD f).card<=(ujU d.D).card+count f.k 1:=by
 have deep:(udc f).card<=(ujU d.D).card:=by
  apply Finset.card_le_card
  rw[urY]
  intro i hi
  obtain ⟨ord,ex,_⟩:=ukj.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.orders ▸ ord, (d.slopeFibre i).mpr ex⟩
 have shallow:(shallowOnes f).card<=count f.k 1:=by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp hi).1⟩
 rw[uBFq]
 refine (min_le_right _ _).trans (Finset.card_union_le _ _ |>.trans ?_)
 exact Nat.add_le_add deep shallow
private theorem squareGapCap {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (cap:∀ i,d.D.k i<=3):
  let D:=d.D
  G_val D.W_F D.k D.Az <=
    (D.W_F:ℤ)-5242874+4*(D.n0:ℤ)+2*(D.n1:ℤ)-2*(D.n3:ℤ)-235680:=by
 dsimp only
 let D:=d.D
 change G_val D.W_F D.k D.Az <= (D.W_F:ℤ)-5242874+4*(D.n0:ℤ)+2*(D.n1:ℤ)-2*(D.n3:ℤ)-235680
 have a3:D.a3=D.n3:=by
  unfold ubN.a3 ubN.n3
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_iff_right_iff_imp]
  exact fun h=>d.forcedFits i (Nat.le_antisymm (cap i) h)
 have h:1476660<=D.Az.card:=(by decide : 1476660<=ubx.A).trans D.hAz_card
 have a:=D.u9z
 have b:=D.a_le_n.1
 have c:=D.a_le_n.2.1
 rw[gap_native]
 push_cast
 omega
set_option maxHeartbeats 900000 in
theorem uCiB (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318958000+1197*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:uxZ.BetaObjective d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 unfold uxZ.BetaObjective at row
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
  .rw[urY] at hi
   exact uAzv d i (by rw[<-d.orders];exact two)
     ((d.slopeFibre i).mp (Finset.mem_filter.mp hi).2.2) aa
  .have pos:=(rootMultiplicity_pos d.D.ucc).mpr (show (d.D.gj 2).IsRoot (BinaryIRSProfile.domain i) from root)
   exact uAzx d i two bn (by omega) bb
 rw[ex] at cov
 have en:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=289413:=by clear * - ev eq;omega
 have cash:(exceptionalCount f:ℤ)<=(uoD f).card:=by
  have sub:udc f⊆umK f:=fun _ hi=>Finset.mem_union_left _ hi
  have h:=Finset.card_le_card sub
  rw[uBFq]
  clear * - en cov h;omega
 have twoBound:(exceptionalCount f:ℤ)<=(upS f).card:=by
  have h: min 289413 (udc f).card<=(upS f).card:=(uASe f).choose_spec.2.2
  clear * - en cov h;omega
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
 have nf:0<=finite:=Int.natCast_nonneg _
 have fc:finite<=exc+m:=by
  have b:=squareFiniteCap d
  rw[ex] at b
  change ((uoD f).card:ℤ)<=(exceptionalCount f:ℤ)+(count f.k 1:ℤ)
  rw[<-Nat.cast_add]
  exact Int.ofNat_le.mpr b
 have smallOnes:count f.k 1<=262535:=by
  have room:=row.width
  have hi:=row.rdom
  have lo:=row.third
  have msmall:m<=262535:=by
   linarith only[room,hi,lo,hn,hv]
  exact Int.ofNat_le.mp msmall
 have gapCap (zz:K) (hz:zz∈S):G_val f.WF f.k (Az zz)<=t+4*n+2*m-2*v-235680:=by
  obtain ⟨data⟩:=native zz hz
  have cap' (i:I):data.D.k i<=3:=data.orders.symm ▸ cap i
  have c:=ueQ data cap
  have bound:=squareGapCap data cap'
  dsimp only at bound
  rw[data.weight,data.orders,data.fitSet,c.1,c.2.1,c.2.2.2] at bound
  exact bound
 by_cases large:3000<=exc
 . obtain ⟨topT,topV,topF,topGap,paid⟩:=uARVExc.squareProjection q hq t row.k row.e n m v tau exc finite
    hn hm hv row.first row.pair row.third row.odd row.strong cash row.kcap row.rdom row.ef fc large row.gate
   have pass:uARVExc.AffinePassFor f den.natDegree false:=by
    unfold uARVExc.AffinePassFor
    rw[twoEq]
    exact paid
   exact uARVExc.uzB hq f ht (by unfold t at topT;omega) height den red cap (by omega) smallOnes
    (by unfold v at topV;omega) (Int.ofNat_le.mp topF) S P Az native
    (fun zz hz=> (gapCap zz hz).trans_lt (by omega))
    (uARVExc.uzX hq f ht height cap den red pass)
 . by_cases wide:72240<=t+4*n+2*m-2*v-235680
   . obtain ⟨topT,topV,topF,topGap,paid⟩:=uARVHigh.squareProjection q hq t row.k row.e n m v tau exc finite
      hn hv row.third row.odd nf cash row.rdom row.ef fc (le_of_lt (lt_of_not_ge large)) wide row.gate
     have pass:uARVHigh.AffinePassFor f den.natDegree false:=by
      unfold uARVHigh.AffinePassFor
      rw[twoEq]
      exact paid
     exact uARVHigh.uzB hq f ht (by unfold t at topT;omega) height den red cap (by omega) smallOnes
      (by unfold v at topV;omega) (Int.ofNat_le.mp topF) S P Az native
      (fun zz hz=> (gapCap zz hz).trans_lt (by omega))
      (uARVHigh.uzX hq f ht height cap den red pass)
   . have narrow:=lt_of_not_ge wide
     obtain ⟨topT,topV,topF,topGap,paid⟩:=uARVLow.squareProjection q hq t row.k row.e n m v tau exc finite
      hn hm hv row.first row.pair row.third row.odd nf cash row.kcap row.rdom row.ef fc (le_of_lt (lt_of_not_ge large)) (le_of_lt narrow) row.gate
     have pass:uARVLow.AffinePassFor f den.natDegree false:=by
      unfold uARVLow.AffinePassFor
      rw[twoEq]
      exact paid
     exact uARVLow.uzB hq f ht (by unfold t at topT;omega) height den red cap (by omega) smallOnes
      (by unfold v at topV;omega) (Int.ofNat_le.mp topF) S P Az native
      (fun zz hz=> (gapCap zz hz).trans_lt (by omega))
      (uARVLow.uzX hq f ht height cap den red pass)
theorem uCh9 (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318958000+1197*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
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
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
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
 have en:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=289413:=by clear * - ev eq;omega
 have cash:(241132:ℤ)<=(uns f).card \/
   (exceptionalCount f:ℤ)-den.natDegree<=(uns f).card:=by
  rw[uBFp]
  clear * - cov;omega
 have bill:=bill (exceptionalCount f) (uns f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   rfl (by clear * - en;omega) (Int.natCast_nonneg _) cash
 let t:ℤ:=(f.WF:ℤ)-5242874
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
 have gapCap (zz:K) (hz:zz∈S):G_val f.WF f.k (Az zz)<=t+4*n+2*m-2*v-235680:=by
  obtain ⟨data⟩:=native zz hz
  have cap' (i:I):data.D.k i<=3:=data.orders.symm ▸ cap i
  have counts:=ueQ data cap
  have b:=squareGapCap data cap'
  dsimp only at b
  rw[data.weight,data.orders,data.fitSet,counts.1,counts.2.1,counts.2.2.2] at b
  exact b
 have degree:1048576<=3*t+4*rows.a-5*rows.k \/ 80000<rows.a \/ t<190000 \/
    275000<t \/ rows.k< -51000 \/ 25000<rows.k:=by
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
 by_cases wide:308160<=t+4*n+2*m-2*v
 . obtain ⟨topT,topV,paid⟩:=uARWHigh.squareProjection q hq t rows.k rows.a n m v tau exc finite refund
    hm hv sz nn nf rows.short41b bill.2 rows.apos rows.res rows.lower rows.finite rows.parity rows.joint rows.den rows.cross wide cash degree
   exact uARWHigh.uzB (marks:=false) hq f ht (by unfold t at topT;omega) height den red cap (by clear * - ev;omega)
    (by unfold v at topV;omega) S P Az native gap
    (uARWHigh.uzX hq f ht height cap den red paid)
 . obtain ⟨topT,topV,topGap,paid⟩:=uARWLow.squareProjection q hq t rows.k rows.a n m v tau exc finite refund
    hn hm hv nf bill.2 rows.apos rows.res rows.lower rows.finite rows.joint rows.den rows.cross (le_of_lt (lt_of_not_ge wide)) cash degree
   exact uARWLow.uzB (marks:=false) hq f ht (by unfold t at topT;omega) height den red cap (by clear * - ev;omega)
    (by unfold v at topV;omega) S P Az native (fun zz hz=> (gapCap zz hz).trans_lt (by omega))
    (uARWLow.uzX hq f ht height cap den red paid)
