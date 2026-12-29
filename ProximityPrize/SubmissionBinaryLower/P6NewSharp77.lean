import ProximityPrize.SubmissionBinaryLower.TopBand70
import ProximityPrize.SubmissionBinaryLower.P6Global74
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
set_option Elab.async false
set_option linter.all false
noncomputable section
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
private theorem sharpGraded {w W WF s q T H J JB:ℕ}
 (hw:1< w) (hs:1<=s) (hH:H<=T) (hJB:J+s<=JB) (hj:5<=JB)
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
  change udH.totalDegree (source q T (gradedNative d w W s q T J u))<=JB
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
 have pay:=uiU.paid (b:=bd) (M:=Mx) (N:=Nz) (w:=w) (W:=W) (s:=s)
  (q:=q) (T:=T) hw0 hj slope inv fdeg quartic height wCap gate lm ln U' totalBound hit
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
   exact (uAlw dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl hJB le_rfl
  exact ug8.uAS7 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
end
section
open ucK uck ucz ubo ujb
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem sharpMonomial (n:ℕ) (h:n<=5):
 Bounds ((Polynomial.X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (Polynomial.X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
private theorem sharpResultant {w W WF s q T H J JB:ℕ}
 (hw:1< w) (hs:1<=s) (hH:H<=T) (hJB:J+s<=JB) (hj:5<=JB)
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
  (Polynomial.X:Fibre K)^(er r)*L r)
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
 obtain ⟨u,v,pay,proper,capG,primary,rtests,etests⟩:=sharpGraded hw hs hH hJB hj x y hy k m reg ex br (fun i=>m (reg i)) be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg quartic ord exactOrd (fun i=>(Polynomial.X:Fibre K)^er i) L db hd hLne
  (fun i=>sharpMonomial (er i) (er5 i)) hL bad0 gate wCap lm ln surplus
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
namespace ProximityPrize.SubmissionBinaryLower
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
set_option maxHeartbeats 5500000
set_option maxRecDepth 34000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
namespace P6NewSharp77
open Residual6477
/-- Integer arguments common to the companion and the two terminal CBs.
U counts thin exceptional sites. D is the degree of the exterior gate. -/
structure Counts where
 t:ℤ
 n:ℤ
 m:ℤ
 v:ℤ
 z:ℤ
 e:ℤ
 U:ℤ
 D:ℤ
def Counts.Nonneg (x:Counts):Prop:=
 0<=x.t/\0<=x.n/\0<=x.m/\0<=x.v/\0<=x.z/\0<=x.e/\0<=x.U/\0<=x.D
structure Sharp where
 p:Plan
 c:ℕ
 g:ℕ
 mx:ℕ
 bw:ℕ
namespace Sharp
variable (a : Sharp)
def capX (x:Counts):ℤ:=2*a.c*x.U+2*a.g*x.D
def W (x:Counts):ℤ:=a.p.affineWeight x.n x.m x.v x.e+a.capX x
def w1 (x:Counts):ℤ:=a.W x-1048575*(a.p.J+a.p.s)-a.p.s*x.z
def w2 (x:Counts):ℤ:=a.w1 x+1-x.t+x.z
def offset:ℕ:=42*(a.p.J+a.p.s-4)
def thin (T H:ℕ):ℤ:=
 let c:ℤ:=a.c
 let s:ℤ:=a.p.s
 c*(s+c)*((T:ℤ)+1)+(c*(s+c)*(a.p.J+s+1)+c*(c-1)*(3*s+1+4*c))*H
def outer (q:ℕ) (D:ℤ):ℤ:=
 (a.p.s+2*(a.g:ℤ))*5*(a.g*D*((a.p.T+a.offset:ℤ)*q+1)+a.bw*(2*(a.g:ℤ)*(42*q)))
def debt (q H:ℕ) (x:Counts):ℤ:=
 let p:=a.p
 let T:=p.T*q
 p.groupedDebt q H x.n x.m x.v (2097152-x.n-x.m-x.v-x.e) x.e +
 x.U*(p.localCost q T H (p.b+a.c) 2-p.localCost q T H p.b 2+a.thin T H)+a.outer q x.D
def margin (q H h:ℕ) (x:Counts):ℤ:=
 a.p.sourcePart q h (a.W x) x.z-a.p.cofactorPart q H h (a.W x) (x.t+5242874) x.z -
 2*a.debt q H x
def Pass (q:ℕ) (x:Counts):Prop:=
 a.capX x<=a.mx/\0<=a.w1 x/\0<=a.w2 x/\
 0 < a.margin q (5*q) 0 x/\0 < a.margin q (42*q) 0 x/\0 < a.margin q (42*q) (37*q) x
structure Valid : Prop where
 base:3<=a.p.b
 depth:2<=a.p.s
 degree:5<=a.p.J
 plain:a.p.x=0
 tail:a.p.L=0/\a.p.U=0
 room:2*(a.p.b+a.p.r)<=a.p.J+a.p.s
 refund:ubo.usd (a.p.b+a.p.r) a.p.s a.p.r a.p.J=6*a.p.refund
 seed:a.p.J+42*a.p.s+2*(a.p.b+a.p.r+a.p.u+a.c)+42<=a.p.T
 maxW:2*(a.p.b*1476740+a.p.u*95500)+a.mx+a.p.s*4621300<=a.p.W+1
 maxD:a.p.s*82300+a.mx<=a.p.D+1
 gate:2*(a.p.b*1476740+a.p.r*2097152+a.p.u*95500)+a.mx-1+
  (a.p.J+a.p.s-4)*427000 < 2*a.bw
theorem positive {q H h:ℕ} (x:Counts) (hq:q=1\/q=2)
 (hi:H<=42*q) (lo:h+5*q<=H) (p:a.Pass q x):0 < a.margin q H h x:=by
 obtain ⟨_,_,_,p0,p1,p2⟩:=p
 have eq:37*(q:ℤ)*a.margin q H h x=
  (42*(q:ℤ)-H)*a.margin q (5*q) 0 x +
  ((H:ℤ)-5*q-h)*a.margin q (42*q) 0 x +
  (h:ℤ)*a.margin q (42*q) (37*q) x:=by
  unfold margin debt thin Plan.sourcePart Plan.cofactorPart Plan.part Plan.groupedDebt Plan.localCost
  push_cast
  ring
 have u:=mul_le_mul_of_nonneg_left (show 1<=a.margin q (5*q) 0 x by omega)
  (show 0<=42*(q:ℤ)-H by omega)
 have v:=mul_le_mul_of_nonneg_left (show 1<=a.margin q (42*q) 0 x by omega)
  (show 0<=(H:ℤ)-5*q-h by omega)
 have w:=mul_le_mul_of_nonneg_left (show 1<=a.margin q (42*q) (37*q) x by omega)
  (Int.natCast_nonneg h)
 rw [mul_one] at u v w
 by_contra! hbad
 have:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) hbad
 omega
end Sharp
namespace newsharp_c2425ea71b
def plan:Sharp:=
 ⟨⟨1797,1509,515,0,0,5375,371162209,12560174204,407493944,5936200000000000000,14302783940,0,0⟩,460,177,279228945,5342229533⟩
def witness (q:ℕ):CapWitness:=
 ⟨true,1556,4465815279,180,93,428072,15989636268,(if q=1 then 20453354395 else 32912963188),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2) :
 uhe.allowance 1797 11411 12560174204 407493944 q (371225587*q) (5936200000000000000*q) (witness q)=true:=by
 rcases hq with rfl | rfl <;> decide +kernel
theorem valid:plan.Valid:=by constructor <;> decide +kernel
def minorant (x:Counts):ℤ:=-27818902978497+100000000*x.t+211374603*x.n+105650143*x.m-105575397*x.v-14050311*x.z+143*x.e+9755742*x.U+9119969*x.D
private theorem src0:affineMoments 1048575 1509 5375 1510=![1140805,1147649830,0,0x4467b8bc46147,0x12e7aa4e085e25f4,0,0,0]:=
 uel _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
private theorem src1:affineMoments 1048575 1509 5375 5376=![6976532,21237140994,0,0x4f1d4ac5bc05e6,0x46b0e10197bfaacfd,0,0,0]:=by
 apply udB 1048575 1509 5375 1510 1933 0 1509 0 1510 0 0 (by decide +kernel) _ _ src0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem src2:affineMoments 1048575 1509 5375 6884=![8115072,27930048384,573254890,0x680c238a696200,0x6a9af3a6201336f00,0x332250ff1157fc1d,3513909019660,432663985910]:=by
 apply udB 1048575 1509 5375 5376 754 1 1508 2 1508 2 (-2) (by decide +kernel) _ _ src1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem src:affineMoments 1048575 1509 5375 6885=![8115072,27930048384,573254890,0x680c238a696200,0x6a9af3a6201336f00,0x332250ff1157fc1d,3513909019660,432663985910]:=by
 rw[show (6885:ℕ)=6884+1 by decide +kernel,momentsNext,src2]
 decide +kernel
private theorem cof0:affineMoments 1048575 1508 5371 1509=![1139295,1145371240,0,0x4444f40188864,0x12dadb33fc68b3e5,0,0,0]:=
 uel _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
private theorem cof1:affineMoments 1048575 1508 5371 5371=![6965122,21183304172,0,0x4ee9f308414730,0x467264615486a7a93,0,0,0]:=by
 apply udB 1048575 1508 5371 1509 1931 0 1508 0 1509 0 0 (by decide +kernel) _ _ cof0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cof2:affineMoments 1048575 1508 5371 5372=![6966630,21191403640,0,0x4ef1ac70745a0e,0x467c855026ff7523d,0,0,0]:=by
 rw[show (5372:ℕ)=5371+1 by decide +kernel,momentsNext,cof1]
 decide +kernel
private theorem cof:affineMoments 1048575 1508 5371 6880=![8103662,27870518862,572116350,0x67d35dfb96dfd2,0x6a4ce370b6f293a60,0x32feba16e1e570f7,3504355530520,431518614670]:=by
 apply udB 1048575 1508 5371 5372 754 1 1508 2 1506 2 (-2) (by decide +kernel) _ _ cof2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem L0:rankKerD 1794 1508=3388076705/\localMoment 1794 1508=6023819947795:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L1:rankKerD 1795 1508=3392354434/\localMoment 1795 1508=6033536519491:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L2:rankKerD 1796 1508=3396635180/\localMoment 1796 1508=6043263922217:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L3:rankKerD 1797 1508=3400918943/\localMoment 1797 1508=6053002162007:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L4:rankKerD 1797 1509=3402576062/\localMoment 1797 1509=6057445012698:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L5:rankKerD 2255 1508=5680002284/\localMoment 2255 1508=11749460718611:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L6:rankKerD 2257 1509=5694170712/\localMoment 2257 1509=11788413052278:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L7:rankKerD 2310 1508=5996253659/\localMoment 2310 1508=12614054271071:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L8:rankKerD 2312 1509=6010922312/\localMoment 2312 1509=12655096449143:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment affineMoments in
theorem pass (q:ℕ) (hq:q=1\/q=2) (x:Counts) (nn:x.Nonneg)
 (hx:plan.capX x<=plan.mx) (h1:0<=plan.w1 x) (h2:0<=plan.w2 x)
 (hp:0 < minorant x):plan.Pass q x:=by
 obtain ⟨ht,hn,hm,hv,hz,he,hU,hD⟩:=nn
 unfold minorant at hp
 refine ⟨hx,h1,h2,?_,?_,?_⟩
 all_goals
  clear hx h1 h2
  rcases hq with rfl | rfl <;>
   norm_num [Sharp.margin,Sharp.W,Sharp.capX,Sharp.debt,Sharp.thin,Sharp.outer,Sharp.offset,
    Plan.sourcePart,Plan.cofactorPart,Plan.part,Plan.groupedDebt,Plan.affineWeight,Plan.localCost,
    plan,feeRows,src,cof,L0.1,L0.2,L1.1,L1.2,L2.1,L2.2,L3.1,L3.2,L4.1,L4.2,L5.1,L5.2,L6.1,L6.2,L7.1,L7.2,L8.1,L8.2] <;>
   ring_nf at hp ⊢ <;> omega
end newsharp_c2425ea71b
namespace newsharp_348f13585f
def plan:Sharp:=
 ⟨⟨1717,1517,517,0,0,5179,497012064,12256881824,304189564,5936200000000000000,13991223059,0,0⟩,0,168,175244565,5136154447⟩
def witness (q:ℕ):CapWitness:=
 ⟨true,1162,4357975063,180,117,428048,11941546585,(if q=1 then 16297424496 else 26625147653),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2) :
 uhe.allowance 1717 11247 12256881824 304189564 q (497075778*q) (5936200000000000000*q) (witness q)=true:=by
 rcases hq with rfl | rfl <;> decide +kernel
theorem valid:plan.Valid:=by constructor <;> decide +kernel
def minorant (x:Counts):ℤ:=-27657725740719+100000000*x.t+206704610*x.n+103313720*x.m-103236221*x.v-14659482*x.z+110*x.e+8457302*x.D
private theorem src0:affineMoments 1048575 1517 5179 1518=![1152921,1165987438,0,0x457f87ea0aa5b,0x134f0ea2e6354886,0,0,0]:=
 uel _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
private theorem src1:affineMoments 1048575 1517 5179 5180=![6710006,19773887476,0,0x49a9d386bb4ad6,0x3f862dab47793f09b,0,0,0]:=by
 apply udB 1048575 1517 5179 1518 1831 0 1517 0 1518 0 0 (by decide +kernel) _ _ src0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem src2:affineMoments 1048575 1517 5179 6696=![7860650,26315490390,582417638,0x620860c195ef5c,0x617b6a67c865f8520,0x3252f8a2698d31a3,3458250186204,441909239002]:=by
 apply udB 1048575 1517 5179 5180 758 1 1516 2 1516 2 (-2) (by decide +kernel) _ _ src1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem src:affineMoments 1048575 1517 5179 6697=![7860650,26315490390,582417638,0x620860c195ef5c,0x617b6a67c865f8520,0x3252f8a2698d31a3,3458250186204,441909239002]:=by
 rw[show (6697:ℕ)=6696+1 by decide +kernel,momentsNext,src2]
 decide +kernel
private theorem cof0:affineMoments 1048575 1516 5175 1517=![1151403,1163684632,0,0x455c649755f5c,0x13420b1dd4a9df73,0,0,0]:=
 uel _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
private theorem cof1:affineMoments 1048575 1516 5175 5175=![6698760,19722368390,0,0x4978b1a399db1e,0x3f4c5944a1d09e7a5,0,0,0]:=by
 apply udB 1048575 1516 5175 1517 1829 0 1516 0 1517 0 0 (by decide +kernel) _ _ cof0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cof2:affineMoments 1048575 1516 5175 5176=![6700276,19730213690,0,0x49802cfe509f98,0x3f55cd2e0e1a7a5db,0,0,0]:=by
 rw[show (5176:ℕ)=5175+1 by decide +kernel,momentsNext,cof1]
 decide +kernel
private theorem cof:affineMoments 1048575 1516 5175 6692=![7849404,26258218084,581266994,0x61d1c2469dd7dc,0x61325c9fd01972ec0,0x322fc6638ef32249,3448802248320,440745554370]:=by
 apply udB 1048575 1516 5175 5176 758 1 1516 2 1514 2 (-2) (by decide +kernel) _ _ cof2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem L0:rankKerD 1714 1516=3067554741/\localMoment 1714 1516=5312532806289:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L1:rankKerD 1715 1516=3071606450/\localMoment 1715 1516=5321449490005:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L2:rankKerD 1716 1516=3075661192/\localMoment 1716 1516=5330376576911:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L3:rankKerD 1717 1516=3079718967/\localMoment 1717 1516=5339314073073:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L4:rankKerD 1717 1517=3081213970/\localMoment 1717 1517=5343271948256:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L5:rankKerD 2232 1516=5572467802/\localMoment 2232 1516=11464101284603:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L6:rankKerD 2234 1517=5586470339/\localMoment 2234 1517=11502367392637:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment affineMoments in
theorem pass (q:ℕ) (hq:q=1\/q=2) (x:Counts) (nn:x.Nonneg)
 (hx:plan.capX x<=plan.mx) (h1:0<=plan.w1 x) (h2:0<=plan.w2 x)
 (hp:0 < minorant x):plan.Pass q x:=by
 obtain ⟨ht,hn,hm,hv,hz,he,hU,hD⟩:=nn
 unfold minorant at hp
 refine ⟨hx,h1,h2,?_,?_,?_⟩
 all_goals
  clear hx h1 h2
  rcases hq with rfl | rfl <;>
   norm_num [Sharp.margin,Sharp.W,Sharp.capX,Sharp.debt,Sharp.thin,Sharp.outer,Sharp.offset,
    Plan.sourcePart,Plan.cofactorPart,Plan.part,Plan.groupedDebt,Plan.affineWeight,Plan.localCost,
    plan,feeRows,src,cof,L0.1,L0.2,L1.1,L1.2,L2.1,L2.2,L3.1,L3.2,L4.1,L4.2,L5.1,L5.2,L6.1,L6.2] <;>
   ring_nf at hp ⊢ <;> omega
end newsharp_348f13585f
namespace newsharp_1d6dfb8eb9
def plan:Sharp:=
 ⟨⟨5792,2958,1318,1513,0,17545,431723049,31164081195,350166635,5936200000000000000,255851816067,0,0⟩,1488,0,98736636,15887720734⟩
def witness (q:ℕ):CapWitness:=
 ⟨true,1337,11080512308,180,105,428060,13743291322,(if q=1 then 24821706478 else 42772875312),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2) :
 uhe.allowance 5792 29377 31164081195 350166635 q (431847285*q) (5936200000000000000*q) (witness q)=true:=by
 rcases hq with rfl | rfl <;> decide +kernel
theorem valid:plan.Valid:=by constructor <;> decide +kernel
def minorant (x:Counts):ℤ:=-29191277029203+100000000*x.t+230403515*x.n+115190488*x.m-106470820*x.v-8433171*x.z+264*x.e+17065240*x.U
private theorem src0:affineMoments 1048575 2958 17545 2959=![4379320,8636019040,0,9055509346858480,0x116d4ceeef6a639d4,0,0,0]:=
 uel _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
private theorem src1:affineMoments 1048575 2958 17545 17545=![47532001,451015731958,0,0x69029a5cfe032a6,0x12e5dabce8e72c0e6a5,0,0,0]:=by
 apply udB 1048575 2958 17545 2959 7293 0 2958 0 2959 0 0 (by decide +kernel) _ _ src0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem src2:affineMoments 1048575 2958 17545 17546=![47534959,451067630068,0,0x6905b243c65900d,0x12e6aebe009f2ef3ec4,0,0,0]:=by
 rw[show (17546:ℕ)=17545+1 by decide +kernel,momentsNext,src1]
 decide +kernel
private theorem src:affineMoments 1048575 2958 17545 20504=![51909841,532140755358,4315820600,0x7be606ad4762f8e,0x183f0bd0385419d3189,0x4aac9904f836a52bc,82105249502320,6384177075320]:=by
 apply udB 1048575 2958 17545 17546 1479 1 2958 2 2956 2 (-2) (by decide +kernel) _ _ src2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cof0:affineMoments 1048575 2957 17541 2958=![4376361,8627266318,0,9046331465763691,0x116745bd089b1ed0e,0,0,0]:=
 uel _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
private theorem cof1:affineMoments 1048575 2957 17541 17542=![47508541,450710548874,0,0x68f069a4eab5b13,0x12e1bddc836c80255ae,0,0,0]:=by
 apply udB 1048575 2957 17541 2958 7292 0 2957 0 2958 0 0 (by decide +kernel) _ _ cof0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cof2:affineMoments 1048575 2957 17541 20498=![51880465,531709913476,4311445718,0x7bcc588f0a6f741,0x18388a499b3739509d3,0x4a94b3c7bae5e583f,82002619148440,6375549809002]:=by
 apply udB 1048575 2957 17541 17542 1478 1 2956 2 2956 2 (-2) (by decide +kernel) _ _ cof1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cof:affineMoments 1048575 2957 17541 20499=![51880465,531709913476,4311445718,0x7bcc588f0a6f741,0x18388a499b3739509d3,0x4a94b3c7bae5e583f,82002619148440,6375549809002]:=by
 rw[show (20499:ℕ)=20498+1 by decide +kernel,momentsNext,cof2]
 decide +kernel
private theorem L0:rankKerD 5790 2957=78151906061/\localMoment 5790 2957=385918225627165:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L1:rankKerD 5791 2957=78181786423/\localMoment 5791 2957=386116559299918:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L2:rankKerD 5792 2957=78211672700/\localMoment 5792 2957=386314961480201:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L3:rankKerD 5792 2958=78232466423/\localMoment 5792 2958=386448825037557:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L4:rankKerD 7108 2957=122667869422/\localMoment 7108 2957=711283816097489:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L5:rankKerD 7110 2958=122777129234/\localMoment 7110 2958=712125635216921:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L6:rankKerD 7278 2957=129157814837/\localMoment 7278 2957=763313382772349:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L7:rankKerD 7280 2958=129271029359/\localMoment 7280 2958=764201740048661:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L8:rankKerD 7302 2957=130087812545/\localMoment 7302 2957=770857830936781:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L9:rankKerD 7305 2958=130240437359/\localMoment 7305 2958=772068590896086:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment affineMoments in
theorem pass (q:ℕ) (hq:q=1\/q=2) (x:Counts) (nn:x.Nonneg)
 (hx:plan.capX x<=plan.mx) (h1:0<=plan.w1 x) (h2:0<=plan.w2 x)
 (hp:0 < minorant x):plan.Pass q x:=by
 obtain ⟨ht,hn,hm,hv,hz,he,hU,hD⟩:=nn
 unfold minorant at hp
 refine ⟨hx,h1,h2,?_,?_,?_⟩
 all_goals
  clear hx h1 h2
  rcases hq with rfl | rfl <;>
   norm_num [Sharp.margin,Sharp.W,Sharp.capX,Sharp.debt,Sharp.thin,Sharp.outer,Sharp.offset,
    Plan.sourcePart,Plan.cofactorPart,Plan.part,Plan.groupedDebt,Plan.affineWeight,Plan.localCost,
    plan,feeRows,src,cof,L0.1,L0.2,L1.1,L1.2,L2.1,L2.2,L3.1,L3.2,L4.1,L4.2,L5.1,L5.2,L6.1,L6.2,L7.1,L7.2,L8.1,L8.2,L9.1,L9.2] <;>
   ring_nf at hp ⊢ <;> omega
end newsharp_1d6dfb8eb9
namespace newsharp_6d7d2435cf
def plan:Sharp:=
 ⟨⟨2820,1524,652,671,0,8492,820963870,15554243875,183948075,5936200000000000000,30854358346,0,0⟩,711,214,54408076,7760596442⟩
def witness (q:ℕ):CapWitness:=
 ⟨true,703,5530329635,180,179,427986,7229776090,(if q=1 then 12758008573 else 21902207344),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2) :
 uhe.allowance 2820 14588 15554243875 183948075 q (821027878*q) (5936200000000000000*q) (witness q)=true:=by
 rcases hq with rfl | rfl <;> decide +kernel
theorem valid:plan.Valid:=by constructor <;> decide +kernel
def minorant (x:Counts):ℤ:=-28952946157504+100000000*x.t+229815608*x.n+114884279*x.m-108009268*x.v-8979431*x.z+69*x.e+15708907*x.U+15957697*x.D
private theorem src0:affineMoments 1048575 1524 8492 1525=![1163575,1182192200,0,0x4676cbacdc494,0x13aae0513b6c21f1,0,0,0]:=
 uel _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
private theorem src1:affineMoments 1048575 1524 8492 8493=![11786291,54386067028,0,0xca9a89b60b28c8,0x11aac8477dd01e6501,0,0,0]:=by
 apply udB 1048575 1524 8492 1525 3484 0 1524 0 1525 0 0 (by decide +kernel) _ _ src0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem src:affineMoments 1048575 1524 8492 10017=![12947579,64838240180,590515456,0xf18a7f16b848aa,0x1705ee040ebc01064c,0x4f85dcedfd050473,5464778094552,450120842200]:=by
 apply udB 1048575 1524 8492 8493 762 1 1523 2 1523 2 (-2) (by decide +kernel) _ _ src1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cof0:affineMoments 1048575 1523 8488 1524=![1162050,1179868100,0,0x4653552c2f65a,0x139dae79db1870a9,0,0,0]:=
 uel _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
private theorem cof1:affineMoments 1048575 1523 8488 8488=![11771704,54286492938,0,0xca3b93a8550a6a,0x119fd6a45b34e51867,0,0,0]:=by
 apply udB 1048575 1523 8488 1524 3482 0 1523 0 1524 0 0 (by decide +kernel) _ _ cof0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cof:affineMoments 1048575 1523 8488 10012=![12932992,64732859650,589354168,0xf125ff72ec7bfc,0x16f9771d0757cf8a18,0x4f53f2b6f59ce0e1,5451379150560,448940972576]:=by
 apply udB 1048575 1523 8488 8488 762 0 1523 1 1523 2 (-2) (by decide +kernel) _ _ cof1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem L0:rankKerD 2818 1523=9421006893/\localMoment 2818 1523=22955826101055:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L1:rankKerD 2819 1523=9428435860/\localMoment 2819 1523=22980032452855:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L2:rankKerD 2820 1523=9435867874/\localMoment 2820 1523=23004255983641:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L3:rankKerD 2820 1524=9440685940/\localMoment 2820 1524=23019799564965:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L4:rankKerD 3470 1523=14911345999/\localMoment 3470 1523=42664411093691:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L5:rankKerD 3472 1524=14938107722/\localMoment 3472 1524=42766329827033:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L6:rankKerD 3488 1523=15081293188/\localMoment 3488 1523=43328258770805:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L7:rankKerD 3491 1524=15117744514/\localMoment 3491 1524=43468526141815:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L8:rankKerD 3529 1523=15472080465/\localMoment 3529 1523=44866121743395:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem L9:rankKerD 3531 1524=15499525054/\localMoment 3531 1524=44972004521655:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment affineMoments in
theorem pass (q:ℕ) (hq:q=1\/q=2) (x:Counts) (nn:x.Nonneg)
 (hx:plan.capX x<=plan.mx) (h1:0<=plan.w1 x) (h2:0<=plan.w2 x)
 (hp:0 < minorant x):plan.Pass q x:=by
 obtain ⟨ht,hn,hm,hv,hz,he,hU,hD⟩:=nn
 unfold minorant at hp
 refine ⟨hx,h1,h2,?_,?_,?_⟩
 all_goals
  clear hx h1 h2
  rcases hq with rfl | rfl <;>
   norm_num [Sharp.margin,Sharp.W,Sharp.capX,Sharp.debt,Sharp.thin,Sharp.outer,Sharp.offset,
    Plan.sourcePart,Plan.cofactorPart,Plan.part,Plan.groupedDebt,Plan.affineWeight,Plan.localCost,
    plan,feeRows,src,cof,L0.1,L0.2,L1.1,L1.2,L2.1,L2.2,L3.1,L3.2,L4.1,L4.2,L5.1,L5.2,L6.1,L6.2,L7.1,L7.2,L8.1,L8.2,L9.1,L9.2] <;>
   ring_nf at hp ⊢ <;> omega
end newsharp_6d7d2435cf
structure Inputs where
 u₀ : I->K
 u₁ : I->K
 q:ℕ
 hq:q=1\/q=2
 f:Model u₀ u₁ q
 window:ResidualWindow f
 kcap : ∀ i,f.k i ≤ 3
 d:K[X][X]
 red:IsReduced ((f.F.coeff 1).coeff 4) d
 S:Finset K
 P:K->K[X]
 Az:K->Finset I
 native : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z))
 gap : ∀ z ∈ S,G_val f.WF f.k (Az z) < 82301
 hE:K[X][X]
 gate:uiU.Gate f.F hE (mixed q f.F)
 safe : ∀ z ∈ S,uiU.Clear BinaryIRSProfile.domain f.F hE z
def Inputs.counts (b:Inputs):Counts:=
 ⟨(b.f.WF:ℤ)-5242874,count b.f.k 0,count b.f.k 1,count b.f.k 3,
  b.d.natDegree,exceptionalCount b.f,(udc b.f).card,b.hE.natDegree⟩
abbrev Inputs.Paid (b:Inputs):=
 FamilyPayment b.u₀ b.u₁ b.q b.S b.P b.Az (5936200000000000000*b.q+2097152*(42*b.q))
theorem Inputs.nonneg (b:Inputs):b.counts.Nonneg:=by
 have:=b.window.lower
 simp only [Counts.Nonneg,Inputs.counts]
 omega
namespace Sharp
variable (a : Sharp)
private theorem seed (v:a.Valid) {q H h:ℕ} (ht:H<=42*q) (hh:h+5*q<=H) :
 H<=a.p.T*q/\q*(a.p.J+a.p.s)+h*a.p.s<=a.p.T*q+1/\
 q*(a.p.J-4+(a.p.s-1))+h*(a.p.s-1)<=a.p.T*q-H+1/\
 q*(a.p.J+4*a.p.s)<=a.p.T*q+a.p.s*H+1/\
 q*(a.p.s+2*(a.p.b+a.p.r+a.p.u+a.c))<=a.p.T*q-H+1:=by
 have u:=Nat.mul_le_mul_right q v.seed
 have t:=Nat.mul_le_mul_right a.p.s (show h<=37*q by omega)
 have m:=Nat.mul_le_mul_left h (Nat.sub_le a.p.s 1)
 have n:=Nat.mul_le_mul_left q (show a.p.J-4+(a.p.s-1)<=a.p.J+a.p.s by omega)
 ring_nf at u t m n ⊢
 refine ⟨?_,?_,?_,?_,?_⟩ <;> omega
def weight (r v U D:ℕ):=2*(a.p.b*1476740+a.p.r*r+a.p.u*v+a.c*U)-1+2*a.g*D
private theorem weightEq (hp:a.Valid) (r v U D:ℕ) :
 (a.weight r v U D:ℤ)=2*(a.p.b*1476740+a.p.r*(r:ℤ)+a.p.u*v)-1+(2*a.c*U+2*a.g*D):=by
 have h:1<=2*(a.p.b*1476740+a.p.r*r+a.p.u*v+a.c*U):=by have:=hp.base;omega
 unfold weight
 push_cast [Nat.cast_sub h]
 ring
private theorem bounds (hp:a.Valid) (r v U D wf:ℕ)
 (hi:wf<=5669630) (nr:r<=2097152) (nt:v<=95500)
 (hx:2*a.c*U+2*a.g*D<=a.mx) :
 wf<=a.weight r v U D/\
 a.weight r v U D+(a.p.J+a.p.s-4)*427000 < 2*a.bw/\
 a.weight r v U D+a.p.s*(wf-1048574)<=a.p.W+2*a.p.r*r:=by
 have hr:=Nat.mul_le_mul_left a.p.r nr
 have ht:=Nat.mul_le_mul_left a.p.u nt
 have hw:=Nat.mul_le_mul_left a.p.s (show wf-1048574<=4621300 by omega)
 have hb:=hp.base
 have hg:=hp.gate
 have hm:=hp.maxW
 unfold weight
 simp only [mul_assoc] at hx ⊢
 refine ⟨?_,?_,?_⟩
 ·clear * - hi hb;omega
 ·clear * - hr ht hx hb hg;omega
 ·clear * - ht hw hx hb hm;omega
private theorem widths (hp:a.Valid) (x:Counts) (W wf z:ℕ)
 (eq:(W:ℤ)=a.W x) (t:x.t=wf-(5242874:ℤ)) (hz:x.z=z)
 (w:wf<=W) (u:0<=a.w1 x) (v:0<=a.w2 x) :
 1048575*(a.p.J+a.p.s)+z*a.p.s<=W/\
 1048575*(a.p.J-4+(a.p.s-1))+z*(a.p.s-1)<=W-wf:=by
 have s:=hp.depth
 have j:=hp.degree
 unfold w2 w1 at v
 unfold w1 at u
 rw [<- eq,hz,t] at v
 rw [<- eq,hz] at u
 zify [show 1<=a.p.s by omega,show 4<=a.p.J by omega,w]
 ring_nf at u v ⊢
 constructor <;> omega
open uu8 (ugn nr_eq_aux uoc excTwo ud4 three_mem)
variable {u₀ u₁ : I → K} {q:ℕ}
private def m (f:Model u₀ u₁ q) (i:I):=
 a.p.b+(if i ∈ regular f then a.p.r else 0)+(if i ∈ three f then a.p.u else 0)+
 (if i ∈ udc f then a.c else 0)
private def miss (f:Model u₀ u₁ q) (i:I):=
 (if i ∈ regular f then a.p.r else 0)+(if i ∈ udc f then a.c else 0)
private theorem debtEq (hp:a.Valid) (f:Model u₀ u₁ q) (H D:ℕ) (kcap : ∀ i,f.k i ≤ 3)
 (x:Counts) (n:x.n=count f.k 0) (m1:x.m=count f.k 1)
 (v:x.v=count f.k 3) (e:x.e=exceptionalCount f)
 (u:x.U=(udc f).card) (d:x.D=D) :
 let T:=a.p.T*q
 a.debt q H x=(∑ i,a.p.localCost q T H (a.m f i) (f.k i)) +
 (regular f).card*((feeRows (a.p.b+a.p.r) a.p.s a.p.r a.p.J:ℤ)*((T:ℤ)+a.p.s*H+1)-a.p.refund*q) +
 (udc f).card*a.thin T H+a.outer q D:=by
 let l:=a.p.localCost q (a.p.T*q) H
 let p:=a.p
 have term (i:I):l (a.m f i) (f.k i)=
  (if f.k i=0 then l p.b 0 else 0)+(if f.k i=1 then l p.b 1 else 0)+
  (if i ∈ excTwo f then l p.b 2 else 0)+
  (if i ∈ udc f then l (p.b+a.c) 2-l p.b 2 else 0)+
  (if i ∈ regular f then l (p.b+p.r) 2 else 0)+
  (if i ∈ three f then l (p.b+p.u) 3 else 0):=by
  by_cases t:i ∈ udc f
  ·obtain ⟨hk,he⟩:=(Finset.mem_filter.mp (uoc f t)).2
   simp [m,p,t,regular,three,excTwo,hk,he]
  have hk:=kcap i
  interval_cases h:f.k i <;> by_cases he:exceptional f i <;>
   simp [m,p,t,regular,three,excTwo,h,he]
 obtain ⟨part,h3⟩:=ugn f kcap
 dsimp only [p,l] at term
 simp only [term,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,ud4,h3]
 unfold debt Plan.groupedDebt
 rw [n,m1,v,e,u,d,<- nr_eq_aux part]
 simp only [hp.plain,hp.tail.1,hp.tail.2,add_zero,count,Nat.cast_zero]
 ring
private theorem many (hp:a.Valid) (f:Model u₀ u₁ q) (Az:Finset I) (D:ℕ)
 (size:A<=Az.card) (forced:three f ⊆ Az) :
 a.weight (regular f).card (three f).card (udc f).card D <
 2*a.g*D + ∑ i,if i ∈ Az then 2*a.m f i else 2*a.miss f i:=by
 have term (i:I):(if i ∈ Az then 2*a.m f i else 2*a.miss f i)=
  (if i ∈ Az then 2*a.p.b else 0)+(if i ∈ regular f then 2*a.p.r else 0)+
  (if i ∈ three f then 2*a.p.u else 0)+(if i ∈ udc f then 2*a.c else 0):=by
  by_cases h:i ∈ Az
  ·simp [h,m,mul_add,mul_ite]
  ·have t:i ∉ three f:=fun u => h (forced u)
   simp [h,t,miss,mul_add,mul_ite]
 simp only [term,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 change 1476740<=Az.card at size
 have h:=Nat.mul_le_mul_left a.p.b size
 have b:=hp.base
 unfold weight
 ring_nf at h ⊢
 omega
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (a.p.b+r+t+e) k a.p.s<=l+2*r):
 (2*a.p.b:ℤ)+2*(t:ℤ)+2*(e:ℤ)+a.p.s*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq ⊢<;>omega
private theorem ufv (hp:a.Valid) {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) {D:ℕ} (hx:2*a.c*(udc f).card+2*a.g*D≤a.mx)
 (wt:ubm Q wY+2*a.p.r*(regular f).card<=a.weight (regular f).card (three f).card (udc f).card D+a.p.s*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (a.m f i) (f.k i) a.p.s<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*a.p.r else 0))
 (gapHi:G_val f.WF f.k Az<82301):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(a.p.b:ℤ)*((Az.card:ℤ)-(A:ℤ))<=a.p.D:=by
 classical
 have site (i:I):
  (2*a.p.b:ℤ)+(if i∈three f then (2*a.p.u:ℤ) else 0)+(if i∈udc f then (2*a.c:ℤ) else 0)+a.p.s*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=a.order_at (f.k i) (if i∈regular f then a.p.r else 0) (if i∈three f then a.p.u else 0)
   (if i∈udc f then a.c else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [m,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (uu8.charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:=Int.ofNat_le.mpr wt
 have hwf:=f.lower
 rw[hw] at hwf wI
 simp only [Nat.cast_add,a.weightEq hp] at wI
 push_cast [Nat.cast_sub hwf] at wI
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82300:=by omega
 have g:=mul_le_mul_of_nonneg_left hG (Int.natCast_nonneg a.p.s)
 have fit:=mul_nonneg (Int.natCast_nonneg a.c) (Int.natCast_nonneg (Az ∩ udc f).card)
 have hd:=hp.maxD
 zify at hd hx
 rw[show A=1476740 from rfl]
 push_cast at sumL ⊢
 clear * - wI sumL g fit hd hx
 ring_nf at wI sumL g fit hd hx ⊢
 omega
private theorem regularCost (hp:a.Valid) (q T H:ℕ) (hc:q*(a.p.J+4*a.p.s)<=T+a.p.s*H+1):
 (Fintype.card (ubo.TightTests (a.p.b+a.p.r) a.p.s a.p.r a.p.J q (T+a.p.s*H)):ℤ)=
 (feeRows (a.p.b+a.p.r) a.p.s a.p.r a.p.J:ℤ)*((T:ℤ)+a.p.s*H+1)-a.p.refund*q:=by
 have ct:=ubo.uvV (a.p.b+a.p.r) a.p.s a.p.r a.p.J q (T+a.p.s*H) hp.room (by omega) hc
 rw[hp.refund] at ct
 generalize Fintype.card (ubo.TightTests (a.p.b+a.p.r) a.p.s a.p.r a.p.J q (T+a.p.s*H))=nn at ct ⊢
 change 6*nn+q*(6*a.p.refund)=6*(feeRows (a.p.b+a.p.r) a.p.s a.p.r a.p.J*(T+a.p.s*H+1)) at ct
 zify at ct
 ring_nf at ct ⊢
 omega
private theorem balance {s c l r f t e g h n m b:ℤ}
 (p:0<s-c-2*(l-r+f+t+e)) (u:s<=2*g) (v:2*h<=c) (w:n-m<=t) (y:b<=e):
 l+f+n+b+h<g+r+m:=by omega
theorem pay (hp:a.Valid) (b:Inputs) (w:CapWitness)
 (price:uhe.allowance a.p.b (a.p.J+4*a.p.s) a.p.W a.p.D b.q ((a.p.T+a.p.s*42)*b.q)
  (5936200000000000000*b.q) w=true)
 (pass:a.Pass b.q b.counts):b.Paid:=by
 rcases b with ⟨u₀,u₁,q,hq,f,win,kcap,d,red,S,P,Az,native,gap,hE,gate,safe⟩
 let p:=a.p
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=p.T*q
 let N:=(p.T+a.offset)*q+1
 let W:=a.weight (regular f).card (three f).card (udc f).card hE.natDegree
 let x:Counts:=⟨(f.WF:ℤ)-5242874,count f.k 0,count f.k 1,count f.k 3,
  d.natDegree,exceptionalCount f,(udc f).card,hE.natDegree⟩
 change a.Pass q x at pass
 have height:H<=42*q:=win.height
 have hi:=win.weightCap
 have seedD:=ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red
 obtain ⟨hT,sr,cr,hc,localBound⟩:=a.seed hp height seedD.2.2
 have hd:5<=p.J:=hp.degree
 have hs:2<=p.s:=hp.depth
 obtain ⟨part,h3⟩:=ugn f kcap
 have nr:(regular f).card<=2097152:=by omega
 have nt:(three f).card<=95500:=by
  have ch:=win.charge
  change (uc1.exceptions f).card+3*(three f).card < 285963 at ch
  omega
 have hx:2*a.c*(udc f).card+2*a.g*hE.natDegree<=a.mx:=by
  apply Int.ofNat_le.mp
  push_cast
  exact pass.1
 obtain ⟨hw,lm,wm⟩:=a.bounds hp _ _ _ _ _ hi nr nt hx
 have eq:(W:ℤ)=a.W x:=by
  unfold W;rw [a.weightEq hp,h3]
  simp only [Sharp.W,Sharp.capX,x,Plan.affineWeight,hp.plain,<- nr_eq_aux part]
  ring
 obtain ⟨rs,rc⟩:=a.widths hp x W f.WF d.natDegree eq rfl rfl hw pass.2.1 pass.2.2.1
 have low:p.sourcePart q h W d.natDegree<=
  2*(Fintype.card (GradedSlots wY W p.s q T p.J d.natDegree h):ℤ):=by
  rw [uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  apply le_trans _ (ufl 1048575 W p.s q T p.J d.natDegree h (by decide) rs sr).1
  rw [ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega)]
  unfold Plan.sourcePart Plan.part T
  push_cast
  exact le_of_eq (by ring)
 have high:2*(Fintype.card (GradedSlots wY (W-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h):ℤ)<=
  p.cofactorPart q H h W f.WF d.natDegree:=by
  rw [uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  apply le_trans (ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h (by decide) rc cr).2
  rw [ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega)]
  change f.WF<=W at hw
  change H<=T at hT
  rw [Nat.cast_sub hw,Nat.cast_sub hT]
  unfold Plan.cofactorPart Plan.part T
  push_cast
  exact le_of_eq (by ring)
 have pos:=a.positive x hq height seedD.2.2 pass
 unfold margin at pos
 rw [<- eq,a.debtEq hp f H hE.natDegree kcap x rfl rfl rfl rfl rfl rfl,
  show x.t+5242874=(f.WF:ℤ) by dsimp [x];ring] at pos
 have localEq (i:I):p.localCost q T H (a.m f i) (f.k i)=
  (Fintype.card (Seeds (a.m f i) p.s q T):ℤ) -
  Fintype.card (Seeds (a.m f i-f.k i) (p.s-1) q (T-H)):=by
  have dep:a.m f i<=p.b+p.r+p.u+a.c:=by clear * - a f i p;unfold m p;split_ifs <;> omega
  have r1:q*(p.s+2*a.m f i)<=T+1:=
   (Nat.mul_le_mul_left q (by clear * - dep;omega:p.s+2*a.m f i<=p.s+2*(p.b+p.r+p.u+a.c))).trans
    (localBound.trans (Nat.add_le_add_right (Nat.sub_le _ _) 1))
  have r2:q*(p.s-1+2*(a.m f i-f.k i))<=T-H+1:=
   (Nat.mul_le_mul_left q (by clear * - dep;omega:p.s-1+2*(a.m f i-f.k i)<=p.s+2*(p.b+p.r+p.u+a.c))).trans localBound
  have l:=udb _ _ _ _ r1
  have r:=udb _ _ _ _ r2
  change H<=T at hT
  unfold Plan.localCost
  zify [hT] at l r
  clear * - l r
  omega
 change 0 < p.sourcePart q h W d.natDegree-p.cofactorPart q H h W f.WF d.natDegree -
  2*((∑ i,p.localCost q T H (a.m f i) (f.k i))+
   (regular f).card*((feeRows (p.b+p.r) p.s p.r p.J:ℤ)*((T:ℤ)+p.s*H+1)-p.refund*q)+
   (udc f).card*a.thin T H+a.outer q hE.natDegree) at pos
 simp only [localEq,uu8.ugg] at pos
 have rr:=a.regularCost hp q T H hc
 have td:(Fintype.card (ud2 ↥(udc f) p.s (p.J+p.s) T H (fun _=>a.c)):ℤ) -
  Fintype.card (ud7 ↥(udc f) p.s (p.J+p.s) T H (fun _=>a.c) (fun _=>1))<=
  (udc f).card*a.thin T H:=by
  unfold thin
  apply uu8.u82 p.s (p.J+p.s) (by omega) _ T H hT a.c _ _ rfl
  push_cast
  rfl
 have extCost:(Module.finrank K (uiU.Batch hE p.s a.g a.bw N H):ℤ)<=a.outer q hE.natDegree:=by
  have l:=(uiU.zCq gate.ht gate.hn p.s a.g a.bw N).trans
   (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2*a.g) height)) _))
  unfold outer
  exact_mod_cast l
 obtain ⟨r,mem,onto⟩:=uu8.uex (regular f)
 let e : ↥(udc f)->I:=Subtype.val
 have reg (i:I) (hi:i∈regular f):a.m f i=p.b+p.r/\a.miss f i=p.r:=by
  have h:=(Finset.mem_filter.mp hi).2
  have ne:i ∉ udc f:=fun t => h.2 (Finset.mem_filter.mp (uoc f t)).2.2
  simp [m,miss,hi,ne,three,h.1,p]
 have cover (i:I) (hi:i∈regular f) : ∃ j,r j=i/\p.r=p.r:=
  (onto i hi).imp fun _ h => ⟨h,rfl⟩
 have mark (i:I) (hn:a.miss f i≠0) :
  (∃ j,r j=i/\p.r=a.miss f i)\/(∃ j,e j=i/\a.c=a.miss f i):=by
  by_cases hr:i ∈ regular f
  ·exact .inl ((onto i hr).imp fun _ h => ⟨h,(reg i hr).2.symm⟩)
  by_cases he:i ∈ udc f
  ·exact .inr ⟨⟨i,he⟩,rfl,by simp [miss,hr,he]⟩
  simp [miss,hr,he] at hn
 choose er er5 L Ln Lb Lf using fun i : ↥(udc f) => uxN f le_rfl (e i) i.property
 have ln:T+(p.J+p.s-4)*H < N:=by
  have l:=Nat.mul_le_mul_left (p.J+p.s-4) height
  unfold N T offset
  dsimp only [p] at l ⊢
  ring_nf at l ⊢
  omega
 have cap:wdeg wY f.F<=427000+5*wY:=by rw [f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uda.sharpResultant
  (J:=p.J) (JB:=p.J+p.s) (W:=W) (bd:=a.g) (by decide:1<wY) (by omega)
  (show H<=T from hT) le_rfl (by omega)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) p.r f.k (a.m f) (a.miss f)
  (fun _=>p.r) (fun _=>a.c) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 seedD.1 (fun j=>(uu8.ueH f _ (mem j)).1) (fun j=>(uu8.ueH f _ (mem j)).2.1)
  L (fun _=>1) (fun _=>by omega) Ln er5 Lb Lf
  (fun j=>(uu8.exc_site f (e j) j.property).2.1) gate cap lm ln (by
   rw [uu8.ugx (fun j=>a.m f (r j)) _ _ _ _ _ (fun j=>(reg _ (mem j)).1),
    uu8.ugk (congrArg (W - ·) f.fw) _ _ _ _ _ _ _]
   apply Int.ofNat_lt.mp
   push_cast
   rw [rr]
   push_cast at pos td
   exact balance pos low high td extCost)
 rw [Fintype.card_fin] at ec
 have exc:=ec.trans (Nat.mul_le_mul nr height)
 have upper (j i:ℕ):((Q.coeff j).coeff i).natDegree<=(p.T+p.s*42)*q:=by
  apply (sc j i).trans
  unfold T
  rw [add_mul,mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ height) _
 have qw:ubm Q wY<=p.W:=by
  have v:=wt.trans wm
  exact Nat.le_of_add_le_add_right v
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz
  intro i hi
  rw [<- dz.fitSet]
  apply dz.forcedFits i
  rw [dz.orders]
  exact three_mem f hi
 have roots : ∀ z ∈ S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz
  obtain ⟨hzS,hzE⟩:=Finset.mem_sdiff.mp hz
  obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw [<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw [ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  exact capQ z hzE (safe z hzS) _ _ pd root fit
   (a.many hp f _ _ (dz.fitSet ▸ dz.D.hAz_card) (forced z hzS))
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q p.b (p.J+4*p.s) ((p.T+p.s*42)*q) p.W p.D w price proper qcap upper qw roots
   (fun z hz => a.ufv hp kcap (forced z (Finset.mem_sdiff.mp hz).1) hx wt ordQ (gap z (Finset.mem_sdiff.mp hz).1))
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases h:z ∈ E
  ·exact Finset.mem_union_left _ h
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,h⟩⟩)
 ·rw [Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end Sharp
def wallCounts (x:ujG.Wall77.Point):Counts:=
 ⟨x.t,x.n0,x.n1,x.v,x.z,x.E,x.x20,x.degreeGate⟩
def scalarCounts (x:ucl.Scalar77.Point):Counts:=
 ⟨x.x1,x.x4,x.x5,x.x6,x.z,x.x7,x.x20,x.degreeGate⟩
namespace newsharp_c2425ea71b
theorem pay (b:Inputs) (hx:plan.capX b.counts<=plan.mx)
 (h1:0<=plan.w1 b.counts) (h2:0<=plan.w2 b.counts)
 (pos:0 < minorant b.counts):b.Paid:=
 plan.pay valid b (witness b.q) (priced b.q b.hq)
  (pass b.q b.hq _ b.nonneg hx h1 h2 pos)
theorem of_unpaid (b:Inputs) {x:ujG.Wall77.Point}
 (eq:b.counts=wallCounts x) (no : ¬ b.Paid):ujG.Wall77.newsharp_c2425ea71b x:=by
 apply ujG.Wall77.newsharp_c2425ea71b_of_guard
 intro hx h1 h2
 by_contra fail
 apply no
 apply pay
 all_goals rw [eq];norm_num [wallCounts,plan,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,
  Plan.affineWeight,minorant] <;> omega
end newsharp_c2425ea71b
namespace newsharp_348f13585f
theorem pay (b:Inputs) (hx:plan.capX b.counts<=plan.mx)
 (h1:0<=plan.w1 b.counts) (h2:0<=plan.w2 b.counts)
 (pos:0 < minorant b.counts):b.Paid:=
 plan.pay valid b (witness b.q) (priced b.q b.hq)
  (pass b.q b.hq _ b.nonneg hx h1 h2 pos)
theorem of_unpaid (b:Inputs) {x:ujG.Wall77.Point}
 (eq:b.counts=wallCounts x) (no : ¬ b.Paid):ujG.Wall77.newsharp_348f13585f x:=by
 apply ujG.Wall77.newsharp_348f13585f_of_guard
 intro hx h1 h2
 by_contra fail
 apply no
 apply pay
 all_goals rw [eq];norm_num [wallCounts,plan,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,
  Plan.affineWeight,minorant] <;> omega
end newsharp_348f13585f
namespace newsharp_1d6dfb8eb9
theorem pay (b:Inputs) (hx:plan.capX b.counts<=plan.mx)
 (h1:0<=plan.w1 b.counts) (h2:0<=plan.w2 b.counts)
 (pos:0 < minorant b.counts):b.Paid:=
 plan.pay valid b (witness b.q) (priced b.q b.hq)
  (pass b.q b.hq _ b.nonneg hx h1 h2 pos)
theorem of_unpaid (b:Inputs) {x:ucl.Scalar77.Point}
 (eq:b.counts=scalarCounts x) (no : ¬ b.Paid):ucl.Scalar77.newsharp_1d6dfb8eb9 x:=by
 apply ucl.Scalar77.newsharp_1d6dfb8eb9_of_guard
 intro hx h1 h2
 by_contra fail
 apply no
 apply pay
 all_goals rw [eq];norm_num [scalarCounts,plan,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,
  Plan.affineWeight,minorant] <;> omega
end newsharp_1d6dfb8eb9
namespace newsharp_6d7d2435cf
theorem pay (b:Inputs) (hx:plan.capX b.counts<=plan.mx)
 (h1:0<=plan.w1 b.counts) (h2:0<=plan.w2 b.counts)
 (pos:0 < minorant b.counts):b.Paid:=
 plan.pay valid b (witness b.q) (priced b.q b.hq)
  (pass b.q b.hq _ b.nonneg hx h1 h2 pos)
theorem of_unpaid (b:Inputs) {x:ucl.Scalar77.Point}
 (eq:b.counts=scalarCounts x) (no : ¬ b.Paid):ucl.Scalar77.newsharp_6d7d2435cf x:=by
 apply ucl.Scalar77.newsharp_6d7d2435cf_of_guard
 intro hx h1 h2
 by_contra fail
 apply no
 apply pay
 all_goals rw [eq];norm_num [scalarCounts,plan,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,
  Plan.affineWeight,minorant] <;> omega
end newsharp_6d7d2435cf
end P6NewSharp77
end ProximityPrize.SubmissionBinaryLower
