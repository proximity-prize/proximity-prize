import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
section ProofsFourTight69
/- The regular equations only use coefficients through T + s H − q j in the j-th shifted slice. -/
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
theorem uCPO {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth regularPrimary:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s≤2*l+j → j≤ J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)→ K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ExceptionalColumns B s JB T H exceptionalDepth db→ K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)→ K) :=
  LinearMap.pi (fun i =>
   (ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i) :=
  (ug8.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth→ K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
  uAHy (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
 have unique:∀ u,rows u=0 → out u=0 → u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (gradedNative d w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.tests (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.unique_aux (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)→ ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)→ K)×(ExceptionalRows B s JB T H exceptionalDepth→ K)))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)→ K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 obtain ⟨co,inj⟩:=uAFj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAEv rows out _ co inj unique sz
 let U':=gradedNative d w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAFk dn dp w W s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 ·exact uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact ubo.uAms F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T:=by
   rcases hJB with h | h
   ·exact (uAW8 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact (uBGB dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact ug8.detects (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem uCPS {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)) :=
 uCPO hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
  (fun r => primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
  cap fdeg ord exactOrd a L db hd hLne ha hL surplus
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
private theorem uCIZ (n:ℕ) (h:n≤5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[←map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem u7V {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree≤ q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E→ Fibre K) (db:E→ℕ)
  (hd: ∀ i,db i≤ JB) (hLne: ∀ i,L i≠0)
  (er5: ∀ i,er i≤5) (hL: ∀ i,Bounds (L i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.TightTests (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows E s JB T H be)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E s JB T H be db)):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   ubm Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z∉excluded,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ w→evalContact (ubu F z) P=0 →
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈fits then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=uCPS hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=> uCIZ (er i) (er5 i)) hL surplus
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree≤ J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 exact urR hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests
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
private theorem uDcP:affineMoments 1048575 2750 15221 2751 = ![3785376,6939856000,0,7276956035272000,15010541061757318000,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2750 15221 15221 = ![38084111,315131142460,0,330438587082879000,3384825916090918217875,0,0,0]:=by
 apply udB 1048575 2750 15221 2751 6235 0 2750 0 2751 0 0 (by decide) _ _ uDcP
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2750 15221 15222 = ![38086861,315173000210,0,330482478069305375,3385493980795314071750,0,0,0]:=by
 rw[show (15222:ℕ)=15221+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2750 15221 17972 = ![41868111,376195442460,3468036000,394469078519307000,4419786212825409223875,60352186580620418000,57556391992000,4769416036000]:=by
 apply udB 1048575 2750 15221 15222 1375 1 2750 2 2748 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfB:affineMoments 1048575 2749 15217 2750 = ![3782625,6932290750,0,7269023307035875,14988726059107974250,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2749 15217 15218 = ![38063391,314893555228,0,330189459096710491,3381597436538612702278,0,0,0]:=by
 apply udB 1048575 2749 15217 2750 6234 0 2749 0 2750 0 0 (by decide) _ _ uBfB
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2749 15217 17966 = ![41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250]:=by
 apply udB 1048575 2749 15217 15218 1374 1 2748 2 2748 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2749 15217 17967 = ![41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250]:=by
 rw[show (17967:ℕ)=17966+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,857,11111695146,162,148,428097,8803083812,(if q=1 then 19912681806 else 35424923929),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5133 26221 28126555723 224140006 q (674236113*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5F:rankKerD 5133 2750=56533368161∧localMoment 5133 2750=250390656904918:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5E:rankKerD 5133 2749=56517351214∧localMoment 5133 2749=250297018635332:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5G:rankKerD 5134 2750=56557827670∧localMoment 5134 2750=250535627561365:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5D:rankKerD 5132 2749=56492904722∧localMoment 5132 2749=250152157140013:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6d:rankKerD 6430 2750=92880699790∧localMoment 6430 2750=489881631096565:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6c:rankKerD 6428 2749=92790099194∧localMoment 6428 2749=489246341901517:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6p:rankKerD 6533 2750=96163810061∧localMoment 6533 2750=513685424090718:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6o:rankKerD 6530 2749=96038890535∧localMoment 6530 2749=512792276262385:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
private def _cfg : UgZCore.Cfg :=
  ⟨5133, 2750, 1297, 1400, 1, 15221, 26221, 28126555723, 224140006, 674120613, 674236113, 5936200000000000000, false, 0, 3,
   ⟨true,857,11111695146,162,148,428097,8803083812,19912681806,0,0⟩, ⟨true,857,11111695146,162,148,428097,8803083812,35424923929,0,0⟩,
   41868111, 376195442460, 3468036000, 394469078519307000, 4419786212825409223875, 60352186580620418000, 57556391992000, 4769416036000,
   41841891, 375855244478, 3464254750, 394112355477298241, 4414582188091028758903, 60270037329012264875, 57478048276000, 4762483745250,
   56533368161, 250390656904918, 56517351214, 250297018635332, 56492904722, 250152157140013, 56557827670, 250535627561365, 56492904722, 250152157140013, 92880699790, 489881631096565, 92790099194, 489246341901517, 96163810061, 513685424090718, 96038890535, 512792276262385⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uA5F, uA5E, uA5D, uA5G, uA5D, uA6d, uA6c, uA6p, uA6o⟩
private theorem _aw : _cfg.checkAW 18843941325 2750 18838698450 2749 20601046407 (-2594) 206 (-2592) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8129693540686753499262) 28206105187387141 65911970577439494 32952492150522876 (-31422900232614834) 3395746773648 (-2548957549245250) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8130337295164075098946) 28206103639237174 65912330184091616 32952853566215406 (-31421130399964866) 3756600134184 (-2549085726671000) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8130852005968266863071) 28205975461811424 65912693100904116 32953216483027906 (-31421159220652366) 4119237134184 (-2548829231913250) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-16259387069315581453680) 56412210332932391 131823941057104018 65904984252163766 (-62845800418615480) 6791493542892 (-5097915094709250) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-16260674578270224653048) 56412207236632457 131824660270408262 65905707083548826 (-62842260753315544) 7513200263964 (-5098171449560750) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-16261703999878608181298) 56411950881780957 131825386104033262 65906432917173826 (-62842318394690544) 8238474263964 (-5097658460045250) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:288268*1000000≤1000000*t+2336795*n₀+1168273*n₁-1114047*n₃-90374*tau+119*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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

private theorem nz (p:K[X]) (pn:p≠0):ι p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem plus {a b:E} (bn:b≠0) (h:d a<d b):
  a+b≠0 ∧ d (a+b)=d b:=by
 by_cases az:a=0
 ·simpa only[az,zero_add] using And.intro bn (rfl:d b=d b)
 exact usV az bn h

private theorem smallPlus (a b:E) (l:ℤ) (az:0≤l) (ha:d a≤l) (hb:d b≤l):d (a+b)≤l:=by
 by_cases h:a+b=0
 ·rw[h,show d (0:E)=0 by simp[spatialDegree]]
  exact az
 exact (ukm h).trans (max_le ha hb)

private theorem smallMul (a b:E) (l:ℤ) (z:0≤l) (ha:d a+d b≤l):d (a*b)≤l:=by
 by_cases h:a=0
 ·rw[h,zero_mul,show d (0:E)=0 by simp[spatialDegree]]
  exact z
 by_cases u:b=0
 ·rw[u,mul_zero,show d (0:E)=0 by simp[spatialDegree]]
  exact z
 rwa[uc8 h u]

private theorem trunc (lam:E) (eq:lam=ι (C (Ndom.coeff 1))):
  ∃ L:E,L≠0 ∧ d L=1048576 ∧ d (δ L)≤0 ∧ ι Ndom=L^2+lam*ι X:=by
 obtain ⟨c₀,c₁,ν,_,form,_,_,mn,md,_,_,_⟩:=Ndom_decomp
 have he:Ndom.coeff 1=c₀:=C_injective (ue4.1.symm.trans md)
 let μ:K:=(frobeniusEquiv K 2).symm c₁
 have hh:μ^2=c₁:=frobeniusEquiv_symm_pow_p _ _ _
 let L:E:=(ι ν)^2+ι (C μ)*ι X
 have ff:ι Ndom=L^2+lam*ι X:=by
  rw[eq,he,form]
  dsimp only[L]
  rw[add_pow_char _ _ 2,mul_pow,←map_pow planeMap (C μ),←C_pow,hh]
  simp only[map_add,map_mul,map_pow]
  ring
 have high:d (ι Ndom)=2097152:=by rw[spatialDegree_algebraMap,udu];rfl
 have lo:d (lam*ι X)=1:=by
  rw[eq,uc8 (nz _ (C_ne_zero.mpr ue4.2.1)) (nz _ X_ne_zero),
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,natDegree_X]
  norm_num
 have ep:=plus (nz _ mn) (show d (lam*ι X)<d (ι Ndom) by omega)
 have lr:lam*ι X+ι Ndom=L^2:=by rw[ff,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 rw[lr] at ep
 have ln:L≠0:=fun h=>ep.1 (by rw[h,zero_pow (by decide)])
 rw[udA ln] at ep
 refine ⟨L,ln,by omega,?_,ff⟩
 dsimp only[L]
 rw[ufR,uhJ,ugO,
  ufU,ufU,derivative_C,derivative_X,
  map_zero,map_one,zero_mul,mul_one,zero_add,zero_add,spatialDegree_algebraMap,natDegree_C]
 simp

private theorem uBUA (A B C₀ V M R:E) (a t k:ℤ)
  (an:A≠0) (bn:B≠0) (mn:M≠0) (rn:R≠0) (ad:d A=a) (md:d M=2097152)
  (bc:d B≤2097150+t) (cc:d C₀≤4194300+t) (rd:k=a+2*d R)
  (ac:0≤a) (ah:a≤74500) (th:t≤275000) (kl: -45000≤k) (kh:k≤23100)
  (form:C₀=A*V^4+B*V^2+A*M^3*R^4):
  V≠0 ∧ 4*d V=6291456+2*k-2*a:=by
 have nn:=mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn)
 have high:d (A*M^3*R^4)=6291456+2*k-a:=by
  rw[uc8 (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn),
   uc8 an (pow_ne_zero 3 mn),udA mn,udA rn]
  omega
 have vn:V≠0:=by
  intro h
  rw[h,zero_pow (by decide),zero_pow (by decide),mul_zero,mul_zero,zero_add,zero_add] at form
  rw[form] at cc
  omega
 have left:d (A*V^4)=a+4*d V:=by rw[uc8 an (pow_ne_zero 4 vn),udA vn,ad];rfl
 have middle:d (B*V^2)≤2097150+t+2*d V:=by
  rw[uc8 bn (pow_ne_zero 2 vn),udA vn]
  omega
 refine ⟨vn,?_⟩
 rcases lt_trichotomy (4*d V) (6291456+2*k-2*a) with h|h|h
 ·have lo:=smallPlus (A*V^4) (B*V^2) (6291456+2*k-a-1) (by omega) (by omega) (by omega)
  have u:=(plus nn (show d (A*V^4+B*V^2)<d (A*M^3*R^4) by omega)).2
  rw[form] at cc
  omega
 ·exact h
 ·have lo:=smallPlus (B*V^2) (A*M^3*R^4) (a+4*d V-1) (by omega) (by omega) (by omega)
  have u:=(plus (mul_ne_zero an (pow_ne_zero 4 vn))
   (show d (B*V^2+A*M^3*R^4)<d (A*V^4) by omega)).2
  rw[form,add_assoc,add_comm (A*V^4)] at cc
  omega
/-- The derivative of the product with the leading coefficient cannot be
small when the two Wronskian summands have different degrees. -/
private theorem first (A P V H C₀:E) (a t k:ℤ)
  (an:A≠0) (pn:P≠0) (vn:V≠0)
  (ad:d A=a) (pd:d P=2097152+k) (vd:1511200≤d V)
  (cc:d C₀≤4194300+t) (h0:d H≤5242874+t)
  (th:t≤275000) (tl:194500≤t) (ah:a≤74500) (kl: -45000≤k) (al:0≤a)
  (wr:P^2*V=A*H+C₀*δ (A*V)):
  δ (A*V)≠0 ∧ 4+2*k+d V-t≤d (δ (A*V)):=by
 have high:d (P^2*V)=4194304+2*k+d V:=by
  rw[uc8 (pow_ne_zero 2 pn) vn,udA pn];omega
 have low:=smallMul A H (a+5242874+t) (by omega) (by omega)
 have nn:δ (A*V)≠0:=by
  intro h
  rw[h,mul_zero,add_zero] at wr
  rw[wr] at high
  omega
 have f:=smallMul C₀ (δ (A*V)) (4194300+t+max 0 (d (δ (A*V)))) (by omega) (by omega)
 have e:=ukm (wr ▸ mul_ne_zero (pow_ne_zero 2 pn) vn)
 rw[←wr] at e
 refine ⟨nn,?_⟩
 omega

private theorem uCNq (U Q M W L g lam:E) (a k:ℤ)
  (un:U≠0) (qn:Q≠0) (ln:L≠0) (du:δ U≠0)
  (ud:1511200≤d U) (qd:0≤d Q) (qh:d Q≤180000)
  (dd:1148018≤d (δ U)) (dh:d (δ U)≤1324000)
  (wd:d W=a+k) (ah:a≤74500) (kh:k≤23100)
  (ld:d L=1048576) (sd:d (δ L)≤0) (md:δ M=lam) (lc:d lam=0)
  (small:d (M*W+Q*U)≤2194852)
  (flat:δ W=0) (gd:δ g=0)
  (pq:δ Q≠0→0≤d (δ Q)):
  let B:=g*U^2+L*(M*W+Q*U)
  δ B≠0 ∧ 1048576+d (δ U)≤d (δ B):=by
 intro B
 have main:δ Q*U+Q*δ U≠0 ∧ d (δ U)≤d (δ Q*U+Q*δ U):=by
  have qq:=mul_ne_zero qn du
  have eq:=uc8 qn du
  by_cases q0:δ Q=0
  ·rw[q0,zero_mul,zero_add]
   exact ⟨qq,by omega⟩
  have positive:=pq q0
  have he:=uc8 q0 un
  have v:=plus (mul_ne_zero q0 un) (show d (Q*δ U)<d (δ Q*U) by omega)
  rw[add_comm]
  exact ⟨v.1,by omega⟩
 have lo:=smallMul lam W 97700 (by omega) (by omega)
 have e:=plus main.1 (show d (lam*W)<d (δ Q*U+Q*δ U) by omega)
 have hw:=uc8 ln e.1
 have small':=smallMul (δ L) (M*W+Q*U) 2194852 (by omega) (by omega)
 have v:=plus (mul_ne_zero ln e.1)
  (show d (δ L*(M*W+Q*U))<d (L*(lam*W+(δ Q*U+Q*δ U))) by omega)
 unfold B
 rw[ufR,ugO,gd,uhJ,zero_mul,mul_zero,zero_add,zero_add,
  ugO,ufR,ugO,md,flat,mul_zero,add_zero,
  ugO]
 exact ⟨v.1,by omega⟩

private theorem last (U Q M W L g lam A C₀:E) (a t k v:ℤ)
  (un:U≠0) (qn:Q≠0) (ln:L≠0) (du:δ U≠0)
  (ud:1511200≤d U) (qd:0≤d Q) (qh:d Q≤180000)
  (dd:4+2*k+v-t≤d (δ U)) (dh:d (δ U)≤1324000)
  (wd:d W=a+k) (ah:a≤74500) (kh:k≤23100) (kl: -45000≤k)
  (ld:d L=1048576) (sd:d (δ L)≤0) (md:δ M=lam) (lc:d lam=0)
  (small:d (M*W+Q*U)=2097152+k+a)
  (flat:δ W=0) (gd:δ g=0)
  (pq:δ Q≠0→0≤d (δ Q))
  (ad:d A=a) (ac:0≤a) (an:A≠0) (cc:d C₀≤4194300+t)
  (th:t≤275000) (tl:194500≤t) (vd:1511200≤v) (ve:4*v=6291456+2*k-2*a)
  (sq:(g*U^2+L*(M*W+Q*U))^2=lam*A^3*C₀+lam*ι X*(M*W+Q*U)^2):
  1048576≤3*t+4*a-5*k:=by
 let B:=g*U^2+L*(M*W+Q*U)
 obtain ⟨dn,dh'⟩:=uCNq U Q M W L g lam a k un qn ln du ud qd qh
  (by omega) dh wd ah kh ld sd md lc (by omega) flat gd pq
 have bn:B≠0:=by
  intro h
  apply dn
  change δ B=0
  rw[h,show (0:E)=0^2 by simp,uhJ]
  simp
 have derived:=ujh B dn
 have l:=smallMul lam (A^3) (3*a) (by omega) (by rw[udA an];omega)
 have ll:=smallMul (lam*A^3) C₀ (3*a+4194300+t) (by omega) (by omega)
 have lx:=smallMul lam (ι X) 1 (by omega)
  (by rw[spatialDegree_algebraMap,natDegree_X];omega)
 have hi:d ((M*W+Q*U)^2)≤2*(2097152+k+a):=by
  rw[pow_two]
  exact smallMul _ _ _ (by omega) (by omega)
 have rr:=smallMul (lam*ι X) ((M*W+Q*U)^2) (3*a+4194300+t) (by omega) (by omega)
 have res:=smallPlus _ _ (3*a+4194300+t) (by omega) ll rr
 rw[←sq,udA bn] at res
 change 1048576+d (δ U)≤d (δ B) at dh'
 omega


private theorem folded (A B C₀ V M R Q W L g lam:E)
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

/-- An extra degree constraint from the even part of the pure quartic.
The large derivative comes from the Wronskian with the constant term. -/
theorem bound {D:ubN} {s:ubh D} {p q r:K[X]}
  (data:NativePureSquareData s p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (a t k:ℤ) (ad:((D.gj 2).natDegree:ℤ)=a) (td:(D.W_F:ℤ)-5242874=t) (kd:d data.rootK=k)
  (ah:a≤74500) (tl:194500≤t) (th:t≤275000) (kl: -45000≤k) (kh:k≤23100):
  1048576≤3*t+4*a-5*k:=by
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
 have ac:0≤a:=by omega
 have an:A≠0:=nz _ D.ucc
 have mn:M≠0:=nz _ (fun h=>by have e:=udu;rw[h,natDegree_zero] at e;omega)
 have md:d M=2097152:=by dsimp only[M];rw[spatialDegree_algebraMap,udu];rfl
 have mm:δ M=lam:=by dsimp only[M,lam];rw[ufU,ue4.1]
 have ld:d lam=0:=by dsimp only[lam];rw[spatialDegree_algebraMap,natDegree_C];rfl
 have Ad:d A=a:=by dsimp only[A];rw[spatialDegree_algebraMap,ad]
 have bc:d B≤2097150+t:=by
  dsimp only[B];rw[spatialDegree_algebraMap]
  have f:=D.uh3 1
  change (D.gj 1).natDegree≤D.W_F+1-3145725 at f
  omega
 have cc:d C₀≤4194300+t:=by
  dsimp only[C₀];rw[spatialDegree_algebraMap]
  have f:=D.uh3 0
  change (D.gj 0).natDegree≤D.W_F+1-1048575 at f
  omega
 have Qn:Q≠0:=nz _ qn
 have qd:0≤d Q:=by dsimp only[Q];rw[spatialDegree_algebraMap];positivity
 have qh:d Q≤180000:=by
  have h:=data.q_degree bn qn
  dsimp only[B] at bc
  dsimp only[Q]
  rw[spatialDegree_algebraMap] at bc ⊢
  omega
 obtain ⟨γ,hγ,kform⟩:=data.root_form
 let G:=ι (C γ)
 have gn:G≠0:=nz _ (C_ne_zero.mpr (fun z=>ue4.2.1 (by rw[←hγ,z,zero_pow (by decide)])))
 have ge:G^4=lam:=by dsimp only[G,lam];rw[←map_pow,←C_pow,hγ]
 have rd:k=a+2*d data.R:=by
  change data.rootK=A*(G*data.R)^2 at kform
  rw[←kd,kform,uc8 an (pow_ne_zero _ (mul_ne_zero gn data.R_ne)),
    udA (mul_ne_zero gn data.R_ne),uc8 gn data.R_ne,Ad,
    show d G=0 by dsimp only[G];rw[spatialDegree_algebraMap,natDegree_C];rfl]
  ring
 obtain ⟨vn,ve⟩:=uBUA A B C₀ V M data.R a t k an (nz _ bn) mn data.R_ne Ad md
   bc cc rd ac ah th kl kh data.quartic
 have vd:1511200≤d V:=by omega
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
 rw[add_comm,←pEq] at pp
 have pd:d P=2097152+k:=by omega
 have hr:d (ι ((D.Pj 0).comp (X^2)))≤5242874+t:=by
  rw[spatialDegree_algebraMap,ujX]
  have z:=D.ulA 0
  change 2*(D.Pj 0).natDegree≤D.W_F-0 at z
  omega
 have wr:P^2*V=A*ι ((D.Pj 0).comp (X^2))+C₀*δ U:=by
  have h:=uy7 s 2 0
  rw[←p2,map_pow,map_add,map_mul,map_mul] at h
  dsimp only[U,A]
  rw[us8 s 2]
  exact h
 obtain ⟨du,dd⟩:=first A P V _ C₀ a t k an pp.1 vn Ad pd vd cc hr th tl ah kl ac wr
 have dh:d (δ U)≤1324000:=by
  dsimp only[U,A]
  rw[us8 s 2,spatialDegree_algebraMap,ujX]
  have z:=D.ulA 2
  change 2*(D.Pj 2).natDegree≤D.W_F-4194300 at z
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
 have pq:δ Q≠0→0≤d (δ Q):=by
  intro _
  dsimp only[Q];rw[ufU,spatialDegree_algebraMap];positivity
 apply last U Q M W L (G^2) lam A C₀ a t k (d V) un Qn ln du (by omega) qd qh dd dh wd ah kh
  kl Ld Ls mm ld sum flat (uhJ _) pq Ad ac an cc th tl vd ve
 apply folded A B C₀ V M data.R Q W L _ lam ff (by rw[←pow_mul];exact ge) data.quartic _ prod
 rw[ws,←ge]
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
 ∀ e₂ f₁:ℤ,0≤z→0≤e₂→e₂=exc→e₂≤282504→0≤f₁→(241132≤f₁∨e₂-z≤f₁)→
 2730*z+2158*(n+m+e₂)+972*v≤1017832990+14*f₁ ∧
 1076029767918+761999*z≤4000000*t+7374062*n+3669377*m-3862504*v+7115*f₁-33241*e₂
structure PureSquareRows (t n m v z exc:ℤ) where
  k : ℤ
  a : ℤ
  apos : 0≤a
  res : 10*k-2*a≤8*t-2097176
  lower : exc-n≤k
  finite : 3*a≤10*k+9*(n+m)+4*n-27*v
  parity : 3*a≤11*k+6*(n+m)+8*n-27*v
  joint : 3*a+2*z≤11*k+8*(n+m)+8*n-27*v
  den : z≤k+2*n
  cross : 1000*t+1200*(n+m)≤297500000+1090*v+68*z
  short41b : 1000*t+1278*(2*n+m)≤316745000+1210*v
  degree : a≤74500→194500≤t→t≤275000→ -45000≤k→k≤23100→1048576≤3*t+4*a-5*k

def uAQ9 (D:ubN):Prop:=
  uBCV ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (uby.denominator (D.gj 2)).natDegree (ujU D).card ∧
  Nonempty (PureSquareRows ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (uby.denominator (D.gj 2)).natDegree (ujU D).card)
private theorem uDAs {D:ubN} {s:ubh D} {p q r:K[X]}
  (data:NativePureSquareData s p q r):
  10*spatialDegree data.rootK-2*((D.gj 2).natDegree:ℤ)≤8*((D.W_F:ℤ)-5242874)-2097176:=by
 have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
 have mn:Ndom≠0:=fun z=> by have h:=udu;rw[z,natDegree_zero] at h;omega
 have a:=nz _ D.ucc
 have rr:=nz _ D.ResY_ne_zero
 have lam:=nz _ (C_ne_zero.mpr ue4.2.1)
 have e:=congrArg spatialDegree data.resultant_eq
 rw[uc8 (mul_ne_zero rr a) lam,uc8 rr a,
  uc8 (pow_ne_zero 11 (nz _ mn)) (pow_ne_zero 10 data.rootK_ne),
  udA (nz _ mn),udA data.rootK_ne,
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  spatialDegree_algebraMap,natDegree_C,udu] at e
 have lo:=D.hWF_lo
 have hi:=D.uAGZ
 change 5242875≤ D.W_F+1 at lo
 change D.ResY.natDegree≤8*D.W_F-20971500+4+(D.gj 2).natDegree at hi
 clear * - e hi lo;omega
private theorem uDAj (k a t n m v z exc:ℤ) (ht:0≤t) (hn:0≤ n) (hm:0≤ m) (hv:0≤ v)
  (apos:0≤a) (resultant:10*k-2*a≤8*t-2097176) (lower:exc-n≤k)
  (finite:3*a≤10*k+9*(n+m)+4*n-27*v)
  (parity71:3*a≤11*k+6*(n+m)+8*n-27*v) (joint72:3*a+2*z≤11*k+8*(n+m)+8*n-27*v) (den:z≤ k+2*n)
  (short:1000*t+1300*(2*n+m)≤317720000+1197*v)
  (hc:1000*t+1200*(n+m)≤297500000+1090*v+68*z)
  (degree:a≤74500→194500≤t→t≤275000→ -45000≤k→k≤23100→1048576≤3*t+4*a-5*k):
  uBCV t n m v z exc:=by
 intro e₂ f₁ sz nn eq high nf cash
 subst e₂
 rcases cash with fee|fee <;> constructor
 all_goals
  first
  | linarith
  | (by_contra! bad
     have hi:a≤74500:=by linarith
     have lo:194500≤t:=by linarith
     have th:t≤275000:=by linarith
     have kl: -45000≤k:=by linarith
     have kh:k≤23100:=by linarith
     have h:=degree hi lo th kl kh
     linarith)

theorem uDAn {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (low:LowRepresentative d)
  (geom:ujF.Geometry f)
  (s:ubh d.D) (p0:s.P0=0) (bn:d.D.gj 1≠0)
  (flat:rationalDerivative (udN d.D)=0) (cross:upf d.D):
  uAQ9 d.D:=by
 obtain ⟨p,Q,r,data,qn,_,p2,q2,r2,_,finite⟩:=
  uCWM d low geom s p0 bn flat cross
 have lower:=data.uDIL bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 have parity71:=data.uCDU bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at parity71
 have joint72:=data.uCDT bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at joint72
 have zle:=data.uCcB bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at finite
 have hlow:=d.D.hWF_lo
 norm_num[wY] at hlow
 have counts:=ueQ d (d.orders ▸ low.orderCap)
 let t:ℤ:=(d.D.W_F:ℤ)-5242874
 let a:ℤ:=(d.D.gj 2).natDegree
 let k:=spatialDegree data.rootK
 let n:ℤ:=d.D.n0
 let m:ℤ:=d.D.n1
 let v:ℤ:=d.D.n3
 let z:ℤ:=(uby.denominator (d.D.gj 2)).natDegree
 let exc:ℤ:=(ujU d.D).card
 have apos:0≤a:=Int.natCast_nonneg _
 have res:10*k-2*a≤8*t-2097176:=uDAs data
 have hc:1000*t+1200*(n+m)≤297500000+1090*v+68*z:=by
  unfold upf at cross
  unfold t n m v z
  omega
 have sh:1000*t+1300*(2*n+m)≤317720000+1197*v:=by
  unfold t n m v
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2]
  have h:=geom.short39
  clear * - h
  omega
 have sh41:1000*t+1278*(2*n+m)≤316745000+1210*v:=by
  unfold t n m v
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2]
  have h:=geom.short41b
  clear * - h
  omega
 have degree:=uAog.bound data bn qn p2 r2 a t k rfl rfl rfl
 refine ⟨uDAj k a t n m v z exc (by unfold t;omega) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) apos res lower finite parity71 joint72 zle sh hc degree,?_⟩
 exact ⟨⟨k,a,apos,res,lower,finite,parity71,joint72,zle,hc,sh41,degree⟩⟩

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

theorem ugZ {c : Cfg} (cert : Cert c) (htight : c.isTight = true) (hstep : c.excStep = 3)
    {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5667430) (_n3 : (three f).card ≤ 94168)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 81301)
    (pass : c.udx q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)) := by
  classical
  have ok := of_decide_eq_true cert.hok
  have hs1 : 1 ≤ c.s := by omega
  have hJs2 : 2 ≤ c.J + c.s := by omega
  let H := mixed q f.F; let h := seedDegree d; let T := c.aux1 * q
  obtain ⟨hT, hbud⟩ := setup_budget cert hq f window kcap hi d red pass
  simp only [htight, ↓reduceIte] at hbud
  have rr := rr_tight cert htight q H
  have td := (tail_debt_upP c hstep hJs2 (excTwo f).card T H hT).trans_eq (by rw [ud4])
  have num_surp :
      (∑ i, Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) +
       Fintype.card (ExceptionalRows (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i, Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ExceptionalColumns (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e) (fun _ => 2)) := by
    apply Int.ofNat_lt.mp; push_cast; rw [rr]; dsimp only [T, H, h] at hbud td ⊢; push_cast at hbud td ⊢; linarith only [hbud, td]
  obtain ⟨r, rmem, ronto⟩ := uex (regular f)
  obtain ⟨e, emem, eonto⟩ := uex (excTwo f)
  choose L Ln Lb Lf using fun i => exc_tail c f le_rfl (e i) (emem i)
  have facts (j : Fin (regular f).card) := ueH c f (r j) (rmem j)
  have num_full :
      (∑ i, Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (∑ j, Fintype.card (ubo.TightTests (c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H))) +
       Fintype.card (ExceptionalRows (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i, Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ExceptionalColumns (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e) (fun _ => 2)) := by
    have tc := ugxTight (fun j => c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H) (fun j => (facts j).2.2.1)
    have gc := ugk (congrArg (c.weight f - ·) f.fw) wY (c.s - 1) q (T - H) (c.J - 4) d.natDegree h
    rw [tc, gc]; exact num_surp
  have cover (i : I) (hi' : i ∈ regular f) : ∃ j, r j = i ∧ c.r = c.r := by
    obtain ⟨j, hj⟩ := ronto i hi'; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : c.missDepth f i ≠ 0) :
      (∃ j, r j = i ∧ c.r = c.missDepth f i) ∨ (∃ j, e j = i ∧ c.e = c.missDepth f i) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, (ueH c f i hr).2.2.2.symm⟩
    by_cases he : i ∈ excTwo f
    · obtain ⟨j, hj⟩ := eonto i he; exact Or.inr ⟨j, hj, (exc_site c f i he).2.2.symm⟩
    · simp [Cfg.missDepth, hr, he] at non
  have cd := (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := u7V
    (J := c.J) (JB := c.J + c.s) (by decide : 1 < wY) hs1 hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.primaryDepth f) (c.missDepth f)
    (fun _ => c.r) (fun _ => c.e) (fun _ => 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    L (fun _ => 2) (fun _ => hJs2) Ln (fun _ => by decide) Lb Lf num_full
  exact finish_ugZ cert hq f window kcap hi S P Az native gap Q E proper qcap ec sc wt ordQ capQ

theorem ugZ_zero {c : Cfg} (cert : Cert c) (htight : c.isTight = true) (he0 : c.e = 0)
    {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5667430) (_n3 : (three f).card ≤ 94168)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 81301)
    (pass : c.udx q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)) := by
  classical
  have ok := of_decide_eq_true cert.hok
  have hs1 : 1 ≤ c.s := by omega
  let H := mixed q f.F; let h := seedDegree d; let T := c.aux1 * q
  obtain ⟨hT, hbud⟩ := setup_budget cert hq f window kcap hi d red pass
  have hu1 : c.ufrV = 0 := by unfold Cfg.ufrV; rw [he0]; simp
  have hu2 : c.uf7V = 0 := by unfold Cfg.uf7V; rw [he0]; simp
  simp only [htight, ↓reduceIte, hu1, hu2, mul_zero, zero_mul, add_zero] at hbud
  have rr := rr_tight cert htight q H
  have er0 : Fintype.card (ExceptionalRows (Fin 0) c.s (c.J + c.s) T H (fun _ => 1)) = 0 := by simp [ExceptionalRows]
  have ec0 : Fintype.card (ExceptionalColumns (Fin 0) c.s (c.J + c.s) T H (fun _ => 1) (fun _ => 2)) = 0 := by simp [ExceptionalColumns]
  have num_surp :
      (∑ i, Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) +
       Fintype.card (ExceptionalRows (Fin 0) c.s (c.J + c.s) T H (fun _ => 1)) +
       Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i, Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ExceptionalColumns (Fin 0) c.s (c.J + c.s) T H (fun _ => 1) (fun _ => 2)) := by
    apply Int.ofNat_lt.mp; rw [er0, ec0]; push_cast; rw [rr]; dsimp only [T, H, h] at hbud ⊢; push_cast at hbud ⊢; linarith only [hbud]
  obtain ⟨r, rmem, ronto⟩ := uex (regular f)
  have facts (j : Fin (regular f).card) := ueH c f (r j) (rmem j)
  have num_full :
      (∑ i, Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (∑ j, Fintype.card (ubo.TightTests (c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H))) +
       Fintype.card (ExceptionalRows (Fin 0) c.s (c.J + c.s) T H (fun _ => 1)) +
       Fintype.card (GradedSlots wY (c.weight f - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i, Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ExceptionalColumns (Fin 0) c.s (c.J + c.s) T H (fun _ => 1) (fun _ => 2)) := by
    have tc := ugxTight (fun j => c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H) (fun j => (facts j).2.2.1)
    have gc := ugk (congrArg (c.weight f - ·) f.fw) wY (c.s - 1) q (T - H) (c.J - 4) d.natDegree h
    rw [tc, gc]; exact num_surp
  have cover (i : I) (hi' : i ∈ regular f) : ∃ j, r j = i ∧ c.r = c.r := by
    obtain ⟨j, hj⟩ := ronto i hi'; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : c.missDepth f i ≠ 0) :
      (∃ j, r j = i ∧ c.r = c.missDepth f i) ∨ (∃ j : Fin 0, Fin.elim0 j = i ∧ 1 = c.missDepth f i) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, (ueH c f i hr).2.2.2.symm⟩
    · simp [Cfg.missDepth, hr, he0] at non
  have cd := (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := u7V
    (J := c.J) (JB := c.J + c.s) (by decide : 1 < wY) hs1 hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r (Fin.elim0 : Fin 0 → I) (regular f) c.r f.k
    (c.primaryDepth f) (c.missDepth f) (fun _ => c.r) (fun _ => 1) (fun _ => 3) cover mark
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    (Fin.elim0 : Fin 0 → Fibre K) (fun _ => 2) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) num_full
  exact finish_ugZ cert hq f window kcap hi S P Az native gap Q E proper qcap ec sc wt ordQ capQ

end ProximityPrize.SubmissionBinaryLower.UgZ7VCore

