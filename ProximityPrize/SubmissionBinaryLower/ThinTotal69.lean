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
theorem uCPP {w W WF s q T H J JB:ℕ}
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
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H exceptionalDepth db)) :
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
 let C:=ud7 B s JB T H exceptionalDepth db→ K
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
 let zread (i : B) : C→ₗ[K] ut0 K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs49 K s JB T H (exceptionalDepth i) :=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ud2 B s JB T H exceptionalDepth→ K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  umH.Sharp.uAHz (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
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
    (((r:R)→ ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)→ K)×(ud2 B s JB T H exceptionalDepth→ K)))+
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
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   ·exact (uAW9 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact (uAlw dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact ug8.uAS7 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem uCPT {w W WF s q T H J JB:ℕ}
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
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)) :=
 uCPP hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
  (fun r => primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
  cap fdeg ord exactOrd a L db hd hLne ha hL bad0 surplus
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
private theorem uCIb (n:ℕ) (h:n≤5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[←map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem uAFu {w W WF s q T H J JB:ℕ}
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
  (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.TightTests (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ud2 E s JB T H be)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H be db)):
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
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=uCPT hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=> uCIb (er i) (er5 i)) hL bad0 surplus
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree≤ J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 exact urR hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests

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
private theorem u8s:affineMoments 1048575 2800 10855 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbZ:affineMoments 1048575 2800 10855 10855 = ![26479428,161320989556,0,169157121389415100,1246456749288998459300,0,0,0]:=by
 apply udB 1048575 2800 10855 2801 4027 0 2800 0 2801 0 0 (by decide) _ _ u8s
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDba:affineMoments 1048575 2800 10855 10856 = ![26482228,161351383556,0,169188991774046500,1246802702314172306300,0,0,0]:=by
 rw[show (10856:ℕ)=10855+1 by decide,momentsNext,uDbZ]
 decide +kernel
theorem ufc:affineMoments 1048575 2800 10855 13656 = ![30402228,207563609756,3660626200,217645969544377700,1819844243317355035400,47041047306237553100,44861888747200,5125791346200]:=by
 apply udB 1048575 2800 10855 10856 1400 1 2800 2 2798 2 (-2) (by decide) _ _ uDba
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u6V:affineMoments 1048575 2799 10851 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeL:affineMoments 1048575 2799 10851 10852 = ![26462974,161174847750,0,169003880779491624,1244980122376691159550,0,0,0]:=by
 apply udB 1048575 2799 10851 2800 4026 0 2799 0 2800 0 0 (by decide) _ _ u6V
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeR:affineMoments 1048575 2799 10851 13650 = ![30380174,207337091150,3656706200,217408447843151424,1817191498263069252450,46973418678605603100,44797392990000,5118474013800]:=by
 apply udB 1048575 2799 10851 10852 1399 1 2798 2 2798 2 (-2) (by decide) _ _ uBeL
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2799 10851 13651 = ![30380174,207337091150,3656706200,217408447843151424,1817191498263069252450,46973418678605603100,44797392990000,5118474013800]:=by
 rw[show (13651:ℕ)=13650+1 by decide,momentsNext,uBeR]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,720,11169554914,136,169,427836,7403226374,(if q=1 then 18570684136 else 33440848932),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 3600 22055 23735401403 231171672 q (662275339*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4L:rankKerD 3600 2800=25846188000∧localMoment 3600 2800=89680099325700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4K:rankKerD 3600 2799=25839385800∧localMoment 3600 2799=89645330500500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4J:rankKerD 3599 2799=25823148000∧localMoment 3599 2799=89572783698300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨3600,2800,1273,886,2,10855,22055,23754238815,239171375,774879541,774997141,5936200000000000000,true,128057372623,3,⟨true,745,11096842539,137,164,427841,7658776835,18753522222,0,0⟩,⟨true,745,11096842539,137,164,427841,7658776835,33678749910,0,0⟩,30402228,207563609756,3660626200,217645969544377700,1819844243317355035400,47041047306237553100,44861888747200,5125791346200,30380174,207337091150,3656706200,217408447843151424,1817191498263069252450,46973418678605603100,44797392990000,5118474013800,25846188000,89680099325700,25839385800,89645330500500,25823148000,89572783698300,25878689203,89825365754102,25839385800,89645330500500,51064365101,218618030205148,51003614844,218271410693420,42437639741,171124246490890,42362574514,170722582556532⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uA4L, uA4K, uA4J, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 14318291625 2800 14313048750 2799 15970724991 (-2546) (-774) (-2542) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6584711553239742278994) 23540767826008288 50320425517375078 25155892719182278 (-25188333602566310) 2664370313238 (-3037481592413800) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6585591073097373815272) 23540766701941850 50320792630512386 25156261033916786 (-25187197359665702) 3030314164706 (-3037616890543200) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6586114558737413111472) 23540631403812450 50321161902352386 25156630305756786 (-25187085098705702) 3399005844706 (-3037346149244400) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13169423097981993892510) 47081535621636402 100640850969810154 50311785405900154 (-50376667172626256) 5328740623084 (-6074963180907600) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13171182137697256965066) 47081533373503526 100641585196084770 50312522035369170 (-50374394686825040) 6060628326020 (-6075233777166400) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13172229108977335557466) 47081262777244726 100642323739764770 50313260579049170 (-50374170164905040) 6798011686020 (-6074692294568800) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:279781*1000000≤1000000*t+2137647*n₀+1068663*n₁-1070781*n₃-129025*tau+104*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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

theorem ugZBound77 {c : Cfg} {bound77 : ℕ} (cert : BoundedCert77 c bound77) (htight : c.isTight = true) (hstep : c.excStep = 2)
    {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5673535) (_n3 : (three f).card ≤ 97615)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, 2 * (c.e : ℤ) * (exceptionalCount f : ℤ) + (c.s : ℤ) * G_val f.WF f.k (Az z) ≤ (bound77 : ℤ))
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
  have td := (tail_debt_uti c hstep hJs2 (excTwo f).card T H hT).trans_eq (by rw [ud4])
  have num_surp :
      (∑ i, Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i, Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e) (fun _ => 2)) := by
    apply Int.ofNat_lt.mp; push_cast; rw [rr]; dsimp only [T, H, h] at hbud td ⊢; push_cast at hbud td ⊢; linarith only [hbud, td]
  obtain ⟨r, rmem, ronto⟩ := uex (regular f)
  obtain ⟨e, emem, eonto⟩ := uex (excTwo f)
  choose L Ln Lb Lf using fun i => exc_tail c f le_rfl (e i) (emem i)
  have facts (j : Fin (regular f).card) := ueH c f (r j) (rmem j)
  have num_full :
      (∑ i, Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (∑ j, Fintype.card (ubo.TightTests (c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H))) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i, Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e) (fun _ => 2)) := by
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
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := uAFu
    (J := c.J) (JB := c.J + c.s) (by decide : 1 < wY) hs1 hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.primaryDepth f) (c.missDepth f)
    (fun _ => c.r) (fun _ => c.e) (fun _ => 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    L (fun _ => 2) (fun _ => hJs2) Ln (fun _ => by decide) Lb Lf (fun j => (exc_site c f (e j) (emem j)).2.1) num_full
  exact finishBound77 cert hq f window kcap hi S P Az native gap Q E proper qcap ec sc wt ordQ capQ

theorem ugZ {c : Cfg} (cert : Cert c) (htight : c.isTight = true) (hstep : c.excStep = 2)
    {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5673535) (_n3 : (three f).card ≤ 97615)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 85001)
    (pass : c.udx q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)) := by
  exact ugZBound77 cert htight hstep hq f window kcap hi _n3 d red S P Az native (fun z hz => flatPayment77 c f window (Az z) (gap z hz)) pass

end ProximityPrize.SubmissionBinaryLower.UgZAFuCore


namespace ProximityPrize.SubmissionBinaryLower.JetTail78
open Polynomial ubi ubw ucq uck uf8 ucK ucz
open uoH ueF uda
local notation (priority := high) "X" => Polynomial.X
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
section
variable {K:Type} [Field K] [CharP K 2]
abbrev slots78 (B:Type*) (s JB T H:ℕ) (depth degree step:B→ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(inp s JB T H (degree i) (step i) j.val)
abbrev rows78 (B:Type*) (s JB T H:ℕ) (depth step:B→ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(out s JB T H (step i) j.val)
theorem limitF {w WF q H:ℕ} (hw:0< w) (x:K) (y:K[X]) (hy:y.natDegree≤ q)
  (fc:KerDIdx w WF 1 → K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (ordeg:∀ i,(F.coeff i).natDegree≤5) :
  Limit (shift (localized x y fc)) 1 5 H:=by
 have h:=native (J:=5) (T:=H) x y q hy hw fc
 have wt (e:KerDIdx w WF 1) (hn:fc e≠0):(fc e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ H:=by
  have hi:=uASr hw fc (heq ▸ height) e hn
  have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  omega
 have wy (e:KerDIdx w WF 1) (hn:fc e≠0):2*e.1.2.2.1+e.1.2.1≤5:=by
  have hc:coord F e=fc e:=heq ▸ coord_sum hw fc e
  have hc':coord F e≠0:=hc ▸ hn
  have h1:(F.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)≠0:=by
   intro hz; apply hc'; simp[coord,hz]
  exact (le_natDegree_of_ne_zero h1).trans (ordeg _)
 exact h wt wy
theorem wide {w W s q T:ℕ} (hw:1< w) (x:K) (y:K[X]) (hy:y.natDegree≤ q)
  (u:Global K w W s q T):
  Limit (shift (localSource x y u)) s (W/(w-1)) T:=by
 have h:=native (J:=W/(w-1)) (T:=T) x y q hy (by omega:0< w) (decode (width q T) u)
 have wt (e:KerDIdx w W s) (hn:decode (width q T) u e≠0):
   (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T:=by
  have hg:=u0F (fun e:KerDIdx w W s=> q*uck.grade e.1) T u e hn
  change (decode (width q T) u e).natDegree+q*uck.grade e.1≤ T at hg
  have he:2*e.1.2.2.1+e.1.2.1≤ uck.grade e.1:=by unfold uck.grade;omega
  have:=Nat.mul_le_mul_left q he;omega
 have wy (e:KerDIdx w W s) (_:decode (width q T) u e≠0):2*e.1.2.2.1+e.1.2.1≤ W/(w-1):=by
  have hh:=unw.u7P w W s hw e
  unfold uck.grade at hh;omega
 exact h wt wy
theorem graded {a:K[X][X]} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  {w W s q T J:ℕ} (hw:1< w) (x:K) (y:K[X]) (hy:y.natDegree≤ q)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→ K):
  Limit (shift (localSource x y (gradedNative a w W s q T J u))) s (J+s) T:=by
 let v:=gradedNative a w W s q T J u
 have hw0:0< w:=by omega
 have h:=native (J:=J+s) (T:=T) x y q hy hw0 (decode (width q T) v)
 have wt (e:KerDIdx w W s) (hn:decode (width q T) v e≠0):
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T:=by
  have hg:=u0F (fun e:KerDIdx w W s=> q*uck.grade e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*uck.grade e.1≤ T at hg
  have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  unfold uck.grade at hg
  omega
 have wy (e:KerDIdx w W s) (hn:decode (width q T) v e≠0):
   2*e.1.2.2.1+e.1.2.1≤ J+s:=by
  have identity:coord (gradedSource a w W s q T J u) e=decode (width q T) v e:=by
   rw[←u8S an ab w W s q T J hw u]
   change coord (∑ e',cC (decode (width q T) v e')*ucS e'.1) e=_
   exact coord_sum hw0 _ _
  by_contra! he
  apply hn
  rw[←identity]
  unfold coord
  rw[uAzc a w W s q T J hw0 u _ _ he,coeff_zero]
 exact h wt wy
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem rowsExist {w W WF s q T H J JB:ℕ}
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
  (er:B→ℕ) (L:B→ Fibre K) (db st:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (he:∀ i,er i=3 ∨ er i=4)
  (hf0:∀ i,(localized (x (bad i)) (y (bad i)) fc).coeff 0=(X:Fibre K)^(er i)*L i)
  (hspec:∀ i,special (L i) (st i)) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (rows78 B s JB T H exceptionalDepth st)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (slots78 B s JB T H exceptionalDepth db st)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s≤2*l+j → j≤ J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) ((X:Fibre K)^(er r)) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)→ K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=slots78 B s JB T H exceptionalDepth db st→ K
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
 let zread (i : B) : C→ₗ[K] Vars K s JB T H (db i) (st i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (st i) (exceptionalDepth i) :=
  (tests (bf i) (er i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](rows78 B s JB T H exceptionalDepth st→ K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r:Limit (shift (bf r)) 1 5 H :=
  limitF (by omega) _ _ (hy (bad r)) fc F heq height fdeg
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
   change tests (bf i) (er i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have h:=JetTail78.unique (bf i) (er i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hL i) et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)→ ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)→ K)×(rows78 B s JB T H exceptionalDepth st→ K)))+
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
  change tests (bf i) (er i) (L i) g (U',zread i z)=0 at e
  have gr:Limit (shift (g U')) s JB T:=by
   rcases hJB with h|h
   ·exact (wide hw (bx i) (byv i) (hy (bad i)) U').mono le_rfl h le_rfl
   ·exact (graded dn dp hw (bx i) (byv i) (hy (bad i)) u).mono le_rfl h le_rfl
  exact passes (bf i) (er i) (L i) g (U',zread i z)
   hH (hd i) (he i) (hf i) (hf0 i) (hspec i) (hL i) gr e
theorem interp {w W WF s q T H J JB:ℕ}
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
  (er:B→ℕ) (L:B→ Fibre K) (db st:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (he:∀ i,er i=3 ∨ er i=4)
  (hf0:∀ i,(localized (x (bad i)) (y (bad i)) fc).coeff 0=(X:Fibre K)^(er i)*L i)
  (hspec:∀ i,special (L i) (st i)) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (rows78 B s JB T H exceptionalDepth st)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (slots78 B s JB T H exceptionalDepth db st)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) ((X:Fibre K)^(er r)) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)) :=
 rowsExist hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
  (fun r => primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
  cap fdeg ord exactOrd er L db st hd hLne he hf0 hspec hL bad0 surplus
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
theorem capture {w W WF s q T H J JB:ℕ}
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
  (L:E→ Fibre K) (db st:E→ℕ)
  (hd: ∀ i,db i≤ JB) (hLne: ∀ i,L i≠0)
  (her:∀ i,er i=3 ∨ er i=4) (hspec:∀ i,special (L i) (st i)) (hL: ∀ i,Bounds (L i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.TightTests (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (rows78 E s JB T H be st)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (slots78 E s JB T H be db st)):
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
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=interp hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd er L db st hd hLne her exForm hspec hL bad0 surplus
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree≤ J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 exact urR hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests

end
end ProximityPrize.SubmissionBinaryLower.JetTail78
namespace ProximityPrize.SubmissionBinaryLower.JetTail78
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
open ucV ufW ukL ujb
local notation (priority := high) "X" => Polynomial.X

def rebate (c:Cfg) (T:ℕ):ℤ:= (c.e:ℤ)*(c.e-1:ℤ)*(T+1:ℤ)

def tariff (d t:ℕ) (P:Prop):Prop:=
 (d=2 ∧ t=2 ∧ ¬P) ∨ (d=2 ∧ t=1 ∧ P) ∨ (d=1 ∧ t=2 ∧ P)

private theorem triangular78 (e T:ℕ):
 (∑ i∈Finset.range e, 2*(i:ℤ)*(T+1:ℤ))=(e:ℤ)*(e-1:ℤ)*(T+1:ℤ):=by
 induction e with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring

private theorem fee78 (c:Cfg) (hstep:c.excStep=2) (hJs:2≤c.J+c.s)
 (T H:ℕ) (ht:H≤T) (d t:ℕ) (P:Prop) (fee:tariff d t P) :
 (∑ i : Fin c.e, (((out c.s (c.J+c.s) T H t i.val).card:ℤ) -
  (inp c.s (c.J+c.s) T H d t i.val).card)) + (if P then rebate c T else 0) ≤
  2*c.ufrV*((T:ℤ)+1)+c.uf7V*H:=by
 have hsum : (∑ i ∈ Finset.range c.e, ((c.s : ℤ) + 2 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * (i : ℤ) + 1) * H)) =
     2 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H := by
   have hsplit : (∑ i ∈ Finset.range c.e, ((c.s : ℤ) + 2 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * (i : ℤ) + 1) * H)) =
       (2 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range c.e, ((c.s : ℤ) + 2 * i + 1)) +
       (H : ℤ) * (∑ i ∈ Finset.range c.e, ((c.s : ℤ) + 2 * i + 1) * (2 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) := by
     rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
     apply Finset.sum_congr rfl; intro i _; ring
   have hu1 := sum_ufr c; have hu2 := sum_uf7 c; rw [hstep] at hu1 hu2
   push_cast at hu1 hu2; rw [hsplit, hu1, hu2]; ring
 have adj:(if P then rebate c T else 0)=
   ∑ i∈Finset.range c.e, if P then 2*(i:ℤ)*(T+1:ℤ) else 0:=by
  by_cases hp:P
  ·simp only[hp, ↓reduceIte,rebate,triangular78]
  ·simp[hp]
 rw[←hsum,adj,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range,
    ←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro i _
 unfold out inp
 rw[card_box,card_box]
 have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
 have h2:d≤c.J+c.s+5*i.val:=by rcases fee with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>omega
 push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
 rcases fee with ⟨rfl,rfl,hp⟩|⟨rfl,rfl,hp⟩|⟨rfl,rfl,hp⟩
 ·rw[if_neg hp,← sub_nonneg];push_cast;ring_nf;positivity
 ·rw[if_pos hp,← sub_nonneg];push_cast;ring_nf;positivity
 ·rw[if_pos hp,← sub_nonneg];push_cast;ring_nf;positivity

theorem debt78 (c:Cfg) (hstep:c.excStep=2) (hJs:2≤c.J+c.s)
 (T H:ℕ) (ht:H≤T) (B:Finset I) (P:I→Prop) (d t:B→ℕ)
 (fee:∀ i:B,tariff (d i) (t i) (P i)):
 (Fintype.card (rows78 B c.s (c.J+c.s) T H (fun _=>c.e) t):ℤ) -
 Fintype.card (slots78 B c.s (c.J+c.s) T H (fun _=>c.e) d t) +
 ((B.filter P).card:ℤ)*rebate c T ≤
 B.card*(2*c.ufrV*((T:ℤ)+1)+c.uf7V*H):=by
 have h:=Finset.sum_le_sum (s:=Finset.univ) fun i:B=>fun _=>fee78 c hstep hJs T H ht (d i) (t i) (P i) (fee i)
 have e:(∑ i:B, if P i then rebate c T else 0) = ((B.filter P).card:ℤ)*rebate c T:=by
  change (∑ i∈B.attach, if P i then rebate c T else 0)=_
  rw[Finset.sum_attach B (fun i=> if P i then rebate c T else 0),←Finset.sum_filter,
     Finset.sum_const,nsmul_eq_mul]
 simp only [rows78,slots78,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum]
 simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib,e,Finset.sum_const,
   Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_add] using h

private theorem uDh4 {R:Type*} [CommRing R] (p:R[X]) (x:R) (n k:ℕ)
  (d:p.natDegree< n):
  (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private theorem uBjz (p:K[X][X]) (x:K[X]) (de:p.natDegree≤5):
  (taylor x p).coeff 3=p.coeff 3:=by
 rw[uDh4 _ _ 6 _ (de.trans_lt (by decide))]
 have four:(4:K[X])=0:=by
  rw[show (4:K[X])=2*2 by ring,CharTwo.two_eq_zero,zero_mul]
 have ten:(10:K[X])=0:=by
  rw[show (10:K[X])=2*5 by ring,CharTwo.two_eq_zero,zero_mul]
 simp only[Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
  show Nat.choose 0 3=0 by decide,show Nat.choose 1 3=0 by decide,
  show Nat.choose 2 3=0 by decide,show Nat.choose 3 3=1 by decide,
  show Nat.choose 4 3=4 by decide,show Nat.choose 5 3=10 by decide,
  Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,four,ten,mul_zero,
  Nat.sub_self,pow_zero,mul_one,zero_add,add_zero]
def discounted {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):Prop:=
 (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 ∨
 (taylor (linePow u₀ u₁ q i) (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0

private theorem shrink78 {L:Fibre K} {H:ℕ} (b:Bounds L 0 2 H):
 Bounds L.divX 0 1 H:=by
 have h (a j k:ℕ) (n:c3 L.divX a j k≠0):c3 L a (j+1) k≠0:=by
  unfold c3 at *; rw[coeff_divX] at n; exact n
 refine ⟨fun a j k n=>?_,fun a j k n=>?_,fun a j k n=>?_⟩
 ·have:=b.slope _ _ _ (h a j k n);omega
 ·have:=b.ordinate _ _ _ (h a j k n);omega
 ·have:=b.seed _ _ _ (h a j k n);omega
private theorem even78 {L:Fibre K} {H:ℕ} (b:Bounds L 0 2 H)
 (z:L.coeff 1=0):L.derivative=0:=by
 apply Polynomial.ext
 intro i
 rw[coeff_derivative,coeff_zero]
 rcases i with _|_|i
 ·rw[z,zero_mul]
 ·rw[show ((1:ℕ):K[X][X])+1=0 by rw[Nat.cast_one,one_add_one_eq_two,CharTwo.two_eq_zero],mul_zero]
 ·have h:L.coeff (i+2+1)=0:=by
   apply Polynomial.ext;intro a
   rw[coeff_zero]
   apply Polynomial.ext;intro l
   rw[coeff_zero]
   by_contra hn
   have:=b.ordinate a (i+2+1) l hn
   omega
  rw[h,zero_mul]

theorem data78 (c:Cfg) {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
 ∃ (L:Fibre K) (d t r:ℕ),L≠0 ∧ Bounds L 0 d H ∧ (r=3∨r=4) ∧
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^r*L ∧ special L t ∧ tariff d t (discounted f i):=by
 obtain ⟨k,ex,_⟩:=exc_site c f i hi
 obtain ⟨L,n,b,e⟩:=exc_tail c f height i hi
 by_cases hp:discounted f i
 case neg=>exact ⟨L,2,2,3,n,b,.inl rfl,e,.inl rfl,.inl ⟨rfl,rfl,hp⟩⟩
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from ex,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 have cz (m:ℕ) (h:g.coeff (m+3)=0):L.coeff m=0:=by
  change p=(X:Fibre K)^3*L at e
  rw[←coeff_X_pow_mul L 3 m,←e,ep,coeff_map,h,map_zero]
 by_cases l:L.coeff 0=0
 ·have dl:(X:Fibre K)*L.divX=L:=by
   exact (commute_X L.divX).eq.trans (by simpa only[l,map_zero,add_zero] using L.divX_mul_X_add)
  have dn:L.divX≠0:=by intro h;apply n;rw[←dl,h,mul_zero]
  refine ⟨L.divX,1,2,4,dn,shrink78 b,.inr rfl,?_,.inl rfl,.inr (.inr ⟨rfl,rfl,hp⟩)⟩
  rw[e,show (4:ℕ)=3+1 by decide,pow_succ (X:Fibre K) 3,mul_assoc,dl]
 exact ⟨L,2,1,3,n,b,.inl rfl,e,.inr ⟨rfl,l, even78 b (cz 1 (by
  rcases hp with h|h
  ·exact False.elim (l (cz 0 ((uBjz _ y (natDegree_map_le.trans (f.degree 0))).trans h)))
  ·exact h))⟩,.inr (.inl ⟨rfl,rfl,hp⟩)⟩

theorem apply78 {c : Cfg} (cert : Cert c) (htight : c.isTight = true) (hstep : c.excStep = 2)
    {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5673535) (_n3 : (three f).card ≤ 97615)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 85001)
    (pass : c.udx78 (2*(((excTwo f).filter (discounted f)).card:ℤ)*rebate c (c.aux1*q)) q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)) := by
  classical
  have ok := of_decide_eq_true cert.hok
  have hs1 : 1 ≤ c.s := by omega
  have hJs2 : 2 ≤ c.J + c.s := by omega
  let H := mixed q f.F; let h := seedDegree d; let T := c.aux1 * q
  obtain ⟨hT, hbud⟩ := setup_budget78 _ cert hq f window kcap hi d red pass
  simp only [htight, ↓reduceIte] at hbud
  have rr := rr_tight cert htight q H
  let e:↥(excTwo f)→I:=Subtype.val
  have emem (i:↥(excTwo f)):e i∈excTwo f:=i.property
  have eonto (i:I) (h:i∈excTwo f):∃ j,e j=i:=⟨⟨i,h⟩,rfl⟩
  choose L db st er Ln Lb he Lf sp fee using fun i:↥(excTwo f)=> data78 c f le_rfl (e i) (emem i)
  have hd (i:↥(excTwo f)):db i≤c.J+c.s:=by
    rcases fee i with ⟨dh,_⟩|⟨dh,_⟩|⟨dh,_⟩ <;>omega
  have td := debt78 c hstep hJs2 T H hT (excTwo f) (discounted f) db st fee
  rw [ud4] at td
  have num_surp :
      (∑ i, Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) +
       Fintype.card (rows78 ↥(excTwo f) c.s (c.J + c.s) T H (fun _ => c.e) st) +
       Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i, Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (slots78 ↥(excTwo f) c.s (c.J + c.s) T H (fun _ => c.e) db st) := by
    apply Int.ofNat_lt.mp; push_cast; rw [rr]; dsimp only [T, H, h] at hbud td ⊢; push_cast at hbud td ⊢; linarith only [hbud, td]
  obtain ⟨r, rmem, ronto⟩ := uex (regular f)
  have facts (j : Fin (regular f).card) := ueH c f (r j) (rmem j)
  have num_full :
      (∑ i, Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (∑ j, Fintype.card (ubo.TightTests (c.primaryDepth f (r j)) c.s c.r c.J q (T + c.s * H))) +
       Fintype.card (rows78 ↥(excTwo f) c.s (c.J + c.s) T H (fun _ => c.e) st) +
       Fintype.card (GradedSlots wY (c.weight f - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i, Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (slots78 ↥(excTwo f) c.s (c.J + c.s) T H (fun _ => c.e) db st) := by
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
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := capture
    (J := c.J) (JB := c.J + c.s) (by decide : 1 < wY) hs1 hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.primaryDepth f) (c.missDepth f)
    (fun _ => c.r) (fun _ => c.e) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    L db st hd Ln he sp Lb Lf (fun j => (exc_site c f (e j) (emem j)).2.1) num_full
  exact finish_ugZ cert hq f window kcap hi S P Az native gap Q E proper qcap ec sc wt ordQ capQ


end ProximityPrize.SubmissionBinaryLower.JetTail78
