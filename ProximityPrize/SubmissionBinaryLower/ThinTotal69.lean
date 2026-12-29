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
 ⟨true,873,10850424774,140,143,428102,8962270659,(if q=1 then 19810598281 else 35141155080),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 3600 22055 23735401403 228205006 q (662275339*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4L:rankKerD 3600 2800=25846188000∧localMoment 3600 2800=89680099325700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4K:rankKerD 3600 2799=25839385800∧localMoment 3600 2799=89645330500500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4M:rankKerD 3601 2800=25862435801∧localMoment 3601 2800=89752712370700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4J:rankKerD 3599 2799=25823148000∧localMoment 3599 2799=89572783698300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA49:rankKerD 4880 2800=51228127840∧localMoment 4880 2800=219550410151940:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA48:rankKerD 4878 2799=51167250519∧localMoment 4878 2799=219202693355142:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4p:rankKerD 4500 2800=42735093450∧localMoment 4500 2800=172707249905400:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4o:rankKerD 4497 2799=42659706447∧localMoment 4497 2799=172302908269708:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨3600, 2800, 1280, 900, 1, 10855, 22055, 23735401403, 228205006, 662157739, 662275339, 5936200000000000000, false, 0, 3,
   ⟨true,873,10850424774,140,143,428102,8962270659,19810598281,0,0⟩, ⟨true,873,10850424774,140,143,428102,8962270659,35141155080,0,0⟩,
   30402228, 207563609756, 3660626200, 217645969544377700, 1819844243317355035400, 47041047306237553100, 44861888747200, 5125791346200,
   30380174, 207337091150, 3656706200, 217408447843151424, 1817191498263069252450, 46973418678605603100, 44797392990000, 5118474013800,
   25846188000, 89680099325700, 25839385800, 89645330500500, 25823148000, 89572783698300, 25862435801, 89752712370700, 25823148000, 89572783698300, 51228127840, 219550410151940, 51167250519, 219202693355142, 42735093450, 172707249905400, 42659706447, 172302908269708⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uA4L, uA4K, uA4J, uA4M, uA4J, uA49, uA48, uA4p, uA4o⟩
private theorem _aw : _cfg.checkAW 14318291625 2800 14313048750 2799 16001813119 (-2560) (-760) (-2558) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5602164581544703143958) 20116259867654740 43000528836023634 21496704190862034 (-21541142602809092) 1422143229482 (-2595612128573800) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5603046419527914496172) 20116258743588302 43000897980731560 21497074537167160 (-21539994842240644) 1791907133740 (-2595747426703200) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5603574414190038912372) 20116123445458902 43001269283131560 21497445839567160 (-21539884611840644) 2162919453740 (-2595476685404400) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-11204329154630024934438) 40232519704929306 86001057607107266 42993408349259666 (-43082285173085780) 2844286457260 (-5191224253227600) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-11206092830596447638866) 40232517456796430 86001795896523118 42994149041869918 (-43079989651948884) 3583814265776 (-5191494849486400) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-11207148819920696471266) 40232246860537630 86002538501323118 42994891646669918 (-43079769191148884) 4325838905776 (-5190953366888800) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:278562*1000000≤1000000*t+2137647*n₀+1068663*n₁-1070781*n₃-129025*tau+104*E):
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

theorem ugZ {c : Cfg} (cert : Cert c) (htight : c.isTight = true) (hstep : c.excStep = 2)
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
  exact finish_ugZ cert hq f window kcap hi S P Az native gap Q E proper qcap ec sc wt ordQ capQ

end ProximityPrize.SubmissionBinaryLower.UgZAFuCore

