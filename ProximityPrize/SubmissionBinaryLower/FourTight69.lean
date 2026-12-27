import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option linter.all false
set_option Elab.async false
section ProofsFourTight69
set_option linter.all false
set_option Elab.async false
/- The regular equations only use coefficients through T + s H − q j in the j-th shifted slice. -/
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem interpolate_with_regular_depths69 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth regularPrimary:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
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
    (∑ r,Fintype.card (B6402RegularSystem.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)))+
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
    ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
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
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ B6402RegularSystem.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)→ K) :=
  LinearMap.pi (fun i =>
   (B6402RegularSystem.tight_equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i) :=
  (B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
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
  shifted_factor (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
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
   change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=B6402ExceptionalInterpolation.unique_aux (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)→ B6402RegularSystem.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)→ K)×(ExceptionalRows B s JB T H exceptionalDepth→ K)))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)→ K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 obtain ⟨co,inj⟩:=gradedBad_inj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=exists_outside_bad rows out _ co inj unique sz
 let U':=gradedNative d w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=graded_proper dn dp w W s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(gradedSource_bounds dn dp w W s q T J hw u).2.2.2.2
 have r:=reconstructed_native dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 ·exact kernel_contact primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:B6402RegularSystem.tight_equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact B6402RegularSystem.tight_tests_zero F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T:=by
   rcases hJB with h | h
   ·exact (shifted_source hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact (shifted_graded_native dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact B6402ExceptionalInterpolation.detects (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem interpolate_with_support69 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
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
    (∑ r,Fintype.card (B6402RegularSystem.TightTests (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)))+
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
    ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)) :=
 interpolate_with_regular_depths69 hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
  (fun r => primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
  cap fdeg ord exactOrd a L db hd hLne ha hL surplus
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
section
open B6402ExceptionalSystem B6402ExceptionalFibres B6402ExceptionalSupport P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem generic_power69 (n:ℕ) (h:n≤5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:B6402LocalSupport.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  B6402LocalSupport.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[←map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem interpolate_cleared69 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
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
    (∑ r:R,Fintype.card (B6402RegularSystem.TightTests (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows E s JB T H be)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E s JB T H be db)):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z∉excluded,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈fits then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=interpolate_with_support69 hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=> generic_power69 (er i) (er5 i)) hL surplus
 have gs:=(source_bounds ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree≤ J+4*s:=
  B6407GradedShear.native_resultant_cap (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 exact cleared_from_solution hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests
end
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end ProofsFourTight69

section ProofsPureBudget65
set_option linter.all false
set_option Elab.async false
section UnitCrossExtra66
namespace ProximityPrize.SubmissionBinaryLower.B66CrossExtra
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem sourcePrefix2751:affineMoments 1048575 2750 15221 2751 = ![3785376,6939856000,0,7276956035272000,15010541061757318000,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix10269:affineMoments 1048575 2750 15221 15221 = ![38084111,315131142460,0,330438587082879000,3384825916090918217875,0,0,0]:=by
 apply extendPairReceipt 1048575 2750 15221 2751 6235 0 2750 0 2751 0 0 (by decide) _ _ sourcePrefix2751
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix10270:affineMoments 1048575 2750 15221 15222 = ![38086861,315173000210,0,330482478069305375,3385493980795314071750,0,0,0]:=by
 rw[show (15222:ℕ)=15221+1 by decide,momentsNext,sourcePrefix10269]
 decide +kernel
theorem source_moments:affineMoments 1048575 2750 15221 17972 = ![41868111,376195442460,3468036000,394469078519307000,4419786212825409223875,60352186580620418000,57556391992000,4769416036000]:=by
 apply extendPairReceipt 1048575 2750 15221 15222 1375 1 2750 2 2748 2 (-2) (by decide) _ _ sourcePrefix10270
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2750:affineMoments 1048575 2749 15217 2750 = ![3782625,6932290750,0,7269023307035875,14988726059107974250,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix10266:affineMoments 1048575 2749 15217 15218 = ![38063391,314893555228,0,330189459096710491,3381597436538612702278,0,0,0]:=by
 apply extendPairReceipt 1048575 2749 15217 2750 6234 0 2749 0 2750 0 0 (by decide) _ _ cofactorPrefix2750
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix12962:affineMoments 1048575 2749 15217 17966 = ![41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250]:=by
 apply extendPairReceipt 1048575 2749 15217 15218 1374 1 2748 2 2748 2 (-2) (by decide) _ _ cofactorPrefix10266
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2749 15217 17967 = ![41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250]:=by
 rw[show (17967:ℕ)=17966+1 by decide,momentsNext,cofactorPrefix12962]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,849,10708457570,168,150,428335,8711216963,(if q=1 then 19417577381 else 34480648471),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 5133 26221 28109874663 221919186 q (681348143*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_5133_2750:rankKerD 5133 2750=56533368161∧localMoment 5133 2750=250390656904918:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5133_2749:rankKerD 5133 2749=56517351214∧localMoment 5133 2749=250297018635332:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5134_2750:rankKerD 5134 2750=56557827670∧localMoment 5134 2750=250535627561365:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5132_2749:rankKerD 5132 2749=56492904722∧localMoment 5132 2749=250152157140013:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6430_2750:rankKerD 6430 2750=92880699790∧localMoment 6430 2750=489881631096565:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6428_2749:rankKerD 6428 2749=92790099194∧localMoment 6428 2749=489246341901517:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6533_2750:rankKerD 6533 2750=96163810061∧localMoment 6533 2750=513685424090718:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6530_2749:rankKerD 6530 2749=96038890535∧localMoment 6530 2749=512792276262385:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B66CrossExtra
namespace ProximityPrize.SubmissionBinaryLower.B66CrossExtra
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,B6402ResidualGap.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):B6402ResidualGap.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold B6402ResidualGap.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
private theorem excTwo_eq_exceptions {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(B6407LabelAlphabet.exceptions f).card:=rfl
private theorem excTwo_card_eq {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem tail_col_sum:(∑ i∈Finset.range 1,((2750:ℤ)+3*i+1))=2751:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 1,((2750:ℤ)+3*i+1)*(2*(i:ℤ)+17971+5*i+1))=49440972:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 2750 17971 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 2750 17971 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(5502*((T:ℤ)+1)+49440972*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 2750 17971 T H i.val).card:ℤ)-(auxBox 2750 17971 T H 2 i.val).card)) ≤
    5502*((T:ℤ)+1)+49440972*H:=by
  have hsum:(∑ i∈Finset.range 1,((2750:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(17971+5*(i:ℤ)+1)*H)) =
    5502*((T:ℤ)+1)+49440972*H:=by
   have hsplit:(∑ i∈Finset.range 1,((2750:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(17971+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2750:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2750:ℤ)+3*i+1)*(2*(i:ℤ)+17971+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤17971+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2750:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2750 17971 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 2750 17971 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2750 17971 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 2750 17971 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(5133*A+1297*(regular f).card+1400*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 5133+(if i∈regular f then 1297 else 0)+(if i∈three f then 1400 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1297 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (20603510247:ℤ)-2594*(n₀+n₁)+(206)*n₃-2592*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2750:ℤ)*(T+1)-q*(localMoment m 2750) -
  ((rankKerD (m-k) 2749:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2749))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=681232643*q
 (W+1)*((T+1)*41868111-q*376195442460-h*3468036000) -
  (T+1)*394469078519307000+q*4419786212825409223875+h*60352186580620418000 -
  tau*((T+1)*3468036000-q*57556391992000-h*4769416036000)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=681232643*q
 (W-WF+2)*((T-H+1)*41841891-q*375855244478-h*3464254750) -
  (T-H+1)*394112355477298241+q*4414582188091028758903+h*60270037329012264875 -
  tau*((T-H+1)*3464254750-q*57478048276000-h*4762483745250)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=681232643*q
 n₀*localCost q T H 5133 0 +
 n₁*localCost q T H 5133 1 +
 nₑ*localCost q T H 5134 2 +
 nᵣ*localCost q T H 6430 2 +
 n₃*localCost q T H 6533 3 +
 nᵣ*(feeRows 6430 2750 1297 15221)*((T:ℤ)+2750*H+1) +
 nₑ*(5502*((T:ℤ)+1)+49440972*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(15221+2750)+2750*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(15221+2750-5)+2749*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤520855) (ec:E+3*n₃≤272093)
  (tight42:1000*t+1317*(n₀+n₁)≤319150000+1145*n₃) (upper:t≤421126) (ht:tau≤t)
  (row:286722*1000000≤1000000*t+2336795*n₀+1168273*n₁-1114047*n₃-90374*tau+119*E):
  AffinePassH41 q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,B6402InterpolationPrice.regularCost,
    local_5133_2750.1,local_5133_2750.2,
    local_5133_2749.1,local_5133_2749.2,
    local_5134_2750.1,local_5134_2750.2,
    local_5132_2749.1,local_5132_2749.2,
    local_6430_2750.1,local_6430_2750.2,
    local_6428_2749.1,local_6428_2749.2,
    local_6533_2750.1,local_6533_2750.2,
    local_6530_2749.1,local_6530_2749.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem raw_margin_positive_H41 (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau:ℤ) (pass:AffinePassH41 q t n₀ n₁ n₃ E tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem weight_affine (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(5133*1477060+1297*nr+1400*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(5133*1477060+1297*nr+1400*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*5133 else 0) +
    (if i∈regular f then 2*1297 else 0) +
    (if i∈three f then 2*1400 else 0) +
    (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1477060:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1477060≤a)=>
  (by omega:2*(5133*1477060+1297*r+1400*t+1*e)-1 <
   a*(2*5133)+r*(2*1297)+t*(2*1400)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (5133+r+t+e) k 2750≤l+2*r):
  (2*5133:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2750*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5664000) (h2:ne+3*nt≤272093)
  (h3:w+2*1297*nr≤2*(5133*1477060+1297*nr+1400*nt+1*ne)-1+2750*(wf-1048574)):
  w≤28109874663:=by
 omega
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5664000) (charge:(excTwo f).card+3*(three f).card≤272093)
  (wt:weightedSupportDegree Q wY+2*1297*(regular f).card≤weight f+2750*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤28109874663:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477060:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤272093)
  (wt:weightedSupportDegree Q wY+2*1297*(regular f).card≤weight f+2750*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2750≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2594 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(5133:ℤ)*((Az.card:ℤ)-(A:ℤ))≤221919186:=by
 classical
 have site (i:I):
   (10266:ℤ)+(if i∈three f then (2800:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2750*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1297 else 0) (if i∈three f then 1400 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,B6402ResidualGap.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold B6402ResidualGap.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(weightedSupportDegree Q wY:ℤ)+2594*((regular f).card:ℤ) ≤
   2*(5133*1477060+1297*((regular f).card:ℤ)+1400*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2750*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(5133*1477060+1297*(regular f).card+1400*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(5133*1477060+1297*r+1400*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5133*1477060+1297*((regular f).card:ℤ)+1400*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477060:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤80500:=by omega
 have hEC:((excTwo f).card:ℤ)≤272093:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(5133:ℤ)*((Az.card:ℤ)-(1477060:ℕ))≤(221919186:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 5133 0 +
   (count f.k 1:ℤ)*localCost q T H 5133 1 +
   (exceptionalCount f:ℤ)*localCost q T H 5134 2 +
   ((regular f).card:ℤ)*localCost q T H 6430 2 +
   (count f.k 3:ℤ)*localCost q T H 6533 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 5133 0 else 0) +
   (if i∈s1 then localCost q T H 5133 1 else 0) +
   (if i∈s2e then localCost q T H 5134 2 else 0) +
   (if i∈s2r then localCost q T H 6430 2 else 0) +
   (if i∈s3 then localCost q T H 6533 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[excTwo_card_eq];rfl
private theorem sum_int_sub {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem enum_finset (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem regular_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=6430∧missDepth f i=1297:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=exceptional_fibre f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤8079:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem partition_counts {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card≤count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r≤c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤681232643*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5664000):
  wf≤2*(5133*1477060+1297*r+1400*t+1*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(15221+2750)+h*2750≤681232643*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(15221+2750-5)+h*2749≤681232643*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤8079):
  q*(2750+2*pd)≤681232643*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤8079):
  q*(2749+2*(pd-k))≤681232643*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤681232643*q+2750*H):d≤681348143*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem card_graded_congr {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem sum_test_card48 {n b:ℕ} (a:Fin n→ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (B6402RegularSystem.Tests (a j) s v J T)) =
  n*Fintype.card (B6402RegularSystem.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem payment_of_affine_H41 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5664000) (n3:(three f).card≤90698)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=681232643*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤272093:=by
  have hc:=window.charge
  unfold B6407LabelAlphabet.charge at hc
  rw[excTwo_eq_exceptions]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1477060:=rfl
  rw[hA,h3,excTwo_card_eq];exact weight_affine (regular f).card _ _ _ _ part
 have roomS:1048575*(15221+2750)+2750*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477060:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(15221+2750-5)+2749*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(15221+2750)+h*2750≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(15221+2750-5)+h*2749≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2750 q T 15221 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2750 q T 15221 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 2750 q T 15221 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2749 q (T-H) 15217 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2749 q (T-H) 15217 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 2749 q (T-H) 15217 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2750 q T 15221 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2749 q (T-H) 15217 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2750 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2749 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2750+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(2749+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 2750 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 2749 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2749 q (T-H) 15217 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 6430 2750 1297 15221)*((T:ℤ)+2750*H+1) +
    (exceptionalCount f:ℤ)*(5502*((T:ℤ)+1)+49440972*H)) <
   rectangleDimension 1048575 (weight f) 2750 q T 15221 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.Tests 6430 2750 1297 15221 (T+2750*H)):ℤ) =
   (feeRows 6430 2750 1297 15221:ℤ)*((T:ℤ)+2750*H+1):=by
  rw[B6402RegularSystem.card_tests 6430 2750 1297 15221 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[excTwo_card_eq])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2750 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 6430 2750 1297 15221 (T+2750*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2750 17971 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2749 q (T-H) 15217 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2750 q T 15221 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2749 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2750 17971 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 obtain ⟨e,emem,eonto⟩:=enum_finset (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2750 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2750 1297 15221 (T+2750*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2750 17971 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2749 q (T-mixed q f.F) 15217 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2750 q T 15221 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2749 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2750 17971 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2750 1297 15221 (T+2750*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 6430 2750 1297 15221 (T+2750*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2749 q (T-mixed q f.F) 15217 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2749 q (T-H) 15217 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1297:ℕ)=1297:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1297=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared
  (J:=15221) (JB:=17971) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1297 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1297) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤681348143*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤272093:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤28109874663:=cleaned_weight hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (evalZContact f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold B6407Table4Common.KerD45Data.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[B6407HybridP64.eval_linePow,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (uniform_load f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(5133:ℤ)*((Az z).card-(A:ℤ))≤221919186:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5133 26221 (681348143*q) 28109874663 221919186
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.B66CrossExtra
end UnitCrossExtra66

section UnitPureBudget65
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.PureInfinity65
open Polynomial B6401Params B6407Table4Common B6407Table4NonK
open B6407TerminalResultant B6407ExteriorNative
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
 exact spatialDegree_add_of_lt az bn h

private theorem smallPlus (a b:E) (l:ℤ) (az:0≤l) (ha:d a≤l) (hb:d b≤l):d (a+b)≤l:=by
 by_cases h:a+b=0
 ·rw[h,show d (0:E)=0 by simp[spatialDegree]]
  exact az
 exact (spatialDegree_add_le h).trans (max_le ha hb)

private theorem smallMul (a b:E) (l:ℤ) (z:0≤l) (ha:d a+d b≤l):d (a*b)≤l:=by
 by_cases h:a=0
 ·rw[h,zero_mul,show d (0:E)=0 by simp[spatialDegree]]
  exact z
 by_cases u:b=0
 ·rw[u,mul_zero,show d (0:E)=0 by simp[spatialDegree]]
  exact z
 rwa[spatialDegree_mul h u]

private theorem trunc (lam:E) (eq:lam=ι (C (Ndom.coeff 1))):
  ∃ L:E,L≠0 ∧ d L=1048576 ∧ d (δ L)≤0 ∧ ι Ndom=L^2+lam*ι X:=by
 obtain ⟨c₀,c₁,ν,_,form,_,_,mn,md,_,_,_⟩:=Ndom_decomp
 have he:Ndom.coeff 1=c₀:=C_injective (locator_structure.1.symm.trans md)
 let μ:K:=(frobeniusEquiv K 2).symm c₁
 have hh:μ^2=c₁:=frobeniusEquiv_symm_pow_p _ _ _
 let L:E:=(ι ν)^2+ι (C μ)*ι X
 have ff:ι Ndom=L^2+lam*ι X:=by
  rw[eq,he,form]
  dsimp only[L]
  rw[add_pow_char _ _ 2,mul_pow,←map_pow planeMap (C μ),←C_pow,hh]
  simp only[map_add,map_mul,map_pow]
  ring
 have high:d (ι Ndom)=2097152:=by rw[spatialDegree_algebraMap,locator_degree];rfl
 have lo:d (lam*ι X)=1:=by
  rw[eq,spatialDegree_mul (nz _ (C_ne_zero.mpr locator_structure.2.1)) (nz _ X_ne_zero),
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,natDegree_X]
  norm_num
 have ep:=plus (nz _ mn) (show d (lam*ι X)<d (ι Ndom) by omega)
 have lr:lam*ι X+ι Ndom=L^2:=by rw[ff,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 rw[lr] at ep
 have ln:L≠0:=fun h=>ep.1 (by rw[h,zero_pow (by decide)])
 rw[spatialDegree_pow ln] at ep
 refine ⟨L,ln,by omega,?_,ff⟩
 dsimp only[L]
 rw[rationalDerivative_add,rationalDerivative_square,rationalDerivative_mul,
  rationalDerivative_algebraMap,rationalDerivative_algebraMap,derivative_C,derivative_X,
  map_zero,map_one,zero_mul,mul_one,zero_add,zero_add,spatialDegree_algebraMap,natDegree_C]
 simp

private theorem at_infinity (A B C₀ V M R:E) (a t k:ℤ)
  (an:A≠0) (bn:B≠0) (mn:M≠0) (rn:R≠0) (ad:d A=a) (md:d M=2097152)
  (bc:d B≤2097150+t) (cc:d C₀≤4194300+t) (rd:k=a+2*d R)
  (ac:0≤a) (ah:a≤65000) (th:t≤269800) (kl: -48835≤k) (kh:k≤18210)
  (form:C₀=A*V^4+B*V^2+A*M^3*R^4):
  V≠0 ∧ 4*d V=6291456+2*k-2*a:=by
 have nn:=mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn)
 have high:d (A*M^3*R^4)=6291456+2*k-a:=by
  rw[spatialDegree_mul (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn),
   spatialDegree_mul an (pow_ne_zero 3 mn),spatialDegree_pow mn,spatialDegree_pow rn]
  omega
 have vn:V≠0:=by
  intro h
  rw[h,zero_pow (by decide),zero_pow (by decide),mul_zero,mul_zero,zero_add,zero_add] at form
  rw[form] at cc
  omega
 have left:d (A*V^4)=a+4*d V:=by rw[spatialDegree_mul an (pow_ne_zero 4 vn),spatialDegree_pow vn,ad];rfl
 have middle:d (B*V^2)≤2097150+t+2*d V:=by
  rw[spatialDegree_mul bn (pow_ne_zero 2 vn),spatialDegree_pow vn]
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
  (th:t≤269800) (tl:188895≤t) (ah:a≤65000) (kl: -48835≤k) (al:0≤a)
  (wr:P^2*V=A*H+C₀*δ (A*V)):
  δ (A*V)≠0 ∧ 4+2*k+d V-t≤d (δ (A*V)):=by
 have high:d (P^2*V)=4194304+2*k+d V:=by
  rw[spatialDegree_mul (pow_ne_zero 2 pn) vn,spatialDegree_pow pn];omega
 have low:=smallMul A H (a+5242874+t) (by omega) (by omega)
 have nn:δ (A*V)≠0:=by
  intro h
  rw[h,mul_zero,add_zero] at wr
  rw[wr] at high
  omega
 have f:=smallMul C₀ (δ (A*V)) (4194300+t+max 0 (d (δ (A*V)))) (by omega) (by omega)
 have e:=spatialDegree_add_le (wr ▸ mul_ne_zero (pow_ne_zero 2 pn) vn)
 rw[←wr] at e
 refine ⟨nn,?_⟩
 omega

private theorem high_derivative (U Q M W L g lam:E) (a k:ℤ)
  (un:U≠0) (qn:Q≠0) (ln:L≠0) (du:δ U≠0)
  (ud:1511200≤d U) (qd:0≤d Q) (qh:d Q≤180000)
  (dd:1146000≤d (δ U)) (dh:d (δ U)≤1318400)
  (wd:d W=a+k) (ah:a≤65000) (kh:k≤18210)
  (ld:d L=1048576) (sd:d (δ L)≤0) (md:δ M=lam) (lc:d lam=0)
  (small:d (M*W+Q*U)≤2191000)
  (flat:δ W=0) (gd:δ g=0)
  (pq:δ Q≠0→0≤d (δ Q)):
  let B:=g*U^2+L*(M*W+Q*U)
  δ B≠0 ∧ 1048576+d (δ U)≤d (δ B):=by
 intro B
 have main:δ Q*U+Q*δ U≠0 ∧ d (δ U)≤d (δ Q*U+Q*δ U):=by
  have qq:=mul_ne_zero qn du
  have eq:=spatialDegree_mul qn du
  by_cases q0:δ Q=0
  ·rw[q0,zero_mul,zero_add]
   exact ⟨qq,by omega⟩
  have positive:=pq q0
  have he:=spatialDegree_mul q0 un
  have v:=plus (mul_ne_zero q0 un) (show d (Q*δ U)<d (δ Q*U) by omega)
  rw[add_comm]
  exact ⟨v.1,by omega⟩
 have lo:=smallMul lam W 94000 (by omega) (by omega)
 have e:=plus main.1 (show d (lam*W)<d (δ Q*U+Q*δ U) by omega)
 have hw:=spatialDegree_mul ln e.1
 have small':=smallMul (δ L) (M*W+Q*U) 2191000 (by omega) (by omega)
 have v:=plus (mul_ne_zero ln e.1)
  (show d (δ L*(M*W+Q*U))<d (L*(lam*W+(δ Q*U+Q*δ U))) by omega)
 unfold B
 rw[rationalDerivative_add,rationalDerivative_mul,gd,rationalDerivative_square,zero_mul,mul_zero,zero_add,zero_add,
  rationalDerivative_mul,rationalDerivative_add,rationalDerivative_mul,md,flat,mul_zero,add_zero,
  rationalDerivative_mul]
 exact ⟨v.1,by omega⟩

private theorem last (U Q M W L g lam A C₀:E) (a t k v:ℤ)
  (un:U≠0) (qn:Q≠0) (ln:L≠0) (du:δ U≠0)
  (ud:1511200≤d U) (qd:0≤d Q) (qh:d Q≤180000)
  (dd:4+2*k+v-t≤d (δ U)) (dh:d (δ U)≤1318400)
  (wd:d W=a+k) (ah:a≤65000) (kh:k≤18210) (kl: -48835≤k)
  (ld:d L=1048576) (sd:d (δ L)≤0) (md:δ M=lam) (lc:d lam=0)
  (small:d (M*W+Q*U)=2097152+k+a)
  (flat:δ W=0) (gd:δ g=0)
  (pq:δ Q≠0→0≤d (δ Q))
  (ad:d A=a) (ac:0≤a) (an:A≠0) (cc:d C₀≤4194300+t)
  (th:t≤269800) (tl:188895≤t) (vd:1511200≤v) (ve:4*v=6291456+2*k-2*a)
  (sq:(g*U^2+L*(M*W+Q*U))^2=lam*A^3*C₀+lam*ι X*(M*W+Q*U)^2):
  1048576≤3*t+4*a-5*k:=by
 let B:=g*U^2+L*(M*W+Q*U)
 obtain ⟨dn,dh'⟩:=high_derivative U Q M W L g lam a k un qn ln du ud qd qh
  (by omega) dh wd ah kh ld sd md lc (by omega) flat gd pq
 have bn:B≠0:=by
  intro h
  apply dn
  change δ B=0
  rw[h,show (0:E)=0^2 by simp,rationalDerivative_square]
  simp
 have derived:=rational_derivative_spatial_degree_le B dn
 have l:=smallMul lam (A^3) (3*a) (by omega) (by rw[spatialDegree_pow an];omega)
 have ll:=smallMul (lam*A^3) C₀ (3*a+4194300+t) (by omega) (by omega)
 have lx:=smallMul lam (ι X) 1 (by omega)
  (by rw[spatialDegree_algebraMap,natDegree_X];omega)
 have hi:d ((M*W+Q*U)^2)≤2*(2097152+k+a):=by
  rw[pow_two]
  exact smallMul _ _ _ (by omega) (by omega)
 have rr:=smallMul (lam*ι X) ((M*W+Q*U)^2) (3*a+4194300+t) (by omega) (by omega)
 have res:=smallPlus _ _ (3*a+4194300+t) (by omega) ll rr
 rw[←sq,spatialDegree_pow bn] at res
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
theorem bound {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (data:NativePureSquareData s p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (a t k:ℤ) (ad:((D.gj 2).natDegree:ℤ)=a) (td:(D.W_F:ℤ)-5242874=t) (kd:d data.rootK=k)
  (ah:a≤65000) (tl:188895≤t) (th:t≤269800) (kl: -48835≤k) (kh:k≤18210):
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
 have an:A≠0:=nz _ D.g2_ne_zero
 have mn:M≠0:=nz _ (fun h=>by have e:=locator_degree;rw[h,natDegree_zero] at e;omega)
 have md:d M=2097152:=by dsimp only[M];rw[spatialDegree_algebraMap,locator_degree];rfl
 have mm:δ M=lam:=by dsimp only[M,lam];rw[rationalDerivative_algebraMap,locator_structure.1]
 have ld:d lam=0:=by dsimp only[lam];rw[spatialDegree_algebraMap,natDegree_C];rfl
 have Ad:d A=a:=by dsimp only[A];rw[spatialDegree_algebraMap,ad]
 have bc:d B≤2097150+t:=by
  dsimp only[B];rw[spatialDegree_algebraMap]
  have f:=D.natDegree_gj_le 1
  change (D.gj 1).natDegree≤D.W_F+1-3145725 at f
  omega
 have cc:d C₀≤4194300+t:=by
  dsimp only[C₀];rw[spatialDegree_algebraMap]
  have f:=D.natDegree_gj_le 0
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
 have gn:G≠0:=nz _ (C_ne_zero.mpr (fun z=>locator_structure.2.1 (by rw[←hγ,z,zero_pow (by decide)])))
 have ge:G^4=lam:=by dsimp only[G,lam];rw[←map_pow,←C_pow,hγ]
 have rd:k=a+2*d data.R:=by
  change data.rootK=A*(G*data.R)^2 at kform
  rw[←kd,kform,spatialDegree_mul an (pow_ne_zero _ (mul_ne_zero gn data.R_ne)),
    spatialDegree_pow (mul_ne_zero gn data.R_ne),spatialDegree_mul gn data.R_ne,Ad,
    show d G=0 by dsimp only[G];rw[spatialDegree_algebraMap,natDegree_C];rfl]
  ring
 obtain ⟨vn,ve⟩:=at_infinity A B C₀ V M data.R a t k an (nz _ bn) mn data.R_ne Ad md
   bc cc rd ac ah th kl kh data.quartic
 have vd:1511200≤d V:=by omega
 have un:U≠0:=mul_ne_zero an vn
 have ud:d U=a+d V:=by dsimp only[U];rw[spatialDegree_mul an vn,Ad]
 have wd:d W=a+k:=by dsimp only[W];rw[spatialDegree_mul an data.rootK_ne,Ad,kd]
 have pEq:P=M*data.rootK+Q*V:=by
  have h:P^2+Q*(Q*V^2)=M^2*data.rootK^2:=by
   have e:=data.det
   rw[data.centre] at e
   exact e
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show P^2=(M*data.rootK+Q*V)^2 from ?_)).elim id
   (fun e=>e.trans (CharTwo.neg_eq _))
  rw[add_pow_char _ _ 2,mul_pow,mul_pow]
  linear_combination h-Q^2*V^2*CharTwo.two_eq_zero (R:=E)
 have high:=spatialDegree_mul mn data.rootK_ne
 have low:=spatialDegree_mul Qn vn
 have pp:=plus (mul_ne_zero mn data.rootK_ne) (show d (Q*V)<d (M*data.rootK) by omega)
 rw[add_comm,←pEq] at pp
 have pd:d P=2097152+k:=by omega
 have hr:d (ι ((D.Pj 0).comp (X^2)))≤5242874+t:=by
  rw[spatialDegree_algebraMap,natDegree_comp_X_sq]
  have z:=D.two_mul_natDegree_Pj_le 0
  change 2*(D.Pj 0).natDegree≤D.W_F-0 at z
  omega
 have wr:P^2*V=A*ι ((D.Pj 0).comp (X^2))+C₀*δ U:=by
  have h:=native_plane_wronskian_product s 2 0
  rw[←p2,map_pow,map_add,map_mul,map_mul] at h
  dsimp only[U,A]
  rw[native_plane_coefficient_derivative s 2]
  exact h
 obtain ⟨du,dd⟩:=first A P V _ C₀ a t k an pp.1 vn Ad pd vd cc hr th tl ah kl ac wr
 have dh:d (δ U)≤1318400:=by
  dsimp only[U,A]
  rw[native_plane_coefficient_derivative s 2,spatialDegree_algebraMap,natDegree_comp_X_sq]
  have z:=D.two_mul_natDegree_Pj_le 2
  change 2*(D.Pj 2).natDegree≤D.W_F-4194300 at z
  omega
 have sum:d (M*W+Q*U)=2097152+k+a:=by
  rw[show M*W+Q*U=P*A by rw[pEq];unfold W U;ring,spatialDegree_mul pp.1 an,pd,Ad]
 have ws:W=(A*(G*data.R))^2:=by
  change data.rootK=A*(G*data.R)^2 at kform
  dsimp only[W];rw[kform];ring
 have flat:δ W=0:=by rw[ws,rationalDerivative_square]
 have prod:Q^2*M=lam*(A*B):=by
  have h:=data.q_form
  unfold nativeBetaCoefficient at h
  rw[map_mul] at h
  change Q^2=lam*(A*B/M) at h
  rw[h,mul_assoc,div_mul_cancel₀ _ mn]
 obtain ⟨L,ln,Ld,Ls,ff⟩:=trunc lam rfl
 have pq:δ Q≠0→0≤d (δ Q):=by
  intro _
  dsimp only[Q];rw[rationalDerivative_algebraMap,spatialDegree_algebraMap];positivity
 apply last U Q M W L (G^2) lam A C₀ a t k (d V) un Qn ln du (by omega) qd qh dd dh wd ah kh
  kl Ld Ls mm ld sum flat (rationalDerivative_square _) pq Ad ac an cc th tl vd ve
 apply folded A B C₀ V M data.R Q W L _ lam ff (by rw[←pow_mul];exact ge) data.quartic _ prod
 rw[ws,←ge]
 ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.PureInfinity65
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.Square6430
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407ExteriorNative B6407ScaledShearPullback
open B6407NativePlace B6407TerminalResultant B6407NativeLabelAssembly B6402HardFactor
open B6407GateOrdinary B6407P0Profile
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
def pureSquareBounds64 (t n m v z exc:ℤ):Prop:=
 ∀ e₂ f₁:ℤ,0≤z→0≤e₂→e₂=exc→e₂≤272094→0≤f₁→(241132≤f₁∨e₂-z≤f₁)→
 2674*z+1904*(n+m+e₂)+302*v≤568798962+10*f₁ ∧
 1064784790674+835427*z≤4000000*t+7059220*n+3484980*m-3930095*v+5270*f₁-87046*e₂
def PureBetaObjective64 (D:KerD45Data):Prop:=
  pureSquareBounds64 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card
private theorem pure_resultant {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (data:NativePureSquareData s p q r):
  10*spatialDegree data.rootK-2*((D.gj 2).natDegree:ℤ)≤8*((D.W_F:ℤ)-5242874)-2097176:=by
 have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
 have mn:Ndom≠0:=fun z=> by have h:=locator_degree;rw[z,natDegree_zero] at h;omega
 have a:=nz _ D.g2_ne_zero
 have rr:=nz _ D.ResY_ne_zero
 have lam:=nz _ (C_ne_zero.mpr locator_structure.2.1)
 have e:=congrArg spatialDegree data.resultant_eq
 rw[spatialDegree_mul (mul_ne_zero rr a) lam,spatialDegree_mul rr a,
  spatialDegree_mul (pow_ne_zero 11 (nz _ mn)) (pow_ne_zero 10 data.rootK_ne),
  spatialDegree_pow (nz _ mn),spatialDegree_pow data.rootK_ne,
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  spatialDegree_algebraMap,natDegree_C,locator_degree] at e
 have lo:=D.hWF_lo
 have hi:=D.natDegree_ResY_le_col1
 change 5242875≤ D.W_F+1 at lo
 change D.ResY.natDegree≤8*D.W_F-20971500+4+(D.gj 2).natDegree at hi
 clear * - e hi lo;omega
private theorem pure_arithmetic (k a t n m v z exc:ℤ) (ht:0≤t) (hn:0≤ n) (hm:0≤ m) (hv:0≤ v)
  (apos:0≤a) (resultant:10*k-2*a≤8*t-2097176) (lower:exc-n≤k)
  (finite:3*a≤10*k+9*(n+m)+4*n-27*v)
  (parity71:3*a≤11*k+6*(n+m)+8*n-27*v) (joint72:3*a+2*z≤11*k+8*(n+m)+8*n-27*v) (den:z≤ k+2*n)
  (short:1000*t+1300*(2*n+m)≤315865000+1197*v)
  (hc:1000*t+1200*(n+m)≤296041000+1090*v+68*z)
  (degree:a≤65000→188895≤t→t≤269800→ -48835≤k→k≤18210→1048576≤3*t+4*a-5*k):
  pureSquareBounds64 t n m v z exc:=by
 intro e₂ f₁ sz nn eq high nf cash
 constructor
 · linarith only [resultant,finite,den,lower,short,hc,eq,hn,hm,hv,nf,sz,nn]
 by_contra! bad
 have hi:a≤65000:=by linarith
 have lo:188895≤t:=by linarith
 have th:t≤269800:=by linarith
 have kl: -48835≤k:=by linarith
 have kh:k≤18210:=by linarith
 have h:=degree hi lo th kl kh
 linarith

theorem pure_objective65 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (low:LowRepresentative d)
  (geom:B6407SmallGateOrdinary.Geometry f)
  (s:KerD45Syzygy d.D) (p0:s.P0=0) (bn:d.D.gj 1≠0)
  (flat:rationalDerivative (nativeBetaCoefficient d.D)=0) (cross:ShortCross64 d.D):
  PureBetaObjective64 d.D:=by
 obtain ⟨p,Q,r,data,qn,_,p2,q2,r2,_,finite⟩:=
  low_representative_pure_square_rows d low geom s p0 bn flat cross
 have lower:=data.root_degree_lower6430 bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 have parity71:=data.finite_degree_parity71 bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at parity71
 have joint72:=data.finite_degree_joint72 bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at joint72
 have zle:=data.odd_degree_budget6434 bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at finite
 unfold Square6430.PureBetaObjective64
 have hlow:=d.D.hWF_lo
 norm_num[wY] at hlow
 have counts:=same_counts d (d.orders ▸ low.orderCap)
 refine pure_arithmetic _ _ _ _ _ _ _ _ (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (pure_resultant data) lower finite parity71 joint72 zle ?_
  (by unfold ShortCross64 at cross; omega)
  (PureInfinity65.bound data bn qn p2 r2 _ _ _ rfl rfl rfl)
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2]
 have h:=geom.short39
 clear * - h
 omega
end ProximityPrize.SubmissionBinaryLower.Square6430
end UnitPureBudget65
end ProofsPureBudget65
