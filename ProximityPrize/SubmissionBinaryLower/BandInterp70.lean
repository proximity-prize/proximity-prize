import ProximityPrize.SubmissionBinaryLower.HybridTests71
import ProximityPrize.SubmissionBinaryLower.BandSystem70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
open B6402PrimaryContact
theorem unique_point {s m M k J r q T T1:ℕ} (hr:1≤r)
    (f:LP) (hk:twOrdGE f k) (he:∃a b,a+b=k∧twCoeff f a b≠0)
    (hf:r<s → f.coeff 0≠0 ∧ ∀j,WtLE 1 0 0 (2*(j+1)) (f.coeff (j+1)))
    (v:Pick m (M-k) (s-1) r (J-5) q T→K)
    (hc:twOrdGE (0-f*evalV (includeV v)) M ∧
      ∀ _ : r<s, ∀i,i≤J → Bounds ((0-f*evalV (includeV v)).coeff i) (r+2*i) J T1) : v=0:=by
  let c:=decode (localWidth q T) (includeV v)
  have hprod:=twOrdGE_sub (twOrdGE_of_zero (A:=Polynomial K) M) hc.1
  rw[sub_sub_cancel (G:=LocalPoly (Polynomial K))] at hprod
  have hz:twOrdGE (multiplier c) (M-k):=by
    by_cases le:k≤M
    · by_contra hn
      have bad:=not_twOrdGE_mul_of_exact_ord hk he hn
      rw [Nat.add_sub_cancel' le] at bad
      exact bad hprod
    · rw [show M-k=0 by omega]
      exact twOrdGE_zero _
  apply include_unique
  refine band_injective (J:=J-5) hr c (include_chosen v) hz ?_
  intro i hi
  by_cases h:r<s
  · refine slope_coeff (hf h).1 (hf h).2 i ?_
    intro j hj
    have b:=hc.2 h j (by omega)
    have hzero:Bounds (0:Fibre K) (r+2*j) J T1:=(in_box _ _ _ _).mp (Submodule.zero_mem _)
    have cb:=hzero.sub b
    rw[coeff_sub,coeff_zero,sub_sub_cancel (G:=Fibre K)] at cb
    exact cb.slope
  · have bv:Series (multiplier c) r (J-5) T:=by
      apply normal_series
      intro j hn
      have le:j.1.1+j.1.2.1≤s-1:=((mem_localBasisFinset_iff _ _ _ _ _ _).mp j.2).1
      have bd:=decode_with_grade (fun e:LocalBasisIdx m (s-1) => q*localWeight e.1)
        T (includeV v) j hn
      exact ⟨by omega,(include_chosen v j hn).2,(Nat.le_add_right _ _).trans bd⟩
    exact (bv i).slope
end
end ProximityPrize.SubmissionBinaryLower.Band70

set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
open scoped Classical
variable {m n s q T:ℕ}
def emb (h:m≤n) (i:LocalBasisIdx m s):LocalBasisIdx n s:=
  ⟨i.1,by
    obtain ⟨hu,hv,hw⟩:=(mem_localBasisFinset_iff _ _ _ _ _ _).mp i.2
    exact (mem_localBasisFinset_iff _ _ _ _ _ _).mpr ⟨hu,lt_of_lt_of_le hv h,hw⟩⟩

def restrictV (h:m≤n) (v:Seeds n s q T → K) : Seeds m s q T → K :=
  fun a=>v ⟨emb h a.1,a.2⟩

theorem trim (h:m≤n) (v:Seeds n s q T→K) :
    twOrdGE (evalV v - evalV (restrictV h v)) m := by
  let a:=decode (localWidth q T) v
  let B:Finset (LocalBasisIdx n s):=Finset.univ.filter (fun i=>depth i.1<m)
  let f (i:LocalBasisIdx n s):LP:=locC (a i)*localBasisElem i.1
  have sub:evalV (restrictV h v)=∑i∈B,f i:=by
    change multiplier (decode (localWidth q T) (restrictV h v))=_
    unfold multiplier
    apply Finset.sum_bij (fun i _=>emb h i)
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((mem_localBasisFinset_iff _ _ _ _ _ _).mp i.2).2.1⟩
    · intro i _ j _ he
      exact Subtype.ext (congrArg (fun x:LocalBasisIdx n s => x.val) he)
    · intro i hi
      obtain ⟨hu,hv,hw⟩:=(mem_localBasisFinset_iff _ _ _ _ _ _).mp i.2
      have mem:i.1∈localBasisFinset m s :=
        (mem_localBasisFinset_iff _ _ _ _ _ _).mpr ⟨hu,(Finset.mem_filter.mp hi).2,hw⟩
      exact ⟨⟨i.1,mem⟩,Finset.mem_univ _,rfl⟩
    · intro i _
      rfl
  rw[sub]
  let c (i:LocalBasisIdx n s):K[X]:= if depth i.1<m then 0 else a i
  have eq:evalV v - ∑i∈B,f i=multiplier c:=by
    change (∑i,f i)-∑i∈B,f i=_
    unfold B multiplier
    rw [Finset.sum_filter,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:depth i.1<m <;> simp [c,f,hi,locC]
  rw[eq]
  exact normal_order c (fun i hh=>le_of_not_gt fun hz=>hh (if_pos hz))

theorem trim_contact {M k:ℕ} (h:M≤n) (v:Seeds (n-k) s q T→K)
    (G F:LP) (ho:twOrdGE F k) (hp:twOrdGE (G-F*evalV v) M) :
    twOrdGE (G-F*evalV (restrictV (Nat.sub_le_sub_right h k) v)) M := by
  have hm:=twOrdGE_mono (show M≤k+(M-k) by omega)
    (twOrdGE_mul ho (trim (Nat.sub_le_sub_right h k) v))
  have hc:=twOrdGE_add hp hm
  rw [mul_sub,sub_add_sub_cancel] at hc
  exact hc
end
end ProximityPrize.SubmissionBinaryLower.Band70

set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree B6407MixedGradedShear
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
open Band70
open scoped Classical
theorem total_cap_band {K:Type} [Field K] {w W s J:ℕ}
    (hw:0<w) (c:KerDIdx w W s→K[X])
    (hc:totalDegree (∑e,cC (c e)*kerDBasisPoly e.1)≤J) :
    ∀e,c e≠0 → B6402SeedCoordinates.grade e.1≤J:=by
  intro e hn
  by_contra h
  unfold B6402SeedCoordinates.grade at h
  have he:=totalDegree_le.mp hc e.1.1 (2*e.1.2.2.1+e.1.2.1) (by omega)
  apply hn
  rw[←coord_sum hw c e]
  simp only[coord,he,coeff_zero]
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem interpolateBand70 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:J≤JB) (hJ:5≤J)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (total:totalDegree F=5)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (quartic:(F.coeff 1).natDegree=4)
  (kreg: ∀ r,orders (reg r)=2∨orders (reg r)=1∧
    ((F.coeff 0).coeff 5).eval (Polynomial.C (x (reg r)))=0∧B6402RegularWitness.quartic F (x (reg r))=0)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (haN:∀ i,a i≠0) (hf0:∀ i,(localized (x (bad i)) (y (bad i)) fc).coeff 0=a i*L i)
  (l:ℕ) (hl:l<s) (rho:I→ℕ) (hp:∀i,1≤rho i) (hb:∀i,rho (bad i)=l)
  (hx:∀i,rho i<s → ∃j,bad j=i)
  (hm:∀i,primaryOrder i≤pad J) (he:∀i,exceptionalDepth i≤J)
  (surplus:(∑ i,Fintype.card (Pick (pad J) (primaryOrder i) s (rho i) (length71 J s (rho i)) q T))+
    (∑ r,Fintype.card (ShiftBound71.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows49 B l JB T H exceptionalDepth)+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Pick (pad J-orders i) (primaryOrder i-orders i) (s-1) (rho i) (length71 J s (rho i)-5) q (T-H)))+
    Fintype.card (ExceptionalColumns49 B l JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧totalDegree (source q T u)≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,resultantOrder (primaryOrder (reg r)) (orders (reg r)) s≤2*l+j → j≤ J+4*s →
    ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=TotalSlots w W s q T J→ K
 let V:=AV K primaryOrder orders rho J s q T H
 let C:=ExceptionalColumns49 B l JB T H exceptionalDepth db→ K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((B6407TotalDegree.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(B6407TotalDegree.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(Band70.system primaryOrder orders rho x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ ShiftBound71.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)→ K) :=
  LinearMap.pi (fun i =>
   (ShiftBound71.mixed_eq F (x (reg i)) (y (reg i)) (orders (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ACols49 K l JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs49 K l JB T H (exceptionalDepth i) :=
  (B6402ExceptionalInterpolation.tests49 (bf i) (a i) (L i)
   (Band70.residual primaryOrder orders rho x y fc (bad i))).comp
   ((L₁.comp (LinearMap.fst K (U×V) C)).prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows49 B l JB T H exceptionalDepth→ K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  B6402LocalInput.Sharp.shifted_factor49 (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have bfCap:=total_cap_band hw0 fc (J:=5) (by rw[←heq,total])
 have contact (u:U) (v:V)
   (h:Band70.system primaryOrder orders rho x y fc (B6407TotalDegree.extend w W s q T J u,v)=0) :=
   residual_contact primaryOrder orders rho x y fc hw0 hs hJ hH hm hy bfCap hfc
     (B6407TotalDegree.extend w W s q T J u,v)
     (total_cap_band hw0 _ (total_source hw0 u)) h
 have unique:∀ u,rows u=0 → out u=0 → u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:Band70.system primaryOrder orders rho x y fc (B6407TotalDegree.extend w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:B6407TotalDegree.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=by
   funext i
   have con:=contact u v p i
   rw[uu] at con
   let g:=Band70.residual primaryOrder orders rho x y fc (J:=J) (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) i
   have eg:g (0,v) = 0-localized (x i) (y i) fc*evalV (includeV (v i)) := by
    change localized (x i) (y i) (decode (width q T) (0:Global K w W s q T)) - (localized (x i) (y i) fc*evalV (includeV (v i))) = _
    have zz:localized (x i) (y i) (decode (width q T) (0:Global K w W s q T))=0:= (localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (x i) (y i)).map_zero
    rw[zz]
   unfold g at eg
   rw[eg] at con
   apply unique_point (hp i) _ (ord i) (exactOrd i) _ (v i) con
   intro hi
   obtain ⟨j,rfl⟩:=hx i hi
   exact ⟨by rw[hf0];exact mul_ne_zero (haN j) (hLne j), fun t=>(hf j t).slope⟩
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=Band70.residual primaryOrder orders rho x y fc (J:=J) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) (bad i)
   have et:=bz ((u,v),z) ez i
   change B6402ExceptionalInterpolation.tests49 (bf i) (a i) (L i) g
    ((B6407TotalDegree.extend w W s q T J u,v),zread i z)=0 at et
   rw[uu,vz,show ((0:Global K w W s q T),(0:V))=0 from rfl] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (l+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=B6402ExceptionalInterpolation.unique_aux49 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (RV K primaryOrder rho J s q T ×
    (((r:R)→ ShiftBound71.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)→ K)×(ExceptionalRows49 B l JB T H exceptionalDepth→ K)))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-5)→ K)<Module.finrank K ((U×V)×C):=by
  simp only[RV,U,V,C,AV,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 have sz':Module.finrank K (RV K primaryOrder rho J s q T ×
    (((r:R)→ ShiftBound71.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)→ K)×(ExceptionalRows49 B l JB T H exceptionalDepth→ K)))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
     (J-totalDegree F)→ K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=exists_outside_multiples rows out
  (totalMultiples F w W s q T J) unique sz'
 let U':=B6407TotalDegree.extend w W s q T J u
 have hp:Band70.system primaryOrder orders rho x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=proper_total F w W s q T J hw0 hirr (by omega) inv hirrK u notBad
 let v':=injectAll primaryOrder orders rho v
 let v0:Aux K primaryOrder orders s 1 q T H:=fun i=>restrictV (Nat.sub_le_sub_right (hm i) (orders i)) (v' i)
 refine ⟨U',v0,slope ▸ proper,total_source hw0 u,?_,?_,?_⟩
 · intro i
   exact trim_contact (hm i) (v' i) _ _ (ord i) (contact u v hp i).1
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:ShiftBound71.mixed_eq F (x (reg i)) (y (reg i)) (orders (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact ShiftBound71.zero_mixed F (x (reg i)) (y (reg i)) (orders (reg i)) (primaryOrder (reg i)) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo (fdeg 0) quartic.le inv (kreg i)
   (fun a _ h => totalCap_coeff (totalDegree_le.mp (total_source hw0 u)) a h) l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=Band70.residual primaryOrder orders rho x y fc (J:=J) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) (bad i)
  change B6402ExceptionalInterpolation.tests49 (bf i) (a i) (L i) g ((U',v),zread i z)=0 at e
  have gr (j:ℕ) (hj:j<exceptionalDepth i):Bounds ((g (U',v)).coeff j) (l+2*j) JB T:=by
    have hr:rho (bad i)<s:=by rw[hb];exact hl
    have h:=(contact u v hp (bad i)).2 hr j (by rw[length71,if_pos hr];have:=he i;omega)
    rw[length71,if_pos hr,hb] at h
    exact h.mono le_rfl hJB le_rfl
  have ht:=detects70 (bf i) (a i) (L i) g ((U',v),zread i z)
    hH (hd i) (hf i) (ha i) (hL i) gr e
  have hs':=restore (bf i) (a i) (L i) (hf0 i) (exceptionalDepth i)
    (g (U',v)) (evalV (v' (bad i))) ht
  change remainderConditions (bf i) (a i) (L i) (exceptionalDepth i)
    (localized (x (bad i)) (y (bad i)) (decode (width q T) U') - bf i*evalV (v' (bad i)) + bf i*evalV (v' (bad i))) at hs'
  rwa [sub_add_cancel] at hs'

section
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres B6402ExceptionalSupport P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem generic_powerBand70 (n:ℕ) (h:n≤5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:B6402LocalSupport.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  B6402LocalSupport.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[←map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem clearedBand70 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:J≤JB) (hJ:5≤J)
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
  (total:totalDegree F=5)
  (kreg: ∀ r,k (reg r)=2∨k (reg r)=1∧
    ((F.coeff 0).coeff 5).eval (Polynomial.C (x (reg r)))=0∧B6402RegularWitness.quartic F (x (reg r))=0)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E→ Fibre K) (db:E→ℕ)
  (hd: ∀ i,db i≤ JB) (hLne: ∀ i,L i≠0)
  (er5: ∀ i,er i≤5) (hL: ∀ i,Bounds (L i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
  (l:ℕ) (hl:l<s) (rho:I→ℕ) (hp:∀i,1≤rho i) (hb:∀i,rho (ex i)=l)
  (hx:∀i,rho i<s → ∃j,ex j=i)
  (hm:∀i,m i≤pad J) (he:∀i,be i≤J)
  (surplus:(∑ i,Fintype.card (Pick (pad J) (m i) s (rho i) (length71 J s (rho i)) q T))+
    (∑ r:R,Fintype.card (ShiftBound71.Sites (k (reg r)) (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows49 E l JB T H be)+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Pick (pad J-k i) (m i-k i) (s-1) (rho i) (length71 J s (rho i)-5) q (T-H)))+
    Fintype.card (ExceptionalColumns49 E l JB T H be db)):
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
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=interpolateBand70 hw hs hH hJB hJ x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK total fdeg quartic kreg ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=> generic_powerBand70 (er i) (er5 i)) hL bad0
  (fun i=>pow_ne_zero _ X_ne_zero) exForm l hl rho hp hb hx hm he surplus
 have bound:=resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le capG
 exact cleared71 hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord
  (fun r => (kreg r).imp_right fun h=> ⟨h.1,h.2.2⟩) regF u v proper bound primary rtests L exForm etests

end
end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
