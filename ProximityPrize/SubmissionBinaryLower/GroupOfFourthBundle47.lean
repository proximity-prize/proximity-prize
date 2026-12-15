import ProximityPrize.SubmissionBinaryLower.GroupOfFourthChartGuard47

-- Source unit FourthChartBasic47.lean
section UnitOfFourthChartBasic47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

open B6401QuotInterp B6402HardFactor B6407NativeLabelAssembly
open B6401Params (wY)
namespace N47
variable {u₀ u₁:I→ K} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:K} {P:K[X]} {A:Finset I} (d:NativeAt g z P A)

theorem slope47 : d.D.F.natDegree≤1 := by
  rw [d.contact]
  exact natDegree_map_le.trans g.slope.le

theorem shape47 : d.D.F=C d.D.f0+C d.D.f1*X := by
  apply Polynomial.ext
  intro j
  rcases j with _|⟨j⟩
  · simp [KerD45Data.f0,KerD45Data.f1]
  rcases j with _|⟨j⟩
  · simp [KerD45Data.f0,KerD45Data.f1,coeff_mul_X]
  rw [coeff_eq_zero_of_natDegree_lt ((slope47 d).trans_lt (by omega))]
  simp [coeff_mul_X]

theorem mapped47 (k j : ℕ) :
    (((g.F.coeff k).coeff j).map (spec47 z)) =
      ((d.D.F.coeff k).coeff j).map ι := by
  rw [d.contact]
  simp only [evalZContact,coeff_map,coe_mapRingHom,Polynomial.map_map]
  rfl

theorem allPrim47 (clean:Clean g z) (v:L) :
    residue (shiftBi v 0 (f d.D))≠0 ∨ residue (shiftBi v 0 (h d.D))≠0 := by
  by_contra! e
  have zero (r : BiPoly K) (hr:residue (shiftBi v 0 (r.map (mapRingHom ι)))=0)
      (j:ℕ) : ((r.coeff j).map ι).eval v=0 := by
    rw [shifted_fibre] at hr
    have hr' : (r.map (mapRingHom ι)).map (evalRingHom v) = 0 := by simpa using hr
    have ce : ((r.map (mapRingHom ι)).map (evalRingHom v)).coeff j=(0:L[X]).coeff j :=
      congrArg (fun t:L[X] => t.coeff j) hr'
    rw [coeff_map,coeff_map,coeff_zero] at ce
    exact ce
  apply clean.1 v
  intro k j
  rw [mapped47 d]
  rcases k with _|⟨k⟩
  · simpa only [KerD45Data.f0] using zero _ e.1 j
  rcases k with _|⟨k⟩
  · simpa only [KerD45Data.f1] using zero _ e.2 j
  rw [coeff_eq_zero_of_natDegree_lt ((slope47 d).trans_lt (by omega))]
  simp

theorem primitive47 {D:KerD45Data}
    (prim:∀v:L, residue (shiftBi v 0 (f D))≠0 ∨ residue (shiftBi v 0 (h D))≠0)
    (i:I) (hv:residue (sh D i)=0) : residue (sf D i)≠0 := by
  intro fv
  have both := prim (x i)
  unfold sf at fv
  unfold sh at hv
  rw [shifted_fibre] at fv hv
  rw [shifted_fibre,shifted_fibre] at both
  have ze := (taylorEquiv (y D i)).injective (by simpa using fv)
  have zh := (taylorEquiv (y D i)).injective (by simpa using hv)
  exact both.elim (fun v => v (by simp [ze])) (fun v => v (by simp [zh]))


theorem capped47 (clean:Clean g z) :
    WeightedCap 1048575 d.D.W_F (f d.D) ∧ WeightedCap 1048575 (H d.D) (h d.D) ∧
    (residue (infinityChart 1048575 d.D.W_F (f d.D))≠0 ∨ residue (infinityChart 1048575 (H d.D) (h d.D))≠0) := by
  have eq : wdeg wY d.D.F=d.D.W_F := by rw [d.contact,d.weight]; exact clean.2
  have lo : 5242874 ≤ d.D.W_F := by
    have := d.D.hWF_lo
    unfold wY at this
    omega
  have bound (k j:ℕ) (nz: (d.D.F.coeff k).coeff j ≠ 0) :
      ((d.D.F.coeff k).coeff j).natDegree+j*1048575+k*1048574 ≤ d.D.W_F :=
    (wdeg_le_iff _ _ _).mp eq.le k j _ (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nz)
  have fCap : WeightedCap 1048575 d.D.W_F (f d.D) := by
    intro j n
    unfold f KerD45Data.f0 at n ⊢
    rw [coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] at n
    rw [coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective]
    simpa only [zero_mul,add_zero] using bound 0 j n
  have hCap : WeightedCap 1048575 (H d.D) (h d.D) := by
    intro j n
    unfold h KerD45Data.f1 at n ⊢
    rw [coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] at n
    rw [coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective]
    exact Nat.le_sub_of_add_le (by simpa only [one_mul] using bound 1 j n)
  refine ⟨fCap,hCap,?_⟩
  have top : ∃k j i:ℕ, ((d.D.F.coeff k).coeff j).coeff i≠0 ∧ i+j*wY+k*(wY-1)=d.D.W_F := by
    by_contra! no
    have d' : wdeg wY d.D.F ≤ d.D.W_F-1 := by
      apply (wdeg_le_iff _ _ _).mpr
      intro k j i n
      have := (wdeg_le_iff _ _ _).mp eq.le k j i n
      have := no k j i n
      omega
    rw [eq] at d'
    omega
  obtain ⟨k,j,i,n,e⟩ := top
  have kk : k≤1 := (le_natDegree_of_ne_zero (p:=d.D.F) (n:=k)
    (fun z => n (by rw [z,coeff_zero,coeff_zero]))).trans (slope47 d)
  have nz : (d.D.F.coeff k).coeff j ≠ 0 := fun p => n (by rw [p,coeff_zero])
  have lower := le_natDegree_of_ne_zero n
  have upper := bound k j nz
  unfold wY at e
  have exact' : ((d.D.F.coeff k).coeff j).natDegree+j*1048575+k*1048574=d.D.W_F := by omega
  rcases Nat.eq_zero_or_pos k with kz|kp
  · subst k
    left
    apply infinity_cap_primitive
    refine ⟨j,?_,?_⟩
    · simpa only [f,KerD45Data.f0,coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] using nz
    · simpa only [f,KerD45Data.f0,coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective,zero_mul,add_zero] using exact'
  · have ko : k=1 := by omega
    subst k
    right
    apply infinity_cap_primitive
    refine ⟨j,?_,?_⟩
    · simpa only [h,KerD45Data.f1,coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] using nz
    · simp only [h,KerD45Data.f1,coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective,H]
      omega


theorem sizeMap47 (D:KerD45Data) :
    (f D).natDegree≤5 ∧ (h D).natDegree=4 ∧ resultant (f D) (h D) 5 4≠0 ∧
    (resultant (f D) (h D) 5 4).natDegree≤ R D := by
  have inj : Function.Injective (mapRingHom ι) := Polynomial.map_injective ι ι.injective
  unfold f h
  rw [resultant_map_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective,
    natDegree_map_eq_of_injective ι.injective,natDegree_map_eq_of_injective inj,
    natDegree_map_eq_of_injective inj]
  refine ⟨D.f0_natDegree_le,D.f1_natDegree_eq,D.ResY_ne_zero,?_⟩
  apply D.natDegree_ResY_le.trans
  have l := D.hWF_lo
  unfold R H
  unfold wY at *
  omega

end N47
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthChartBasic47

-- Source unit FourthChartParity47.lean
section UnitOfFourthChartParity47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

namespace N47
variable (D:KerD45Data) (i:I)

theorem shiftDerivative47 (v w:K) (j:ℕ) :
    (shiftBi v w D.f0).coeff (2*j+1) = ((shiftBi v w D.f1).coeff (2*j)).derivative ∧
    ((shiftBi v w D.f0).coeff (2*j)).derivative=0 := by
  rw [D.shiftBi_f0_eq,D.shiftBi_f1_eq,finsetSum_coeff,finsetSum_coeff,finsetSum_coeff,
    derivative_sum,derivative_sum]
  constructor
  · apply Finset.sum_congr rfl
    intro k _
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
        if_neg (by omega : 2*j+1≠2*k.val),zero_add]
    by_cases eq : j=k.val
    · simp [eq,derivative_add,derivative_mul,derivative_comp_X_sq_char2]
    · rw [if_neg (by omega),if_neg (by omega)]
      simp
  · apply Finset.sum_eq_zero
    intro k _
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega : 2*j≠2*k.val+1),add_zero]
    split <;> simp [derivative_comp_X_sq_char2]

theorem sfMap : sf D i=(shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).map (mapRingHom ι) :=
  (map_shiftBi _ _ _ _).symm

theorem shMap : sh D i=(shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).map (mapRingHom ι) :=
  (map_shiftBi _ _ _ _).symm

theorem hParity47 (j:ℕ) (odd:j%2=1) : (sh D i).coeff j=0 := by
  rw [shMap,coeff_map,native_shift_slope_parity D i j odd,map_zero]

theorem fParity47 (a b:ℕ) (oa:a%2=1) (ob:b%2=1) :
    ((sf D i).coeff b).coeff a=0 := by
  rw [sfMap,coeff_map,coe_mapRingHom,coeff_map,native_shift_constant_parity D i a b oa ob,map_zero]

theorem fDerivative47 (j:ℕ) : (sf D i).coeff (2*j+1)=((sh D i).coeff (2*j)).derivative ∧
    ((sf D i).coeff (2*j)).derivative=0 := by
  have t := shiftDerivative47 D (BinaryIRSProfile.domain i) (D.y i) j
  rw [sfMap,shMap]
  simp only [coeff_map,coe_mapRingHom,derivative_map,t.1,t.2,Polynomial.map_zero,and_self]

theorem ordLift47 (p:BiPoly K) (m:ℕ) :
    OrdinaryOrder (p.map (mapRingHom ι)) m ↔ OrdinaryOrder p m := by
  simp only [OrdinaryOrder,coeff_map,coe_mapRingHom,map_eq_zero_iff ι ι.injective]

theorem correctedMap47 (p q:BiPoly K) :
    corrected (p.map (mapRingHom ι)) (q.map (mapRingHom ι))=
      (corrected p q).map (mapRingHom ι) := by
  simp [corrected]

theorem resMap47 (p:BiPoly K) :
    residue (p.map (mapRingHom ι))=(residue p).map ι := by
  unfold residue
  rw [Polynomial.map_map,Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro t
  change (t.map ι).eval 0=ι (t.eval 0)
  rw [←Polynomial.eval_map_apply,map_zero]

theorem thirdBase47 (D : KerD45Data) (i : I) (three : D.k i=3)
    (both:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let sf := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0
    let sh := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1
    residue sh=0 ∧ (sf.coeff 5).coeff 0≠0 ∧
      residue sf=C ((sf.coeff 5).coeff 0)*X^5 := by
  intro sf sh
  have raw := D.local_biMult_f0_f1 i
  have h1 (a b : ℕ) (ab : a+b<5) : (sh.coeff b).coeff a=0 :=
    raw.2 a b (by rw [three]; exact ab)
  have f0 (a b : ℕ) (ab : a+b<5) : (sf.coeff b).coeff a=0 :=
    raw.1 a b (by rw [three]; exact ab)
  have hcap : sh.natDegree≤4 := (shift_degree _ _ _).le.trans D.f1_natDegree_eq.le
  have fcap : sf.natDegree≤5 := (shift_degree _ _ _).le.trans D.f0_natDegree_le
  have zero : residue sh=0 := by
    apply Polynomial.ext
    intro j
    rw [residue,coeff_map,coeff_zero]
    change (sh.coeff j).eval 0=0
    by_cases jsmall : j<5
    · rw [←coeff_zero_eq_eval_zero,h1 0 j (by omega)]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
  have fs : residue sf≠0 := by
    intro e
    have h := zero
    unfold sf at e
    unfold sh at h
    rw [shifted_fibre] at e h
    have ze := (taylorEquiv (D.y i)).injective (by simpa using e)
    have zh := (taylorEquiv (D.y i)).injective (by simpa using h)
    exact both.elim (fun v => v ze) (fun v => v zh)
  have sz : (sf.coeff 5).coeff 0≠0 := by
    intro s0
    apply fs
    apply Polynomial.ext
    intro j
    rw [residue,coeff_map,coeff_zero]
    change (sf.coeff j).eval 0=0
    by_cases h5 : j=5
    · rwa [h5,←coeff_zero_eq_eval_zero]
    by_cases under : j<5
    · rw [←coeff_zero_eq_eval_zero,f0 0 j (by omega)]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
  refine ⟨zero,sz,?_⟩
  apply Polynomial.ext
  intro j
  rw [residue,coeff_map,coeff_C_mul_X_pow]
  change (sf.coeff j).eval 0=_
  rw [←coeff_zero_eq_eval_zero]
  split_ifs with eq
  · rw [eq]
  · by_cases under : j<5
    · exact f0 0 j (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : sf.natDegree< j),coeff_zero]


theorem thirds47 (three:D.k i=3)
    (both:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    (OrdinaryOrder (sh D i) 5 ∧ ¬OrdinaryOrder (sh D i) 6 ∧
      OrdinaryOrder (corrected (sf D i) (sh D i)) 7) ∧
    ∀P:L[X], (f D).eval P=(h D).eval P*P.derivative →
      P.eval (x i)=y D i := by
  obtain ⟨zero,sz,mono⟩ := thirdBase47 D i three both
  constructor
  · rw [sfMap,shMap,correctedMap47,ordLift47,ordLift47,ordLift47]
    exact native_third_orders D i three sz
  intro P gp
  let r := taylor (x i) P - C (y D i)
  have he : (residue (sh D i)).eval (r.eval 0)=((h D).eval P).eval (x i) := by
    rw [←eval_residue]
    unfold sh r
    rw [shifted_eval,taylor_eval,zero_add]
  have fe : (residue (sf D i)).eval (r.eval 0)=((f D).eval P).eval (x i) := by
    rw [←eval_residue]
    unfold sf r
    rw [shifted_eval,taylor_eval,zero_add]
  rw [shMap,resMap47,zero,Polynomial.map_zero,eval_zero] at he
  rw [sfMap,resMap47,mono,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_X,gp,eval_mul,←he,zero_mul] at fe
  have v := (mul_eq_zero.mp fe).resolve_left ((map_ne_zero_iff ι ι.injective).mpr sz)
  apply sub_eq_zero.mp
  have vr : r.eval 0 = 0 := by by_contra hn; exact pow_ne_zero 5 hn v
  simpa [r,taylor_eval] using vr

end N47
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthChartParity47

-- Source unit FourthChartReady47.lean
section UnitOfFourthChartReady47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

open B6401QuotInterp B6402HardFactor B6407NativeLabelAssembly
namespace N47
variable {u₀ u₁:I→ K} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:K} {P:K[X]} {A:Finset I} (d:NativeAt g z P A) (i:I)

theorem lowEnds47 :
    ¬OrdinaryOrder (sf d.D i) (2*d.D.k i+1) ∨ ¬OrdinaryOrder (sh d.D i) (2*d.D.k i+1) := by
  rw [sfMap,shMap,ordLift47,ordLift47]
  by_contra! h
  apply d.exactOrder i
  exact native_order_converse _ _ d.D.f_coord _ _ (by simpa only [KerD45Data.F] using shape47 d) h.1 h.2

theorem lowSite47 :
    ∃m:ℕ, (m=2*d.D.k i-1 ∨ m=2*d.D.k i) ∧
    OrdinaryOrder (sf d.D i) m ∧ OrdinaryOrder (sh d.D i) m ∧
    (¬OrdinaryOrder (sf d.D i) (m+1) ∨ ¬OrdinaryOrder (sh d.D i) (m+1)) := by
  by_cases z : d.D.k i=0
  · have u := lowEnds47 d i
    rw [z] at u
    exact ⟨0,Or.inr (by omega),fun _ _ lt => (Nat.not_lt_zero _ lt).elim,
      fun _ _ lt => (Nat.not_lt_zero _ lt).elim,u⟩
  obtain ⟨m,shape,fo,ho,exactm⟩ :=
    raw_common_order d.D i (shape47 d) (d.exactOrder i) (by omega)
  refine ⟨m,shape,?_⟩
  rw [sfMap,shMap,ordLift47,ordLift47,ordLift47,ordLift47]
  exact ⟨fo,ho,exactm⟩

theorem twoSite47 (two:d.D.k i=2) : residue (sh d.D i)=monomial 4 (a d.D i) ∧
    OrdinaryOrder (sf d.D i) 3 ∧ OrdinaryOrder (sh d.D i) 3 ∧
    OrdinaryOrder (corrected (sf d.D i) (sh d.D i)) 5 ∧
    (¬OrdinaryOrder (sf d.D i) 5 ∨ ¬OrdinaryOrder (sh d.D i) 5) := by
  have ex := lowEnds47 d i
  rw [two] at ex
  refine ⟨?_,?_,?_,?_,ex⟩
  · rw [shMap,resMap47,residue,native_slope_fibre d.D i two,Polynomial.map_monomial]
  · rw [sfMap,ordLift47]
    exact fun a b lt => (d.D.local_biMult_f0_f1 i).1 a b (by rw [two]; exact lt)
  · rw [shMap,ordLift47]
    exact fun a b lt => (d.D.local_biMult_f0_f1 i).2 a b (by rw [two]; exact lt)
  · rw [sfMap,shMap,correctedMap47,ordLift47]
    exact corrected_order_of_native d.D i two

theorem chart47 (clean:Clean g z) : ChartNative47 d.D := by
  obtain ⟨fc,hc,rn,rd⟩ := sizeMap47 d.D
  obtain ⟨fw,hw,infi⟩ := capped47 d clean
  have prim := allPrim47 d clean
  exact ⟨fc,hc,rn,rd,fw,hw,infi,prim,fun i _=>lowSite47 d i,hParity47 d.D,
    fParity47 d.D, twoSite47 d, primitive47 prim,fun i j => (fDerivative47 d.D i j).1,
    fun i j => (fDerivative47 d.D i j).2,
    fun i hi => (thirds47 d.D i hi (d.primitiveFibre i)).1,
    fun i hi => (thirds47 d.D i hi (d.primitiveFibre i)).2⟩
end N47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthChartReady47

-- Source unit FourthHighDeck47.lean
section UnitOfFourthHighDeck47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

variable [Infinite L]

theorem chart_cap47 {r:L[X]} {x:L} (rn:r≠0) {n:ℕ} (E:ChartEvents (taylor x r) n) :
    n+eventCost E.entries≤ rootMultiplicity x r := by
  have tn : taylor x r≠0 := fun z => rn ((taylorEquiv x).injective (by simpa using z))
  rw [←rootMultiplicity_taylorLow47 _ _ rn,le_rootMultiplicity_iff tn,C_0,sub_zero]
  exact E.spend

theorem chart_single47 {r:L[X]} {x:L} (rn:r≠0) {n:ℕ} (E:ChartEvents (taylor x r) n)
    (long:∀e∈E.entries,1< e.1.length) (y:L) (v:ℕ) (large:9000≤ v) :
    ∃d:Deck L,d.cost+9425^2*n≤9425^2*rootMultiplicity x r+v^2 ∧
      [y]∈d.keys ∧ d.wt [y]=v ∧ ∀P:L[X],
        d.reward (taylor x P)=9425*eventReward E.entries (taylor x P)+(if P.eval x=y then v else 0) ∧
        d.count (taylor x P)≤ eventReward E.entries (taylor x P)+(if P.eval x=y then 1 else 0) := by
  obtain ⟨d,c,rwds,keys,_⟩:=raw_deck47 E.entries E.distinct E.positive E.nonemptyKey
  have no : [y] ∉ d.keys := by
    intro hy
    obtain ⟨m,hm⟩ := (keys _).mp hy
    have := long _ hm
    simp at this
  let e : Deck L := ⟨{[y]},fun _=>v,by simp,fun _ _=>large⟩
  refine ⟨d.overlay e,?_,?_,?_,?_⟩
  · have cap := chart_cap47 rn E
    rw [Deck.overlay_cost,c]
    simp only [e,Deck.cost,Finset.sum_singleton,if_neg no,mul_zero,add_zero]
    omega
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
  · simp [Deck.overlay,e,no]
  · intro P
    have h : keyMatches [y] (taylor x P) ↔ P.eval x=y := by
      simp [keyMatches,coeff_zero_eq_eval_zero,taylor_apply]
    obtain ⟨r,k⟩:=rwds (taylor x P)
    refine ⟨?_,(Deck.overlay_count _ _ _).trans (Nat.add_le_add k ?_)⟩
    · rw [Deck.overlay_reward,r]
      simp only [e,Deck.reward,Finset.sum_singleton,h]
    · simp only [e,Deck.count,Finset.sum_singleton,h,le_refl]

theorem regular_deck47 (B:ℕ) (f h:BiPoly L) (x y a:L)
    (fc:f.natDegree≤5) (hc:h.natDegree=4) (regular:a≠0) (rn:resultant f h 5 4≠0)
    (ho:OrdinaryOrder (shiftBi x y h) 3)
    (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
    (fibre:residue (shiftBi x y h)=monomial 4 a) :
    ∃d:Deck L,d.cost≤9425^2*rootMultiplicity x (resultant f h 5 4)+3997485086 ∧
      [y]∈d.keys ∧ d.wt [y]=70531 ∧ ∀P:L[X],h.eval P≠0 → f.eval P=h.eval P*P.derivative →
        rootMultiplicity x (h.eval P)≤ B →
        9425*rootMultiplicity x (h.eval P)+(if P.eval x=y then 42256 else 0)≤ d.reward (taylor x P) ∧
        d.count (taylor x P)+(if P.eval x=y then 2 else 0)≤ rootMultiplicity x (h.eval P) := by
  obtain ⟨E,long,rwd⟩ := finite_regular_chart B f h x y a fc hc regular rn ho ko fibre
  obtain ⟨d,c,key,wt,e⟩ := chart_single47 rn E long y 70531 (by decide)
  refine ⟨d,by omega,key,wt,?_⟩
  intro P hn eq cap
  obtain ⟨r,k⟩:=e P
  have := rwd P hn eq cap
  split_ifs at * <;> omega

theorem third_deck47 (B:ℕ) (f h:BiPoly L) (x y:L)
    (fc:f.natDegree≤5) (hc:h.natDegree=4) (rn:resultant f h 5 4≠0)
    (ho:OrdinaryOrder (shiftBi x y h) 5)
    (he:¬OrdinaryOrder (shiftBi x y h) 6)
    (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 7) :
    ∃d:Deck L,d.cost≤9425^2*rootMultiplicity x (resultant f h 5 4)+7423911875 ∧
      ∀P:L[X],P.eval x=y → h.eval P≠0 → f.eval P=h.eval P*P.derivative →
        rootMultiplicity x (h.eval P)≤ B →
        9425*rootMultiplicity x (h.eval P)+42256+10619≤ d.reward (taylor x P) ∧
        d.count (taylor x P)+2≤ rootMultiplicity x (h.eval P) := by
  obtain ⟨E,long,rwd⟩ := finite_third_chart B f h x y fc hc rn ho he ko
  obtain ⟨d,c,_,_,e⟩ := chart_single47 rn E long y 100000 (by decide)
  refine ⟨d,by omega,?_⟩
  intro P fit hn eq cap
  obtain ⟨r,k⟩:=e P
  have := rwd P fit hn eq cap
  simp only [if_pos fit] at r k
  omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthHighDeck47

-- Source unit FourthOutside47.lean
section UnitOfFourthOutside47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

variable [Infinite L]
private theorem resultant_swappedOutside47 (f h : BiPoly L) : resultant h f 4 5=resultant f h 5 4 := by
  simpa only [show (-1 : L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
    (resultant_comm h f 4 5)

private theorem nonzero_of_resultantOutside47 (f h : BiPoly L) (hz : resultant f h 5 4≠0) :
    f≠0 ∧ h≠0 := by
  constructor
  · intro e
    apply hz
    rw [e,resultant_zero_left]
    simp
  · intro e
    apply hz
    rw [e,resultant_zero_right]
    simp

theorem outside_chart47 (B : ℕ) (f h : BiPoly L) (x : L)
    (fc : f.natDegree≤5) (hc : h.natDegree=4)
    (prim : residue (shiftBi x 0 f) ≠ 0 ∨ residue (shiftBi x 0 h) ≠ 0) (rn : resultant f h 5 4≠0)
    :
    ∃ E : ChartEvents (taylor x (resultant f h 5 4)) 0,
    ∀ P : L[X],
      h.eval P≠0 → f.eval P=h.eval P*P.derivative → rootMultiplicity x (h.eval P)≤ B →
      eventReward E.entries (taylor x P)=rootMultiplicity x (h.eval P) := by
  let fₓ := shiftBi x 0 f
  let hₓ := shiftBi x 0 h
  have hd : hₓ.natDegree=4 := (shift_degree h x 0).trans hc
  have fd : fₓ.natDegree≤5 := (shift_degree f x 0).le.trans fc
  have en : resultant hₓ fₓ 4 5=taylor x (resultant f h 5 4) := by
    rw [shift_resultant_exact_left h f x 0 4 5 hc fc,resultant_swappedOutside47]
    simp [taylor_apply,add_comm]
  have nz : resultant fₓ hₓ 5 4≠0 := by
    rw [←resultant_swappedOutside47,en]
    exact fun z => rn ((taylorEquiv x).injective (by simpa using z))
  obtain ⟨fne,hne⟩ := nonzero_of_resultantOutside47 _ _ nz
  have hh : h≠0 := (nonzero_of_resultantOutside47 _ _ rn).2
  obtain ⟨E⟩ := local_receipt B hₓ fₓ 4 5 (by decide) (by decide) hd.le fd hne fne
    prim.symm
  refine ⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,?_⟩
  · simpa only [zero_add,←en] using E.spend
  · intro P hn graph bound
    have he : hₓ.eval (taylor x P)=taylor x (h.eval P) := by
      simpa only [C_0,sub_zero] using shifted_eval P h x 0
    have fe : fₓ.eval (taylor x P)=taylor x (f.eval P) := by
      simpa only [C_0,sub_zero] using shifted_eval P f x 0
    have hn' : hₓ.eval (taylor x P)≠0 := by
      rw [he]
      exact fun z => hn ((taylorEquiv x).injective (by simpa using z))
    have eq : fₓ.eval (taylor x P)=hₓ.eval (taylor x P)*(taylor x P).derivative := by
      rw [he,fe,graph,taylor_mul,taylor_derivative]
    have er : commonEvalOrder hₓ fₓ (taylor x P)=rootMultiplicity x (h.eval P) := by
      rw [graph_reward hₓ fₓ _ _ hn' eq,he]
      exact rootMultiplicity_taylorLow47 _ _ hn
    exact (E.earn _ hn' (by rw [er]; exact bound)).trans er


theorem outside_deck47 (B:ℕ) (f h:BiPoly L) (x:L)
    (fc:f.natDegree≤5) (hc:h.natDegree=4)
    (prim:residue (shiftBi x 0 f) ≠ 0 ∨ residue (shiftBi x 0 h) ≠ 0)
    (rn:resultant f h 5 4≠0) :
    ∃d:Deck L,d.cost≤9425^2*rootMultiplicity x (resultant f h 5 4) ∧
      ∀P:L[X],h.eval P≠0 → f.eval P=h.eval P*P.derivative →
        rootMultiplicity x (h.eval P)≤ B →
        9425*rootMultiplicity x (h.eval P)≤ d.reward (taylor x P) ∧
        d.count (taylor x P)≤ rootMultiplicity x (h.eval P) := by
  obtain ⟨E,earn⟩:=outside_chart47 B f h x fc hc prim rn
  obtain ⟨d,c,rwds,_,_⟩:=raw_deck47 E.entries E.distinct E.positive E.nonemptyKey
  have cap := chart_cap47 rn E
  refine ⟨d,by omega,?_⟩
  intro P hn eq bound
  obtain ⟨r,k⟩:=rwds (taylor x P)
  rw [earn P hn eq bound] at r k
  exact ⟨r.ge,k⟩

theorem infinity_deck47 (B w W H D : ℕ) (f h:BiPoly L)
    (wpos:0< w) (balanceW:W=H+(w-1)) (balance:W*4+H*5=D+w*(5*4))
    (fc:f.natDegree≤5) (hc:h.natDegree≤4)
    (fw:WeightedCap w W f) (hw:WeightedCap w H h)
    (rn:resultant f h 5 4≠0) (rd:(resultant f h 5 4).natDegree≤ D)
    (prim:residue (infinityChart w W f)≠0 ∨ residue (infinityChart w H h)≠0) :
    ∃d:Deck L,d.cost≤9425^2*(D-(resultant f h 5 4).natDegree) ∧
      ∀P:L[X],P.natDegree≤ w → h.eval P≠0 → f.eval P=h.eval P*P.derivative →
        H-(h.eval P).natDegree≤ B →
        9425*(H-(h.eval P).natDegree)≤ d.reward (reflect w P) ∧
        d.count (reflect w P)≤ H-(h.eval P).natDegree := by
  obtain ⟨E,earn⟩:=infinity_raw_chart B w W H D f h wpos balanceW balance fc hc fw hw rn rd prim
  obtain ⟨d,c,rwds,_,_⟩:=raw_deck47 E.entries E.distinct E.positive E.nonemptyKey
  have cap : eventCost E.entries ≤ D-(resultant f h 5 4).natDegree := by
    have nonzero : reflect D (resultant f h 5 4)≠0 := fun h=>rn (reflect_eq_zero_iff.mp h)
    rw [←reflection_order _ _ rn rd,le_rootMultiplicity_iff nonzero,C_0,sub_zero]
    simpa only [zero_add] using E.spend
  refine ⟨d,by omega,?_⟩
  intro P pd hn eq bound
  obtain ⟨r,k⟩:=rwds (reflect w P)
  rw [earn P pd hn eq bound] at r k
  exact ⟨r.ge,k⟩

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthOutside47

-- Source unit FourthGram47.lean
section UnitOfFourthGram47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

variable {L:Type*} [Field L] [CharP L 2]

namespace Sphere47

variable {I J R:Type*} (S:Finset I) (Q:Finset J) (V:Finset R)
variable (f:I→ J→ℤ) (g:I→ R→ℤ)

def gram (Q:Finset J) (f:I→ J→ℤ) (s t:I) : ℤ := ∑k∈Q,f s k*f t k

theorem mixed :
    (∑i∈S,∑j∈S,gram Q f i j*gram V g i j) =
    ∑k∈Q,∑l∈V,(∑i∈S,f i k*g i l)^2 := by
  calc
    _ = ∑p∈S×ˢS,∑q∈Q×ˢV, (f p.1 q.1*g p.1 q.2)*(f p.2 q.1*g p.2 q.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _=> Finset.sum_congr rfl fun j _=>?_
      unfold gram
      rw [Finset.sum_product,Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _=>?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _=>?_
      ring
    _ = _ := by
      rw [Finset.sum_comm,Finset.sum_product]
      refine Finset.sum_congr rfl fun k _=> Finset.sum_congr rfl fun l _=>?_
      rw [Finset.sum_product,pow_two,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _=>?_
      rw [Finset.mul_sum]

theorem cube : 0 ≤ ∑i∈S,∑j∈S,gram Q f i j^3 := by
  let h (i:I) (p:J×J) := f i p.1*f i p.2
  have eq (i j:I) : gram Q f i j^3 = gram Q f i j*gram (Q×ˢQ) h i j := by
    rw [pow_succ',pow_two]
    apply congrArg ((gram Q f i j)*·)
    unfold gram
    rw [Finset.sum_mul,Finset.sum_product]
    refine Finset.sum_congr rfl fun k _=>?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _=>?_
    simp only [h]
    ring
  simp_rw [eq]
  rw [mixed]
  exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem gram_nonneg (i:I) : 0 ≤ gram Q f i i :=
  Finset.sum_nonneg fun _ _=>mul_self_nonneg _

theorem square (T:Finset J) (sub:T⊆Q) (size:T.card≤2097152)
    (diag:∀i∈S,4000000000000000≤ gram T f i i) :
    ((S.card:ℤ)*4000000000000000)^2 ≤ 2097152*(∑i∈S,∑j∈S,gram Q f i j^2) := by
  let d (k:J) := ∑i∈S,f i k*f i k
  have row : (S.card:ℤ)*4000000000000000 ≤ ∑k∈T,d k := by
    unfold d
    rw [Finset.sum_comm]
    simpa [gram] using Finset.sum_le_sum diag
  have cs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _=> (1:ℤ)) d
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
  have bound : (∑k∈T,d k^2) ≤ ∑i∈S,∑j∈S,gram Q f i j^2 := by
    simp_rw [pow_two]
    rw [mixed]
    have more : (∑k∈T,d k*d k)≤∑k∈Q,d k*d k :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>mul_self_nonneg _
    apply more.trans
    refine Finset.sum_le_sum fun k hk=>?_
    rw [←pow_two]
    exact Finset.single_le_sum (f:=fun l=> (∑i∈S,f i k*f i l)^2)
      (fun _ _=>sq_nonneg _) hk
  apply (pow_le_pow_left₀ (by positivity) row 2).trans
  apply cs.trans
  exact mul_le_mul (by exact_mod_cast size) bound
    (Finset.sum_nonneg fun _ _=>sq_nonneg _) (by decide)

end Sphere47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthGram47

-- Source unit FourthSphere47.lean
section UnitOfFourthSphere47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

variable {L:Type*} [Field L] [CharP L 2]

namespace Sphere47

variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℤ)

def phi (x:ℤ) := x^3+6750000000000*x^2-4*2250000000000^3
def top : ℤ := 8000000000000000*(8004500000000000)^2

theorem phi_eq (x:ℤ) : phi x=(x-2250000000000)*(x+4500000000000)^2 := by
  unfold phi
  ring

theorem phi_upper (diag:∀i∈S,gram Q f i i≤8000000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→ gram Q f i j≤2250000000000) :
    (∑i∈S,∑j∈S,phi (gram Q f i j)) ≤ (S.card:ℤ)*top := by
  have hp (i:I) (hi:i∈S) : (∑j∈S,phi (gram Q f i j))≤ top := by
    calc
      _ ≤ ∑j∈S,if i=j then top else 0 := by
        refine Finset.sum_le_sum fun j hj=>?_
        rw [phi_eq]
        split_ifs with h
        · subst j
          have a := diag i hi
          have b := gram_nonneg Q f i
          refine mul_le_mul ?_ ?_ (sq_nonneg _) (by decide)
          · omega
          · exact pow_le_pow_left₀ (by omega) (by omega) _
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pair _ hi _ hj h)) (sq_nonneg _)
      _ = top := by simp [hi]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hp

theorem cardinal (T:Finset J) (sub:T⊆Q) (size:T.card≤2097152)
    (lower:∀i∈S,4000000000000000≤ gram T f i i)
    (diag:∀i∈S,gram Q f i i≤8000000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→ gram Q f i j≤2250000000000) :
    S.card≤90000000000 := by
  have u := phi_upper S Q f diag pair
  simp only [phi,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,top] at u
  have c := cube S Q f
  have q := square S Q f T sub size lower
  by_contra fail
  have nn : (90000000000:ℤ)*(S.card:ℤ)<(S.card:ℤ)^2 := by
    rw [sq]
    exact mul_lt_mul_of_pos_right (by omega) (by omega)
  have n : (0:ℤ)<(S.card:ℤ) := by omega
  linarith only [u,c,q,nn,n]

end Sphere47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthSphere47

-- Source unit FourthCoord47.lean
section UnitOfFourthCoord47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

namespace Sphere47

abbrev Coord (L:Type*) := Σ _ : Option L, List L

noncomputable def read (P:L[X]) (k:Option L) : L[X] :=
  match k with
  | none => reflect 1048575 P
  | some z => taylor z P

def earned (P:L[X]) (k:Coord L) : Prop := keyMatches k.2 (read P k.1)

variable (s:Finset (Option L)) (d:Option L→ Deck L)

noncomputable def active : Finset (Coord L) := s.sigma fun k=>(d k).keys

noncomputable def value (P:L[X]) (k:Coord L) : ℤ :=
  (if earned P k then 100000 else 0)-((d k.1).wt k.2:ℤ)

noncomputable def shared (P Q:L[X]) : Finset (Coord L) :=
  (active s d).filter fun k=>earned P k ∧ earned Q k

noncomputable def bank := ∑k∈s,(d k).cost
noncomputable def gain (P:L[X]) := ∑k∈s,(d k).reward (read P k)
noncomputable def hits (P:L[X]) := ∑k∈s,(d k).count (read P k)

theorem shared_self (P:L[X]) : (shared s d P P).card=hits s d P := by
  unfold shared active hits Deck.count
  rw [Finset.card_filter,Finset.sum_sigma]
  simp only [earned,and_self]

theorem shared_le (P Q:L[X]) (p:P.natDegree≤1048575) (q:Q.natDegree≤1048575)
    (ne:P≠Q) : (shared s d P Q).card≤1048575 := by
  have pos (k:Coord L) (hk:k∈shared s d P Q) : 0< k.2.length := by
    have mem := (Finset.mem_sigma.mp (Finset.mem_filter.mp hk).1).2
    exact List.length_pos_iff.mpr ((d k.1).pos _ mem)
  refine shared_prefix_count P Q _ p q ne (shared s d P Q) Sigma.fst (fun k=>k.2.length-1) ?_ ?_
  · rintro ⟨i,u⟩ hu ⟨j,v⟩ hv eq
    have pu := pos _ hu
    have pv := pos _ hv
    have up := (Finset.mem_filter.mp hu).2.1
    have vp := (Finset.mem_filter.mp hv).2.1
    change (i,u.length-1)=(j,v.length-1) at eq
    obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    change 0< u.length at pu
    change 0< v.length at pv
    have h : u=v := by
      refine List.ext_get (by omega) ?_
      intro a ha hb
      exact (up ⟨a,ha⟩).symm.trans (vp ⟨a,hb⟩)
    rw [h]
  · intro k hk
    have lg := pos _ hk
    obtain ⟨up,vp⟩ := (Finset.mem_filter.mp hk).2
    have h : X^(k.2.length-1+1)∣read P k.1-read Q k.1 := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      have u : i< k.2.length := by omega
      rw [coeff_sub,sub_eq_zero]
      exact (up ⟨i,u⟩).trans (vp ⟨i,u⟩).symm
    cases e : k.1 with
    | none => simpa [e,read,reflect_sub] using h
    | some z => simpa [e,read,map_sub] using h

end Sphere47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthCoord47

-- Source unit FourthCoordGram47.lean
section UnitOfFourthCoordGram47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

namespace Sphere47

variable (s:Finset (Option L)) (d:Option L→ Deck L)

theorem gram_id (P Q:L[X]) :
    gram (active s d) (value d) P Q =
      (bank s d:ℤ)+10000000000*((shared s d P Q).card:ℤ)-
        100000*((gain s d P:ℤ)+(gain s d Q:ℤ)) := by
  unfold gram bank shared gain active Deck.cost Deck.reward
  rw [Finset.card_filter,Finset.sum_sigma,Finset.sum_sigma]
  push_cast
  simp only [Finset.mul_sum, ←Finset.sum_add_distrib, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  simp only [value,earned]
  by_cases hp : keyMatches k (read P i) <;> by_cases hq : keyMatches k (read Q i) <;> simp [hp,hq] <;> ring

theorem scalar_deck47 (S:Finset (L[X]))
    (deg:∀P∈S,P.natDegree≤1048575)
    (clean:∀P∈S,bank s d+10000000000*1048575≤200000*gain s d P+2250000000000)
    (self:∀P∈S,hits s d P≤1848350)
    (T:Finset (Coord L)) (sub:T⊆active s d) (size:T.card≤2097152)
    (lower:∀P∈S,4000000000000000≤ gram T (value d) P P) :
    S.card≤90000000000 := by
  apply cardinal S (active s d) (value d) T sub size lower
  · intro P hp
    rw [gram_id,shared_self]
    have := clean P hp
    have := self P hp
    omega
  · intro P hp Q hq ne
    rw [gram_id]
    have cp := clean P hp
    have cq := clean Q hq
    have u := shared_le s d P Q (deg P hp) (deg Q hq) ne
    omega

end Sphere47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthCoordGram47

-- Source unit FourthCell47.lean
section UnitOfFourthCell47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

noncomputable def flag (p:Prop) := if p then (1:ℕ) else 0
noncomputable def exceptional (D:KerD45Data) (i:I) := flag (D.k i=2 ∧ a D i=0)
noncomputable def one (D:KerD45Data) (i:I) := flag (D.k i=1)
noncomputable def zero (D:KerD45Data) (i:I) := flag (D.k i=0)
noncomputable def three (D:KerD45Data) (i:I) := flag (3≤ D.k i)
noncomputable def hit (D:KerD45Data) (P:L[X]) (i:I) := flag (P.eval (x i)=y D i)
noncomputable def fits (D:KerD45Data) (P:L[X]) := Finset.univ.filter fun i=>P.eval (x i)=y D i
noncomputable def regular (D:KerD45Data) := Finset.univ.filter fun i=>D.k i=2 ∧ a D i≠0
noncomputable abbrev resultant47 (D:KerD45Data) := resultant (f D) (h D) 5 4

def Member (D:KerD45Data) (P:L[X]) : Prop :=
  P.natDegree≤1048575 ∧ (h D).eval P≠0 ∧ (f D).eval P=(h D).eval P*P.derivative

structure Cell (D:KerD45Data) (i:I) (d:Deck L) (c:ℕ) : Prop where
  spend : d.cost+3104700318*zero D i+1065256734*one D i ≤
    9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+
      13500000*exceptional D i+200000*c
  mark : i∈regular D → [y D i]∈d.keys ∧ d.wt [y D i]=70531
  earn : ∀ P:L[X], Member D P → rootMultiplicity (x i) ((h D).eval P) ≤ H D →
    9425*rootMultiplicity (x i) ((h D).eval P)+42256*hit D P i+10619*three D i+c ≤
      d.reward (taylor (x i) P) ∧
    d.count (taylor (x i) P)+2*hit D P i ≤
      rootMultiplicity (x i) ((h D).eval P)+4*(zero D i+one D i+exceptional D i)

def ExceptionReady47 (D:KerD45Data) := ∀ i:I,D.k i=2 → a D i=0 → ∃d c,Cell D i d c

theorem low_cell47 (ct:ChartNative47 D) (i:I) (lo:D.k i≤1) : ∃d c,Cell D i d c := by
  obtain ⟨m,shape,fo,ho,exactm⟩:=ct.low i lo
  obtain ⟨d,c,r⟩:=finite_low_deck47 (H D) (f D) (h D) (x i) (y D i)
    ct.fc ct.hc (ct.prim _) ct.rn (D.k i) m lo shape fo ho exactm (ct.hodd i) (ct.fodd i)
  have k2:D.k i≠2:=by omega
  have k3:¬3≤ D.k i:=by omega
  refine ⟨d,0,?_,?_,?_⟩
  · simp only [zero,one,three,exceptional,flag,resultant47,k2,k3,false_and,if_false]
    split_ifs at * <;> omega
  · simp [regular,k2]
  · rintro P ⟨_,pn,eq⟩ cap
    obtain ⟨g,b⟩:=r P pn eq cap
    simp only [hit,zero,one,three,exceptional,flag,k2,k3,false_and,if_false]
    split_ifs at * <;> omega

theorem regular_cell47 (ct:ChartNative47 D) (i:I) (k:D.k i=2) (u:a D i≠0) :
    ∃d c,Cell D i d c := by
  obtain ⟨fib,_,ho,ko,_⟩:=ct.two i k
  obtain ⟨d,c,key,wt,r⟩:=regular_deck47 (H D) (f D) (h D) (x i) (y D i) (a D i)
    ct.fc ct.hc u ct.rn ho ko fib
  refine ⟨d,0,?_,fun _=>⟨key,wt⟩,?_⟩
  · simpa [zero,one,three,exceptional,flag,resultant47,k,u] using c
  · rintro P ⟨_,pn,eq⟩ cap
    obtain ⟨g,b⟩:=r P pn eq cap
    simp [hit,zero,one,three,exceptional,flag,k,u]
    split_ifs at * <;> omega

private theorem third_cost47 (d n:ℕ) (c:d≤9425^2*n+7423911875) :
  d+3104700318*0+1065256734*0 ≤ 9425^2*n+3997485086+3426426789*1+13500000*0+200000*0 := by
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.add_assoc]
    exact c
private theorem third_reward47 (n r b:ℕ) (r0:9425*n+42256+10619≤ r) (k:b+2≤ n) :
  9425*n+42256*1+10619*1+0≤ r ∧ b+2*1≤ n+4*(0+0+0):=by omega

theorem third_cell47 (ct:ChartNative47 D) (i:I) (k:D.k i=3) :
    ∃d c,Cell D i d c := by
  obtain ⟨ho,he,ko⟩:=ct.three i k
  obtain ⟨d,c,r⟩:=third_deck47 (H D) (f D) (h D) (x i) (y D i)
    ct.fc ct.hc ct.rn ho he ko
  have zz : zero D i=0:=by simp [zero,flag,k]
  have oo : one D i=0:=by simp [one,flag,k]
  have tt : three D i=1:=by simp [three,flag,k]
  have ee : exceptional D i=0:=by simp [exceptional,flag,k]
  refine ⟨d,0,?_,?_,?_⟩
  · rw [zz,oo,tt,ee]
    exact third_cost47 _ _ c
  · simp [regular,k]
  · rintro P ⟨_,pn,eq⟩ cap
    have fit:=ct.force i k P eq
    obtain ⟨g,b⟩:=r P fit pn eq cap
    have hh : hit D P i=1:=by simp [hit,flag,fit]
    rw [zz,oo,tt,ee,hh]
    exact third_reward47 _ _ _ g b

theorem cells47 (ct:ChartNative47 D) (exc:ExceptionReady47 D) (cap:∀i,D.k i≤3) :
    ∀i:I,∃d c,Cell D i d c := by
  intro i
  by_cases lo:D.k i≤1
  · exact low_cell47 ct i lo
  by_cases k:D.k i=2
  · by_cases u:a D i=0
    · exact exc i k u
    · exact regular_cell47 ct i k u
  · have := cap i
    exact third_cell47 ct i (by omega)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthCell47

-- Source unit FourthCellSums47.lean
section UnitOfFourthCellSums47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

noncomputable abbrev err (D:KerD45Data) := ∑i,exceptional D i

structure Area (D:KerD45Data) : Prop where
  low : D.n0+D.n1≤7152
  high : D.n3≤5070
  exc : err D≤45000
  cap : H D≤4500300
  ok : 325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-
     1065256734*(D.n1:ℤ)+1302626789*(D.n3:ℤ)+13500000*(err D:ℤ)≤2250000000000

theorem flag_sum (p:I→ Prop) [DecidablePred p] : (∑i,flag (p i))=(Finset.univ.filter p).card := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs <;> rfl

theorem sums0 (D:KerD45Data) : (∑i,zero D i)=D.n0 := by
  unfold KerD45Data.n0 zero
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs <;> rfl

theorem sums1 (D:KerD45Data) : (∑i,one D i)=D.n1 := by
  unfold KerD45Data.n1 one
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs <;> rfl

theorem sums3 (D:KerD45Data) : (∑i,three D i)=D.n3 := by
  unfold KerD45Data.n3 three
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs <;> rfl

theorem sumsH (D:KerD45Data) (P:L[X]) : (∑i,hit D P i)=(fits D P).card := flag_sum _

theorem sumsR (D:KerD45Data) :
    (regular D).card + D.n0+D.n1+D.n3+err D=2097152 := by
  rw [←sums0,←sums1,←sums3,regular,←flag_sum]
  unfold err
  simp only [←Finset.sum_add_distrib]
  calc
    _ = ∑_i:I,(1:ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold zero one three exceptional flag
      by_cases a0:a D i=0
      · simp only [a0,ne_eq,not_true_eq_false,and_false,and_true,if_false]
        split_ifs <;> omega
      · simp only [a0,ne_eq,not_false_eq_true,and_false,and_true,if_false]
        split_ifs <;> omega
    _ = _ := by simp [BinaryIRSProfile.card_index]

theorem reg_card (ar:Area D) : 2039930 ≤ (regular D).card ∧ (regular D).card≤2097152 := by
  have := sumsR D
  obtain ⟨l,h,e,_⟩:=ar
  omega

theorem cell_cost47 (d:I→ Deck L) (c:I→ℕ) (u:∀i,Cell D i (d i) (c i)) :
    (∑i,(d i).cost)+3104700318*D.n0+1065256734*D.n1 ≤
    9425^2*(∑i,rootMultiplicity (x i) (resultant47 D))+3997485086*2097152+3426426789*D.n3+
      13500000*err D+200000*∑i,c i := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(u i).spend)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,Finset.sum_const,
    Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at h
  rw [Nat.mul_comm 3997485086 2097152]
  exact h

theorem member_cap (ct:ChartNative47 D) (P:L[X]) (m:Member D P) :
    ((h D).eval P).natDegree≤ H D :=
  eval_degree_le_of_cap 1048575 _ _ _ m.1 ct.hw

theorem mult_cap (ct:ChartNative47 D) (P:L[X]) (m:Member D P) (z:L) :
    rootMultiplicity z ((h D).eval P) ≤ H D := by
  have ld := natDegree_le_of_dvd (pow_rootMultiplicity_dvd ((h D).eval P) z) m.2.1
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at ld
  exact ld.trans (member_cap ct P m)

theorem cell_gain47 (ct:ChartNative47 D) (d:I→ Deck L) (c:I→ℕ) (u:∀i,Cell D i (d i) (c i))
    (P:L[X]) (m:Member D P) :
    9425*(∑i,rootMultiplicity (x i) ((h D).eval P))+42256*(fits D P).card+10619*D.n3+(∑i,c i) ≤
      ∑i,(d i).reward (taylor (x i) P) ∧
    (∑i,(d i).count (taylor (x i) P))+2*(fits D P).card ≤
      (∑i,rootMultiplicity (x i) ((h D).eval P))+4*(D.n0+D.n1+err D) := by
  have k (i:I):=(u i).earn P m (mult_cap ct P m _)
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(k i).1)
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(k i).2)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,sumsH] at a b
  exact ⟨a,b⟩

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthCellSums47

-- Source unit FourthPool47.lean
section UnitOfFourthPool47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

noncomputable def points (D:KerD45Data) (S:Finset L[X]) : Finset L :=
  ((Finset.univ.image x) ∪ (resultant47 D).roots.toFinset) ∪
    (S.biUnion fun P=>((h D).eval P).roots.toFinset)

noncomputable def pool (D:KerD45Data) (S:Finset L[X]) : Finset (Option L) :=
  insert none ((points D S).image some)

noncomputable def stamp (i:I) := some (x i)
noncomputable def grid : Finset (Option L) := Finset.univ.image stamp
noncomputable def rest (D:KerD45Data) (S:Finset L[X]) := pool D S \ grid

theorem x_inj : Function.Injective x := ι.injective.comp BinaryIRSProfile.domain.injective
theorem stamp_inj : Function.Injective stamp := fun _ _ h=>x_inj (Option.some.inj h)

theorem stamp_mem (D:KerD45Data) (S:Finset L[X]) (i:I) : stamp i∈pool D S := by
  refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_)
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))

theorem grid_sub (D:KerD45Data) (S:Finset L[X]) : grid ⊆ pool D S := by
  intro u hu
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
  exact stamp_mem _ _ i

theorem split_sum (D:KerD45Data) (S:Finset L[X]) (g:Option L→ℕ) :
    (∑k∈pool D S,g k)=(∑i,g (stamp i))+(∑k∈rest D S,g k) := by
  have eg : (∑k∈grid,g k)=∑i,g (stamp i) :=
    Finset.sum_image stamp_inj.injOn
  rw [←eg,rest,add_comm,Finset.sum_sdiff (grid_sub D S)]

noncomputable def mass (p:L[X]) (cap:ℕ) (k:Option L) : ℕ :=
  match k with
  | none => cap-p.natDegree
  | some z => rootMultiplicity z p

theorem mass_sum (D:KerD45Data) (S:Finset L[X]) (p:L[X]) (cap:ℕ)
    (bound:p.natDegree≤ cap) (inc:p.roots.toFinset⊆points D S) :
    (∑k∈pool D S,mass p cap k)=cap := by
  have no : none∉(points D S).image some := by simp
  rw [pool,Finset.sum_insert no,Finset.sum_image (show Function.Injective (some:L→ Option L) from
    fun _ _ h=>Option.some.inj h).injOn]
  change cap-p.natDegree+(∑z∈points D S,rootMultiplicity z p)=cap
  have total : (∑z∈points D S,rootMultiplicity z p)=p.natDegree := by
    simp_rw [←count_roots]
    rw [←Finset.sum_subset inc]
    · rw [Multiset.toFinset_sum_count_eq,(IsAlgClosed.splits p).natDegree_eq_card_roots]
    · intro z _ hz
      exact Multiset.count_eq_zero.mpr (fun hm=>hz (Multiset.mem_toFinset.mpr hm))
  rw [total]
  exact Nat.sub_add_cancel bound

theorem mass_r (ct:ChartNative47 D) (S:Finset L[X]) :
    (∑i,rootMultiplicity (x i) (resultant47 D))+
      (∑k∈rest D S,mass (resultant47 D) (R D) k)=R D := by
  have h0:=mass_sum D S (resultant47 D) (R D) ct.rd (fun _ hz=>
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hz))))
  rw [split_sum] at h0
  exact h0

theorem mass_h (ct:ChartNative47 D) (S:Finset L[X]) (P:L[X]) (m:Member D P) (hp:P∈S) :
    (∑i,rootMultiplicity (x i) ((h D).eval P))+
      (∑k∈rest D S,mass ((h D).eval P) (H D) k)=H D := by
  have h0:=mass_sum D S ((h D).eval P) (H D) (member_cap ct P m) (fun _ hz=>
    Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨P,hp,hz⟩)))
  rw [split_sum] at h0
  exact h0

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthPool47

-- Source unit FourthJohnson47.lean
section UnitOfFourthJohnson47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

theorem high_list47 (D:KerD45Data) (S : Finset (L[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY) (many : ∀ P ∈ S, 1483000 ≤ (fits D P).card) :
    S.card ≤ 3402 := by
  classical
  by_cases h0 : S.card = 0
  · omega
  have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero h0
  let m (i : I) : ℕ := (S.filter fun P => P.eval (x i) = y D i).card
  have hsum_m : ∑ i : I, m i = ∑ P ∈ S, (fits D P).card := by
    simp only [m, Sphere47.fits, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hT_ge : 1483000 * S.card ≤ ∑ i : I, m i := by
    rw [hsum_m]
    calc 1483000 * S.card = ∑ _P ∈ S, 1483000 := by simp [Nat.mul_comm]
      _ ≤ ∑ P ∈ S, (fits D P).card := Finset.sum_le_sum many
  have hpair_each (P Q : L[X]) (hP : P ∈ S) (hQ : Q ∈ S) (hne : P ≠ Q) :
      (Finset.univ.filter fun i : I => P.eval (x i) = y D i ∧
        Q.eval (x i) = y D i).card ≤ wY := by
    have hDne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hDdeg : (P - Q).natDegree ≤ wY :=
      (Polynomial.natDegree_sub_le P Q).trans (max_le (deg P hP) (deg Q hQ))
    let F := Finset.univ.filter fun i : I => P.eval (x i) = y D i ∧
      Q.eval (x i) = y D i
    have himg : F.image x ⊆ (P - Q).roots.toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have ⟨hp, hq⟩ := (Finset.mem_filter.mp hi).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hDne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hp, hq, sub_self]
    calc F.card = (F.image x).card :=
          (Finset.card_image_of_injective F x_inj).symm
      _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card himg
      _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P - Q).natDegree := Polynomial.card_roots' _
      _ ≤ wY := hDdeg
  have hpair_sum : ∑ i : I, m i * (m i - 1) ≤ S.card * (S.card - 1) * wY := by
    let offDiag := S.offDiag
    have h1 (i : I) : m i * (m i - 1) =
        (offDiag.filter fun pq => pq.1.eval (x i) = y D i ∧
          pq.2.eval (x i) = y D i).card := by
      let Fi := S.filter fun P => P.eval (x i) = y D i
      have hcard : Fi.offDiag.card = m i * m i - m i := Finset.offDiag_card (s := Fi)
      have heq : Fi.offDiag = offDiag.filter fun pq =>
          pq.1.eval (x i) = y D i ∧ pq.2.eval (x i) = y D i := by
        ext ⟨P, Q⟩
        simp only [Fi, offDiag, Finset.mem_offDiag, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hP, hp⟩, ⟨hQ, hq⟩, hne⟩; exact ⟨⟨hP, hQ, hne⟩, hp, hq⟩
        · rintro ⟨⟨hP, hQ, hne⟩, hp, hq⟩; exact ⟨⟨hP, hp⟩, ⟨hQ, hq⟩, hne⟩
      rw [← heq, hcard, Nat.mul_sub_one]
    simp_rw [h1]
    have hswap : (∑ i : I, (offDiag.filter fun pq =>
          pq.1.eval (x i) = y D i ∧ pq.2.eval (x i) = y D i).card) =
        ∑ pq ∈ offDiag, (Finset.univ.filter fun i : I =>
          pq.1.eval (x i) = y D i ∧ pq.2.eval (x i) = y D i).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    rw [hswap]
    calc ∑ pq ∈ offDiag, (Finset.univ.filter fun i : I =>
            pq.1.eval (x i) = y D i ∧ pq.2.eval (x i) = y D i).card
        ≤ ∑ _pq ∈ offDiag, wY := Finset.sum_le_sum fun pq hpq => by
          obtain ⟨h1', h2', hne⟩ := Finset.mem_offDiag.mp hpq
          exact hpair_each pq.1 pq.2 h1' h2' hne
      _ = offDiag.card * wY := by simp
      _ = S.card * (S.card - 1) * wY := by rw [Finset.offDiag_card (s := S), Nat.mul_sub_one]
  have hCS : ((∑ i : I, (m i : ℤ)) ^ 2) ≤ (Fintype.card I : ℤ) * ∑ i : I, (m i : ℤ) ^ 2 := by
    simpa only [Finset.card_univ,one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun _ => (1:ℤ)) (fun i => (m i:ℤ))
  have hsq (i : I) : (m i : ℤ) ^ 2 = ((m i * (m i - 1) : ℕ) : ℤ) + (m i : ℤ) := by
    cases hmi : m i with
    | zero => simp
    | succ k => push_cast; ring
  have hsum_sq : ∑ i : I, (m i : ℤ) ^ 2 =
      ((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) + (∑ i : I, (m i : ℤ)) := by
    simp_rw [hsq, Finset.sum_add_distrib, Nat.cast_sum]
  rw [hsum_sq, BinaryIRSProfile.card_index] at hCS
  let T : ℤ := ∑ i : I, (m i : ℤ)
  let numLabels : ℤ := (S.card : ℤ)
  have hCS' : T ^ 2 ≤ 2097152 * (((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) + T) := by
    simpa only [T, Nat.cast_ofNat] using hCS
  have hT_geZ : 1483000 * numLabels ≤ T := by
    have h1 : ((1483000 * S.card : ℕ) : ℤ) ≤ ((∑ i : I, m i : ℕ) : ℤ) := by exact_mod_cast hT_ge
    simpa only [T, numLabels, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using h1
  have hpairZ : ((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) ≤ numLabels * (numLabels - 1) * 1048575 := by
    have h1 : ((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) ≤ ((S.card * (S.card - 1) * wY : ℕ) : ℤ) := by
      exact_mod_cast hpair_sum
    have hsub : ((S.card - 1 : ℕ) : ℤ) = numLabels - 1 := by dsimp [numLabels]; omega
    have h2 : ((S.card * (S.card - 1) * wY : ℕ) : ℤ) = numLabels * (numLabels - 1) * 1048575 := by
      push_cast [wY]; rw [hsub]
    exact h1.trans_eq h2
  have hLZ : 1 ≤ numLabels := by dsimp [numLabels]; exact_mod_cast hS1
  have hmono : (1483000 * numLabels) ^ 2 - 2097152 * (1483000 * numLabels) ≤ T ^ 2 - 2097152 * T := by
    have hdiff : T ^ 2 - 2097152 * T - ((1483000 * numLabels) ^ 2 - 2097152 * (1483000 * numLabels)) =
        (T - 1483000 * numLabels) * (T + 1483000 * numLabels - 2097152) := by ring
    have hpos1 : 0 ≤ T - 1483000 * numLabels := by linarith only [hT_geZ]
    have hpos2 : 0 ≤ T + 1483000 * numLabels - 2097152 := by linarith only [hT_geZ, hLZ]
    nlinarith only [hdiff, hpos1, hpos2]
  have hquad : (1483000 * numLabels) ^ 2 - 2097152 * (1483000 * numLabels) ≤ 2097152 * (numLabels * (numLabels - 1) * 1048575) := by
    linarith only [hCS', hpairZ, hmono]
  have hfin : numLabels ≤ 3402 := by nlinarith only [hquad, hLZ]
  dsimp [numLabels] at hfin
  exact_mod_cast hfin


end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthJohnson47

-- Source unit FourthBundle47.lean
section UnitOfFourthBundle47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

structure Outside (D:KerD45Data) (k:Option L) (d:Deck L) : Prop where
  spend : d.cost≤9425^2*mass (resultant47 D) (R D) k
  earn : ∀P:L[X], Member D P →
    9425*mass ((h D).eval P) (H D) k≤ d.reward (read P k) ∧
    d.count (read P k)≤ mass ((h D).eval P) (H D) k

theorem outside47 (ct:ChartNative47 D) (k:Option L) : ∃d,Outside D k d := by
  cases k with
  | none =>
    have lo:=D.hWF_lo
    norm_num [wY] at lo
    obtain ⟨d,c,r⟩:=infinity_deck47 (H D) 1048575 D.W_F (H D) (R D)
      (f D) (h D) (by decide) (by unfold H;omega) (by unfold R H;omega)
      ct.fc ct.hc.le ct.fw ct.hw ct.rn ct.rd ct.inf
    refine ⟨d,c,?_⟩
    rintro P ⟨dp,hn,eq⟩
    exact r P dp hn eq (Nat.sub_le _ _)
  | some z =>
    obtain ⟨d,c,r⟩:=outside_deck47 (H D) (f D) (h D) z ct.fc ct.hc (ct.prim z) ct.rn
    exact ⟨d,c,fun P hp=>r P hp.2.1 hp.2.2 (mult_cap ct P hp z)⟩

structure Bundle (D:KerD45Data) where
  d : Option L→ Deck L
  c : Option L→ℕ
  cell : ∀i,Cell D i (d (stamp i)) (c (stamp i))
  outside : ∀k∉grid,Outside D k (d k)

theorem bundle47 (ct:ChartNative47 D) (exc:ExceptionReady47 D) (cap:∀i,D.k i≤3) :
    Nonempty (Bundle D) := by
  have every (k:Option L) : ∃d c,(∀i,stamp i=k→ Cell D i d c) ∧ (k∉grid→ Outside D k d) := by
    by_cases h:k∈grid
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨d,c,u⟩:=cells47 ct exc cap i
      refine ⟨d,c,?_,fun n=>(n h).elim⟩
      intro j eq
      obtain rfl:=stamp_inj eq
      exact u
    · obtain ⟨d,g⟩:=outside47 ct k
      refine ⟨d,0,?_,fun _=>g⟩
      rintro i rfl
      exact (h (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
  choose d c cell out using every
  exact ⟨⟨d,c,fun i=>cell _ i rfl,out⟩⟩

namespace Bundle

variable (b:Bundle D) (S:Finset L[X])

noncomputable def fee := ∑i,b.c (stamp i)

theorem spend (ct:ChartNative47 D) :
    bank (pool D S) b.d+3104700318*D.n0+1065256734*D.n1 ≤
    9425^2*R D+3997485086*2097152+3426426789*D.n3+13500000*err D+200000*b.fee := by
  have gr:=cell_cost47 _ _ b.cell
  have ot:=Finset.sum_le_sum (s:=rest D S) (fun k hk=>(b.outside k (Finset.mem_sdiff.mp hk).2).spend)
  rw [←Finset.mul_sum] at ot
  have tot:=mass_r ct S
  unfold bank fee
  rw [split_sum]
  omega

theorem earn (ct:ChartNative47 D) (P:L[X]) (m:Member D P) (hp:P∈S) :
    9425*H D+42256*(fits D P).card+10619*D.n3+b.fee ≤ gain (pool D S) b.d P ∧
    hits (pool D S) b.d P+2*(fits D P).card≤ H D+4*(D.n0+D.n1+err D) := by
  obtain ⟨g,c⟩:=cell_gain47 ct _ _ b.cell P m
  have aux (k:Option L) (hk:k∈rest D S):=(b.outside k (Finset.mem_sdiff.mp hk).2).earn P m
  have og:=Finset.sum_le_sum (s:=rest D S) (fun k hk=>(aux k hk).1)
  have oc:=Finset.sum_le_sum (s:=rest D S) (fun k hk=>(aux k hk).2)
  rw [←Finset.mul_sum] at og
  have tot:=mass_h ct S P m hp
  unfold gain hits fee
  rw [split_sum,split_sum]
  simp only [stamp,read] at g c og oc ⊢
  omega

end Bundle

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthBundle47
