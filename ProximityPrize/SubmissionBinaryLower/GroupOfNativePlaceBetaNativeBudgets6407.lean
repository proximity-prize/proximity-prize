import ProximityPrize.SubmissionBinaryLower.NativePlaceOddDegree6407
import ProximityPrize.SubmissionBinaryLower.P0Profile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceNormalize6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBeta6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407

-- Source unit NativePlaceOddGlobal6407.lean
section UnitOfNativePlaceOddGlobal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407P0Profile B6407ExteriorNative
open B6407ScaledShearPullback B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "ι" => (algebraMap K L)

/-- The native global 27-fold charge. Original nodes and exterior roots spend
the same leading and resultant degrees. The exterior content refund uses the
unspent native witness graph degree. -/
theorem native_global_odd_degree_charge (D : KerD45Data) (site : I → OddChargeSite)
    (original : ∀ i : I, let x := BinaryIRSProfile.domain i
      27*(((D.gj 2).rootMultiplicity x : ℤ)%2) ≤ 7*((D.gj 2).rootMultiplicity x : ℤ) +
        2*((D.ResY.rootMultiplicity x : ℤ)-(site i).base)+(site i).allowance)
    (ext : ∀ x : L, (∀ i : I, ι (BinaryIRSProfile.domain i) ≠ x) →
      27*((((D.gj 2).map ι).rootMultiplicity x : ℤ)%2) ≤
        7*(((D.gj 2).map ι).rootMultiplicity x : ℤ) + 2*((D.ResY.map ι).rootMultiplicity x : ℤ) +
        (if ((spatialContent D).map ι).IsRoot x then (10 : ℤ) else 0)) :
    27*((denominator (D.gj 2)).natDegree : ℤ) ≤
      7*((D.gj 2).natDegree : ℤ) + 2*((D.ResY.natDegree : ℤ) - ∑ i : I, (site i).base) +
        10*((D.W_F-wY+1-fitLoad D : ℕ) : ℤ) + ∑ i : I, (site i).allowance := by
  let a := (D.gj 2).map ι
  let R := D.ResY.map ι
  let ϕ : I ↪ L := ⟨fun i => ι (BinaryIRSProfile.domain i), ι.injective.comp BinaryIRSProfile.domain.injective⟩
  let dom := (Finset.univ : Finset I).map ϕ
  let E := a.roots.toFinset \ dom
  let S := dom ∪ E
  let T := E.filter ((spatialContent D).map ι).IsRoot
  have dis : Disjoint dom E := Finset.disjoint_sdiff
  have cover : a.roots.toFinset ⊆ S := by
    intro x hx
    by_cases h : x ∈ dom
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have away (x : L) (hx : x ∈ E) (i : I) : ι (BinaryIRSProfile.domain i) ≠ x := by
    intro eq
    apply (Finset.mem_sdiff.mp hx).2
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩
  have tcap := exterior_content_card_le (D := D) T
    (fun x hx => away x (Finset.mem_filter.mp hx).1) (fun x hx => (Finset.mem_filter.mp hx).2)
  let defect (x : L) := 27*((a.rootMultiplicity x : ℤ)%2) -
    7*(a.rootMultiplicity x : ℤ) - 2*(R.rootMultiplicity x : ℤ)
  have orig : (∑ x ∈ dom, defect x) ≤ (∑ i : I, (site i).allowance) - 2*(∑ i : I, (site i).base) := by
    have d (i : I) : defect (ϕ i) ≤ (site i).allowance - 2*(site i).base := by
      have loc := original i
      dsimp only at loc
      change 27*(((a.rootMultiplicity (ι (BinaryIRSProfile.domain i))) : ℤ)%2) -
        7*(a.rootMultiplicity (ι (BinaryIRSProfile.domain i)) : ℤ) -
        2*(R.rootMultiplicity (ι (BinaryIRSProfile.domain i)) : ℤ) ≤ _
      dsimp only [a,R]
      rw [← eq_rootMultiplicity_map ι.injective, ← eq_rootMultiplicity_map ι.injective]
      omega
    rw [show dom = Finset.univ.map ϕ from rfl, Finset.sum_map]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => d i)).trans_eq (by
      simp only [Finset.sum_sub_distrib, Finset.mul_sum])
  have exterior : (∑ x ∈ E, defect x) ≤ 10*(T.card : ℤ) := by
    have d (x : L) (hx : x ∈ E) : defect x ≤ if ((spatialContent D).map ι).IsRoot x then 10 else 0 := by
      have h := ext x (away x hx)
      change 27*((a.rootMultiplicity x : ℤ)%2) ≤
        7*(a.rootMultiplicity x : ℤ)+2*(R.rootMultiplicity x : ℤ)+_ at h
      dsimp only [defect]
      omega
    calc
      _ ≤ ∑ x ∈ E, if ((spatialContent D).map ι).IsRoot x then (10 : ℤ) else 0 := Finset.sum_le_sum d
      _ = _ := by simp [T, mul_comm]
  have sumDef : (∑ x ∈ S, defect x) ≤ (∑ i : I, (site i).allowance) - 2*(∑ i : I, (site i).base)+
      10*((D.W_F-wY+1-fitLoad D : ℕ) : ℤ) := by
    rw [show S=dom∪E from rfl, Finset.sum_union dis]
    omega
  have aDeg := sum_multiplicities_le_degree a S
  have rDeg := sum_multiplicities_le_degree R S
  rw [show a.natDegree = (D.gj 2).natDegree from natDegree_map_eq_of_injective ι.injective _] at aDeg
  rw [show R.natDegree = D.ResY.natDegree from natDegree_map_eq_of_injective ι.injective _] at rDeg
  have tau := reduced_leading_degree_eq_odd_sum ι (D.gj 2) D.g2_ne_zero S cover
  change (denominator (D.gj 2)).natDegree = ∑ x ∈ S, (a.rootMultiplicity x)%2 at tau
  have tauCast : ((denominator (D.gj 2)).natDegree : ℤ) =
      ∑ x ∈ S, (a.rootMultiplicity x : ℤ)%2 := by exact_mod_cast tau
  have aCast : ((∑ x ∈ S, a.rootMultiplicity x : ℕ) : ℤ) ≤ (D.gj 2).natDegree := by exact_mod_cast aDeg
  have rCast : ((∑ x ∈ S, R.rootMultiplicity x : ℕ) : ℤ) ≤ D.ResY.natDegree := by exact_mod_cast rDeg
  simp only [defect, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    ← tauCast] at sumDef
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceOddGlobal6407

-- Source unit NativePlaceOddExterior6407.lean
section UnitOfNativePlaceOddExterior6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative
open B6407ExteriorHasse B6407TerminalResultant B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 2300000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "F" => FractionRing L[X]
local notation "embedK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] F)

/-- The native exterior charge after scalar extension. The flat lift is used
only for finite orders, so no restriction on the plane poles is needed. -/
theorem native_exterior_odd_charge {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0) (T rootK : E) (tn : T≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (normalize : rootK=planeMap (D.gj 2)*T^2)
    (det : (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2)
    (x : L) (outside : ∀ i : I, embedK (BinaryIRSProfile.domain i)≠x) :
    27*((((D.gj 2).map embedK).rootMultiplicity x : ℤ)%2) ≤
      7*(((D.gj 2).map embedK).rootMultiplicity x : ℤ)+2*((D.ResY.map embedK).rootMultiplicity x : ℤ)+
      (if ((spatialContent D).map embedK).IsRoot x then (10 : ℤ) else 0) := by
  let A := (D.gj 2).map embedK
  let B := (D.gj 1).map embedK
  let C₀ := (D.gj 0).map embedK
  let P := p.map embedK
  let Q := q.map embedK
  let R := r.map embedK
  let M := Ndom.map embedK
  let δ₀ := S.p.comp (X^2)
  let δ := δ₀.map embedK
  let v := extend embedK (planeValue S)
  let t := extend embedK T
  let κ := extend embedK rootK
  have non (poly : L[X]) (poly_ne : poly≠0) : J poly≠0 :=
    fun e => poly_ne ((IsFractionRing.injective L[X] F) (by simpa using e))
  have an : A≠0 := (Polynomial.map_ne_zero_iff (embedK).injective).mpr D.g2_ne_zero
  have bne : B≠0 := (Polynomial.map_ne_zero_iff (embedK).injective).mpr bn
  have qne : Q≠0 := (Polynomial.map_ne_zero_iff (embedK).injective).mpr qn
  have mu : M.eval x≠0 := map_locator_at x outside
  have mn : M≠0 := fun z => mu (by simp [z])
  have m₀ : Ndom≠0 := fun z => mn (by simp [M,z])
  have ordM : ord x (J M)=OddChargeSite.exterior.isNode := by
    rw [ord_algebraMap,rootMultiplicity_eq_zero mu]
    rfl
  have dn : δ≠0 := (Polynomial.map_ne_zero_iff (embedK).injective).mpr
    (fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z))
  obtain ⟨liftY,yflat,_,vne,hne,pne,rne⟩ := exists_flat_quartic_lift x 0 (J A) (J B) (J C₀)
    (J P) (J Q) (J R) v (non _ an) (non _ qne)
  let h := A*liftY^4+B*liftY^2+C₀
  let U := S.R.map embedK+δ*liftY
  let V := v+J liftY
  let p' := P+Q*liftY
  let r' := R+Q*liftY^2
  have hn : h≠0 := fun z => hne (by simpa only [h,map_add,map_mul,map_pow,map_zero] using congrArg J z)
  have pn' : p'≠0 := fun z => pne (by simpa only [p',map_add,map_mul,map_zero] using congrArg J z)
  have rn' : r'≠0 := fun z => rne (by simpa only [r',map_add,map_mul,map_pow,map_zero] using congrArg J z)
  have ve : V=J U/J δ := by
    have := non _ dn
    unfold V v planeValue U
    simp only [map_div₀,extend_algebraMap,map_add,map_mul]
    change J (S.R.map embedK)/J δ+J liftY=(J (S.R.map embedK)+J δ*J liftY)/J δ
    field_simp
  have un : U≠0 := fun z => vne (by change V=0; rw [ve,z,map_zero,zero_div])
  have pd : P^2=(A*C₀).derivative := by
    simpa only [P,A,C₀,Polynomial.map_pow,Polynomial.map_mul,← derivative_map] using congrArg (Polynomial.map embedK) p2
  have qd : Q^2=(A*B).derivative := by
    simpa only [Q,A,B,Polynomial.map_pow,Polynomial.map_mul,← derivative_map] using congrArg (Polynomial.map embedK) q2
  have rd : R^2=(B*C₀).derivative := by
    simpa only [R,B,C₀,Polynomial.map_pow,Polynomial.map_mul,← derivative_map] using congrArg (Polynomial.map embedK) r2
  obtain ⟨pS,rS⟩ := shifted_wronskian_squares A B C₀ P Q R liftY pd qd rd
  let gj (j : Fin 3) := (D.gj j).map embedK
  have row (j : Fin 3) : δ ∣ (gj j*U).derivative := by
    have flatδ : δ.derivative=0 := by
      unfold δ δ₀
      rw [derivative_map,derivative_comp_square,Polynomial.map_zero]
    have native := congrArg (Polynomial.map embedK) (syzygy_derivative S j)
    simp only [Polynomial.map_mul,← derivative_map] at native
    change (gj j*S.R.map embedK).derivative=δ* _ at native
    unfold U
    rw [mul_add,derivative_add,native,derivative_mul,derivative_mul,flatδ,yflat]
    simp only [zero_mul,mul_zero,add_zero]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have h0 : h*U=(A*U)*liftY^4+(B*U)*liftY^2+C₀*U := by unfold h; ring
  have hRow : δ ∣ (h*U).derivative := by
    rw [h0,derivative_add,derivative_add,derivative_mul (f:=A*U),derivative_mul (f:=B*U),
      derivative_fourth,derivative_square,mul_zero,mul_zero,add_zero,add_zero]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (row 2) _) (dvd_mul_of_dvd_left (row 1) _)) (row 0)
  have cp := mixed_wronskian_contact x A h U δ p' 0 0 un dn pn' pS
    (by simpa only [pow_zero,one_mul] using row 2) (by simpa only [pow_zero,one_mul] using hRow)
  have cr := mixed_wronskian_contact x B h U δ r' 0 0 un dn rn' rS
    (by simpa only [pow_zero,one_mul] using row 1) (by simpa only [pow_zero,one_mul] using hRow)
  rw [← ve] at cp cr
  have Kn : t≠0 := (_root_.map_ne_zero (extend embedK)).mpr tn
  have norm' : κ=J A*t^2 := by
    simpa only [κ,t,A,map_mul,map_pow,extend_algebraMap] using congrArg (extend embedK) normalize
  have eqd : (J P)^2+J Q*J R=(J M)^2*κ^2 := by
    simpa only [P,Q,R,M,κ,map_add,map_mul,map_pow,extend_algebraMap] using congrArg (extend embedK) det
  have pa : planeMap (D.gj 2*D.gj 0).derivative=(planeMap p)^2 := by rw [← p2,map_pow]
  have qb : planeMap (D.gj 2*D.gj 1).derivative=(planeMap q)^2 := by rw [← q2,map_pow]
  have rc : planeMap (D.gj 1*D.gj 0).derivative=(planeMap r)^2 := by rw [← r2,map_pow]
  have ca := native_zero_P0_centre S p0 (planeMap q) (planeMap r) (planeMap Ndom)
    (fun z => m₀ ((IsFractionRing.injective K[X] E) (by simpa using z))) qb.symm rc.symm
  have cen : J R=J Q*v^2 := by
    simpa only [R,Q,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend embedK) ca
  have cen' : J r'=J Q*V^2 := by
    simp only [r',V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
    rw [cen]
    ring
  have det' : (J p')^2+J Q*J r'=(J M)^2*κ^2 := by
    simp only [p',r',map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
    linear_combination eqd + CharTwo.two_eq_zero (R := F)*(J Q)^2*(J liftY)^2
  have res := mapped_native_resultant S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom)
    (rootK^2) pa qb rc det
  rw [(mapped_native_contact_forms S).1] at res
  simp only [quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow,← pow_mul] at res
  have resmap : J (D.ResY.map embedK)=(J A*v^4+J B*v^2+J C₀)*(J M)^8*κ^8 := by
    simpa only [A,B,C₀,v,κ,M,map_mul,map_add,map_pow,extend_algebraMap] using congrArg (extend embedK) res
  have res' : J (D.ResY.map embedK)=(J A*V^4+J B*V^2+J h)*(J M)^8*κ^8 := by
    rw [resmap, show V^4=v^4+(J liftY)^4 from add_pow_char_pow v (J liftY) 2 2,
      show V^2=v^2+(J liftY)^2 from add_pow_char v (J liftY) 2]
    simp only [h,map_add,map_mul,map_pow]
    linear_combination -CharTwo.two_eq_zero (R := F)*(J A*(J liftY)^4+J B*(J liftY)^2)*(J M)^8*κ^8
  have co := native_content_valuation D embedK x liftY
  dsimp only at co
  change min (A.rootMultiplicity x) (min (B.rootMultiplicity x) (h.rootMultiplicity x)) ≤ _ ∧
    5*min (A.rootMultiplicity x) (min (B.rootMultiplicity x) (h.rootMultiplicity x)) ≤ _ at co
  have charge := odd_leading_charge_of_translated_coefficients x OddChargeSite.exterior A B h p' Q r'
    (D.ResY.map embedK) V t (J M) κ an bne hn pn' qne rn' vne Kn (non _ mn) pS qd rS cen' norm' det' res'
    ordM (by omega) (by simpa [OddChargeSite.contact] using cp)
    (by simpa [OddChargeSite.contact] using cr) (by simp [OddChargeSite.contact])
    (by simp [OddChargeSite.contact]) trivial (by simp [OddChargeSite.base])
  simp only [OddChargeSite.content,OddChargeSite.base,OddChargeSite.allowance,sub_zero,add_zero] at charge
  dsimp only [A] at charge co
  split_ifs at charge with positive
  · have pos : 0<((spatialContent D).map embedK).rootMultiplicity x := by omega
    have ne := (Polynomial.map_ne_zero_iff (embedK).injective).mpr (content_ne D)
    rw [if_pos ((rootMultiplicity_pos ne).mp pos)]
    exact charge
  · split_ifs <;> omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceOddExterior6407

-- Source unit NativePlaceOddClassify6407.lean
section UnitOfNativePlaceOddClassify6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407HighThreeProfile
open B6407OrderOneProfile B6407TerminalResultant B6407P0Profile B6407ScaledShearPullback
open B6401ContactKerD
open B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The native type is determined by contact order and the actual slope
fibre. At order one the leading coefficient alone does not determine it. -/
noncomputable def nativeOddSite (D : KerD45Data) (i : I) : OddChargeSite :=
  if D.k i=0 then .zero else if D.k i=1 then
    if D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then .finite else .tangent
  else if D.k i=2 then
    if (D.gj 2).eval (BinaryIRSProfile.domain i)=0 then .exceptionalTwo else .regularTwo
  else .three

theorem nativeOddSite_node (D : KerD45Data) (i : I) : (nativeOddSite D i).isNode=1 := by
  unfold nativeOddSite
  split_ifs <;> rfl

theorem nativeOddSite_contact (D : KerD45Data) (i : I) (small : D.k i≤3) :
    (nativeOddSite D i).contact=(D.k i : ℤ) := by
  unfold nativeOddSite
  split_ifs <;> simp only [OddChargeSite.contact] <;> omega

theorem slope_fibre_zero_iff_of_positive {D : KerD45Data} (i : I) (pos : 1≤D.k i) (small : D.k i≤4) :
    let x := BinaryIRSProfile.domain i
    D.f1.map (evalRingHom x)=0 ↔ (D.gj 2).eval x=0 ∧ (D.gj 1).eval x=0 := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  have coeff2 : (D.f1.map (evalRingHom x)).coeff 2=(D.gj 1).eval x := by
    rw [coeff_map,D.f1_eq_sum,Fin.sum_univ_three]
    norm_num [coeff_add,coeff_C_mul_X_pow]
  have coeff4 : (D.f1.map (evalRingHom x)).coeff 4=(D.gj 2).eval x := by
    rw [coeff_map,D.f1_eq_sum,Fin.sum_univ_three]
    norm_num [coeff_add,coeff_C_mul_X_pow]
  constructor
  · intro fz
    rw [fz,coeff_zero] at coeff2 coeff4
    exact ⟨coeff4.symm,coeff2.symm⟩
  · rintro ⟨az,bz⟩
    have dv := native_horizontal_slope_contact_flat_lift (D := D) i small (C y)
      (by change (X-C x)^8 ∣ C y-C y; rw [sub_self]; exact dvd_zero _)
    have d : X-C x ∣ D.f1.eval (C y) := by
      rw [←pow_one (X-C x)]
      exact (pow_dvd_pow _ (by omega : 1≤2*D.k i-1)).trans dv
    have e := dvd_iff_isRoot.mp d
    change (D.f1.eval (C y)).eval x=0 at e
    have form : D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0 := by
      rw [D.f1_eq_sum,Fin.sum_univ_three]
      simp [eval_add,eval_mul,eval_C,eval_pow,eval_X]
      ring
    rw [form,eval_add,eval_add,eval_mul,eval_mul,az,bz,zero_mul,zero_mul,zero_add,zero_add] at e
    change (D.gj 0).eval (BinaryIRSProfile.domain i)=0 at e
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_C,Polynomial.coe_evalRingHom,az,bz,e]

theorem slope_fibre_zero_iff {D : KerD45Data} (i : I) (one : D.k i=1) :
    let x := BinaryIRSProfile.domain i
    D.f1.map (evalRingHom x)=0 ↔ (D.gj 2).eval x=0 ∧ (D.gj 1).eval x=0 :=
  slope_fibre_zero_iff_of_positive (D := D) i (by omega) (by omega)

theorem nativeOddSite_fibre {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0)
    (gate : 7*D.W_F+2097152+8 < 8*(D.n2+2*D.n3)+3*D.n3+23*wY)
    (bn : D.gj 1≠0) (i : I) (small : D.k i≤3)
    (primitive : D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (liftY : K[X]) (lift : (X-C (BinaryIRSProfile.domain i))^8 ∣ liftY-C (D.y i))
    (hn : D.f1.eval liftY≠0) :
    let x := BinaryIRSProfile.domain i
    (nativeOddSite D i).fibre ((D.gj 2).rootMultiplicity x) ((D.gj 1).rootMultiplicity x)
      ((D.f1.eval liftY).rootMultiplicity x) := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  unfold nativeOddSite
  split_ifs with h0 h1 hz h2 az
  · trivial
  · obtain ⟨a,b⟩ := (slope_fibre_zero_iff i h1).mp hz
    have A := (rootMultiplicity_pos D.g2_ne_zero).mpr a
    have B := (rootMultiplicity_pos bn).mpr b
    exact ⟨by exact_mod_cast A,by exact_mod_cast B⟩
  · have oneShape : (D.gj 2).rootMultiplicity x=0 ∨ (D.gj 1).rootMultiplicity x=0 := by
      by_cases h : (D.gj 1).eval x=0
      · have nz : (D.gj 2).eval x≠0 := fun z => hz ((slope_fibre_zero_iff i h1).mpr ⟨z,h⟩)
        exact Or.inl (rootMultiplicity_eq_zero nz)
      · exact Or.inr (rootMultiplicity_eq_zero h)
    have dv := order_one_double_of_zero_P0_nonzero_fibre S p0 i h1 hz
      (fun _ => native_fourth_normal_form_of_profile S gate)
    have dep := (le_rootMultiplicity_iff hn).mpr
      (native_slope_divisibility_of_flat_lift i 2 (by decide) liftY lift dv)
    exact ⟨oneShape.elim (fun z => Or.inl (by exact_mod_cast z))
      (fun z => Or.inr (by exact_mod_cast z)), by exact_mod_cast dep⟩
  · have A := (rootMultiplicity_pos D.g2_ne_zero).mpr az
    have B := (le_rootMultiplicity_iff bn).mpr (native_middle_contact (D := D) i)
    rw [h2] at B
    exact ⟨by exact_mod_cast A,by exact_mod_cast B⟩
  · change ((D.gj 2).rootMultiplicity x : ℤ)=0
    exact_mod_cast rootMultiplicity_eq_zero az
  · have three : D.k i=3 := by omega
    change ((D.gj 2).rootMultiplicity x : ℤ)=1
    exact_mod_cast (order_three_fibre i three (primitive three)).2.2.2

/-- Native zero-P₀ global 27-fold bound with its actual slope-fibre classes. -/
theorem native_zero_P0_global_odd_bound {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (bn : D.gj 1≠0)
    (small : ∀ i, D.k i≤3)
    (primitive : ∀ i, D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (highGate : 7*D.W_F+2097152+8 < 8*(D.n2+2*D.n3)+3*D.n3+23*wY)
    (widthGate : D.W_F+1-5*wY+2*(D.n0+D.n1) < 469000) :
    27*((denominator (D.gj 2)).natDegree : ℤ) ≤
      7*((D.gj 2).natDegree : ℤ) + 2*((D.ResY.natDegree : ℤ) - ∑ i : I, (nativeOddSite D i).base) +
        10*((D.W_F-wY+1-fitLoad D : ℕ) : ℤ) + ∑ i : I, (nativeOddSite D i).allowance := by
  obtain ⟨p,q,r,qn,p2,q2,r2⟩ := native_wronskian_square_roots bn widthGate
  obtain ⟨T,rootK,tn,_,normalize,det⟩ := native_beta_determinant_of_profile S p0 highGate p q r p2 q2 r2
  apply native_global_odd_degree_charge D (nativeOddSite D)
  · intro i
    exact native_original_odd_charge S p0 i (nativeOddSite D i) (nativeOddSite_node D i)
      (nativeOddSite_contact D i (small i)) bn p q r qn T rootK tn p2 q2 r2 normalize det
      (nativeOddSite_fibre S p0 highGate bn i (small i) (primitive i))
  · exact native_exterior_odd_charge S p0 bn p q r qn T rootK tn p2 q2 r2 normalize det

noncomputable def nativeFiniteOneSites (D : KerD45Data) : Finset I :=
  Finset.univ.filter (fun i => D.k i=1 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0)

noncomputable def nativeExceptionalTwoSites (D : KerD45Data) : Finset I :=
  Finset.univ.filter (fun i => D.k i=2 ∧ (D.gj 2).eval (BinaryIRSProfile.domain i)=0)

theorem nativeExceptionalTwoSites_fibre (D : KerD45Data) : nativeExceptionalTwoSites D=
    Finset.univ.filter (fun i => D.k i=2 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0) := by
  ext i
  simp only [nativeExceptionalTwoSites,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨two,a⟩
    have b := native_middle_root_of_high_site (D := D) i (by omega)
    exact ⟨two,(slope_fibre_zero_iff_of_positive (D := D) i (by omega) (by omega)).mpr ⟨a,b⟩⟩
  · rintro ⟨two,fibre⟩
    exact ⟨two,((slope_fibre_zero_iff_of_positive (D := D) i (by omega) (by omega)).mp fibre).1⟩

theorem sum_nativeOddSite_base (D : KerD45Data) (small : ∀ i, D.k i≤3) :
    (∑ i : I, (nativeOddSite D i).base) = (D.n1 : ℤ)+11*D.n2+29*D.n3 := by
  have per (i : I) : (nativeOddSite D i).base = (resOrdU0 (D.k i) : ℤ) := by
    unfold nativeOddSite resOrdU0
    have h := small i
    split_ifs <;> simp only [OddChargeSite.base] <;> omega
  simp only [per, ← Nat.cast_sum, ← D.resOrdU0_sum]
  have nt : D.nt=0 := by
    unfold KerD45Data.nt
    exact Finset.sum_eq_zero (fun i _ => Nat.sub_eq_zero_of_le (small i))
  rw [nt,mul_zero,add_zero]
  push_cast
  ring

theorem sum_nativeOddSite_allowance (D : KerD45Data) (small : ∀ i, D.k i≤3) :
    (∑ i : I, (nativeOddSite D i).allowance) =
      20*(D.n0 : ℤ)-4*D.n1+16*(nativeFiniteOneSites D).card+
        16*(nativeExceptionalTwoSites D).card+20*D.n3 := by
  have per (i : I) : (nativeOddSite D i).allowance =
      (if D.k i=0 then (20 : ℤ) else 0)+(if D.k i=1 then -4 else 0)+
        (if i∈nativeFiniteOneSites D then 16 else 0)+
        (if i∈nativeExceptionalTwoSites D then 16 else 0)+(if 3≤D.k i then 20 else 0) := by
    have simpl (h0 : D.k i=0) : ¬ 3 ≤ D.k i := by omega
    by_cases h0 : D.k i=0
    · have h1 : D.k i≠1 := by omega
      have h2 : D.k i≠2 := by omega
      simp [nativeOddSite,nativeFiniteOneSites,nativeExceptionalTwoSites,OddChargeSite.allowance,
        h0,h1,h2,simpl h0]
    by_cases h1 : D.k i=1
    · have h2 : D.k i≠2 := by omega
      have h3 : ¬ 3 ≤ D.k i := by omega
      by_cases hz : D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 <;>
        norm_num [nativeOddSite,nativeFiniteOneSites,nativeExceptionalTwoSites,OddChargeSite.allowance,
          h0,h1,h2,h3,hz]
    by_cases h2 : D.k i=2
    · have h3 : ¬ 3 ≤ D.k i := by omega
      by_cases az : (D.gj 2).eval (BinaryIRSProfile.domain i)=0 <;>
        simp [nativeOddSite,nativeFiniteOneSites,nativeExceptionalTwoSites,OddChargeSite.allowance,
          h0,h1,h2,h3,az]
    have h3 : 3 ≤ D.k i := by omega
    simp [nativeOddSite,nativeFiniteOneSites,nativeExceptionalTwoSites,OddChargeSite.allowance,
      h0,h1,h2,h3]
  simp only [per,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,
    nsmul_eq_mul]
  have f : (Finset.univ.filter fun i => i∈nativeFiniteOneSites D) = nativeFiniteOneSites D := by ext; simp
  have e : (Finset.univ.filter fun i => i∈nativeExceptionalTwoSites D) = nativeExceptionalTwoSites D := by ext; simp
  rw [f,e]
  unfold KerD45Data.n0 KerD45Data.n1 KerD45Data.n3
  ring

/-- Profile-only version of the native 27-fold estimate. The graph-slack cap
can be the smaller of independently proved upper bounds. -/
theorem native_zero_P0_profile_odd_bound {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (bn : D.gj 1≠0)
    (small : ∀ i, D.k i≤3)
    (primitive : ∀ i, D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (highGate : 7*D.W_F+2097152+8 < 8*(D.n2+2*D.n3)+3*D.n3+23*wY)
    (widthGate : D.W_F+1-5*wY+2*(D.n0+D.n1) < 469000)
    (slack : ℕ) (hSlack : D.W_F-wY+1-fitLoad D ≤ slack) :
    27*((denominator (D.gj 2)).natDegree : ℤ) ≤
      2*(9*(D.W_F : ℤ)-25*(wY : ℤ)+5-11*2097152+11*D.n0+10*D.n1-18*D.n3)+
        7*((D.W_F+1-5*wY : ℕ) : ℤ)+10*slack+20*D.n0-4*D.n1+
        16*(nativeFiniteOneSites D).card+16*(nativeExceptionalTwoSites D).card+20*D.n3 := by
  have e := native_zero_P0_global_odd_bound S p0 bn small primitive highGate widthGate
  rw [sum_nativeOddSite_base D small,sum_nativeOddSite_allowance D small] at e
  have a := D.natDegree_gj_le 2
  have r := D.natDegree_ResY_le
  have n := D.n_sum_eq_N
  have lo := D.hWF_lo
  change (D.gj 2).natDegree ≤ D.W_F+1-5242875 at a
  change D.ResY.natDegree ≤ 9*D.W_F-26214375+5 at r
  change D.n0+D.n1+D.n2+D.n3=2097152 at n
  change 5242875 ≤ D.W_F+1 at lo
  simp only [show wY=1048575 from rfl, Nat.cast_ofNat] at e hSlack ⊢
  omega



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceOddClassify6407

-- Source unit NativePlaceBetaNativeBudgets6407.lean
section UnitOfNativePlaceBetaNativeBudgets6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative
open B6407HighThreeProfile B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation (priority := high) "X" => Polynomial.X
local notation "J" => (algebraMap L[X] (FractionRing L[X]))

noncomputable def nativeDomainEmbedding : I ↪ L := ⟨fun i => jK (BinaryIRSProfile.domain i),
  (jK).injective.comp BinaryIRSProfile.domain.injective⟩








/-- Exact geometric source-root partition for the native beta numerator and
its squarefree source. An original source root is exactly an original root
of the numerator, while exterior source roots are disjoint from it. -/
theorem native_beta_source_root_partition {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (data : NativeFlatBetaData S p q r) :
    let dom := (Finset.univ : Finset I).map nativeDomainEmbedding
    let d := data.d.map jK
    let source := data.source.map jK
    let dr := d.roots.toFinset
    let sr := source.roots.toFinset
    sr.card=data.source.natDegree ∧ sr∩dom=dr∩dom ∧ Disjoint (sr\dom) dr ∧
      (∑ x ∈ dr, d.rootMultiplicity x)=data.d.natDegree := by
  dsimp only
  let dom := (Finset.univ : Finset I).map nativeDomainEmbedding
  let d := data.d.map jK
  let e := data.e.map jK
  let src := data.source.map jK
  let M := Ndom.map jK
  let dr := d.roots.toFinset
  let sr := src.roots.toFinset
  have df : src=M*e^8+d^8 := by
    simpa only [src,M,d,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add] using
      congrArg (Polynomial.map jK) data.source_form
  have derivative : src.derivative=C (jK (Ndom.coeff 1))*e^8 := by
    simpa only [src,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,←derivative_map] using
      congrArg (Polynomial.map jK) data.source_derivative
  have lamN : jK (Ndom.coeff 1)≠0 := (_root_.map_ne_zero jK).mpr locator_structure.2.1
  have dn : d≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr data.d_ne
  have en : e≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr data.e_ne
  have srcDer : src.derivative≠0 := by rw [derivative]; exact mul_ne_zero (C_ne_zero.mpr lamN) (pow_ne_zero 8 en)
  have srcn : src≠0 := fun z => srcDer (by rw [z,derivative_zero])
  have hsep : src.Separable := (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  have c : sr.card=data.source.natDegree := by
    unfold sr
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),IsAlgClosed.card_roots_eq_natDegree]
    exact natDegree_map_eq_of_injective (jK).injective _
  have roots (x : L) : x∈sr ↔ src.eval x=0 := (Multiset.mem_toFinset.trans (mem_roots srcn))
  have dRoots (x : L) : x∈dr ↔ d.eval x=0 := (Multiset.mem_toFinset.trans (mem_roots dn))
  have inter : sr∩dom=dr∩dom := by
    ext x
    simp only [Finset.mem_inter,roots,dRoots]
    have h (hx : x∈dom) : M.eval x=0 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      change (Ndom.map jK).eval (jK (BinaryIRSProfile.domain i))=0
      rw [eval_map,←map_zero jK,eval₂_at_apply,locator_root]
    constructor <;> rintro ⟨p,inD⟩ <;> refine ⟨?_,inD⟩
    · rw [df,eval_add,eval_mul,eval_pow,eval_pow,h inD,zero_mul,zero_add] at p
      by_contra z
      exact pow_ne_zero 8 z p
    · rw [df,eval_add,eval_mul,eval_pow,eval_pow,h inD,p,zero_mul,zero_pow (by decide : 8≠0),zero_add]
  have apart : Disjoint (sr\dom) dr := by
    apply Finset.disjoint_left.mpr
    intro x hx hd
    obtain ⟨hs,ho⟩ := Finset.mem_sdiff.mp hx
    have out (i : I) : jK (BinaryIRSProfile.domain i)≠x := fun z =>
      ho (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,z⟩)
    have Munit := map_locator_at x out
    have cop : IsCoprime d e := data.coprime.map (mapRingHom jK)
    have localRow := (beta_source_root_classification M d e src (jK (Ndom.coeff 1)) lamN cop df derivative x).1
      ((dRoots x).mp hd)
    exact mul_ne_zero Munit (pow_ne_zero 8 localRow.1) (localRow.2.1.symm.trans ((roots x).mp hs))
  have deg : (∑ x∈dr,d.rootMultiplicity x)=data.d.natDegree := by
    rw [sum_multiplicities_eq_degree d dr Finset.Subset.rfl]
    exact natDegree_map_eq_of_injective (jK).injective _
  exact ⟨c,inter,apart,deg⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceBetaNativeBudgets6407
