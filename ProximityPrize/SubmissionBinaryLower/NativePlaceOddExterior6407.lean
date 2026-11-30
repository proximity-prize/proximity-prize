import ProximityPrize.SubmissionBinaryLower.NativePlaceOddNative6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceOddGlobal6407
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
