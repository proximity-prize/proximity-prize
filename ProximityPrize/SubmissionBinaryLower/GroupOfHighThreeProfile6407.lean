import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalNativeResultant6407
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant

-- Source unit P0Content6407.lean
section UnitOfP0Content6407
set_option Elab.async false

-- merged module P0Derivative6407
section Merged_P0Derivative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407P0Derivative

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407Table4Common.KerD45Syzygy B6407ExteriorHasse
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X

private theorem gj_product_derivative (D : KerD45Data) (i j : Fin 3) :
    (D.gj i*D.gj j).derivative=(D.Cj i*D.Bj j+D.Cj j*D.Bj i).comp (X^2) := by
  rw [derivative_mul,B6407ExteriorNative.gj_derivative,B6407ExteriorNative.gj_derivative]
  unfold KerD45Data.gj
  rw [add_comp,mul_comp,mul_comp]
  linear_combination (CharTwo.add_self_eq_zero (X*(D.Bj i).comp (X^2)*(D.Bj j).comp (X^2)))

/-- The spatial derivative supplies a degree inequality before the
profile-table normalization. -/
theorem derivative_identity {D : KerD45Data} (S : KerD45Syzygy D) :
    (D.gj 1*S.H1).derivative=S.p.comp (X^2)*S.P0.comp (X^2) := by
  let δ := S.p.comp (X^2)
  have reorder : D.gj 1*S.H1=δ^4*(D.gj 1*D.gj 0)+
      δ^2*S.R^2*(D.gj 1)^2+S.R^4*(D.gj 2*D.gj 1) := by
    unfold KerD45Syzygy.H1 δ
    ring
  have d₀ : (D.gj 1*D.gj 0).derivative=δ*S.M10.comp (X^2) := by
    rw [gj_product_derivative,←S.p_mul_M10,mul_comp]
  have d₂ : (D.gj 2*D.gj 1).derivative=δ*S.M21.comp (X^2) := by
    rw [gj_product_derivative,←S.p_mul_M21,mul_comp]
  rw [reorder]
  simp only [derivative_add,derivative_mul,derivative_square,derivative_fourth,
    zero_mul,mul_zero,zero_add,add_zero]
  rw [←derivative_mul, d₀, ←derivative_mul, d₂]
  unfold KerD45Syzygy.P0
  simp only [add_comp,mul_comp,pow_comp,S.q_comp_X_sq]
  unfold δ
  ring



end ProximityPrize.SubmissionBinaryLower.B6407P0Derivative

end Merged_P0Derivative6407

-- merged module ExteriorDegenerateFactor6407
section Merged_ExteriorDegenerateFactor6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorDegenerateHits

open Polynomial B6401Params B6401ContactKerD B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X



/-- Sum the original and exterior spatial root orders in a common field. -/
theorem degree_of_uniform_root_orders {L : Type*} [Field L]
    (ι : K→+*L) (inj : Function.Injective ι) (F : L[X]) (fn : F≠0)
    (outside : Finset L) (r : ℕ)
    (apart : ∀ x∈outside,∀ i : I,ι (BinaryIRSProfile.domain i)≠x)
    (original : ∀ i : I,(X-C (ι (BinaryIRSProfile.domain i)))^11∣F)
    (exterior : ∀ x∈outside,(X-C x)^r∣F) :
    11*2097152+r*outside.card≤ F.natDegree := by
  classical
  let Nodes := I ⊕ (↥outside)
  let point : Nodes→ L := Sum.elim (fun i => ι (BinaryIRSProfile.domain i)) (fun x => x.val)
  let order : Nodes→ℕ := Sum.elim (fun _ => 11) (fun _ => r)
  have distinct : Function.Injective point := by
    intro a b e
    rcases a with i|x <;> rcases b with j|y
    · exact congrArg Sum.inl (BinaryIRSProfile.domain.injective (inj e))
    · exact (apart y.val y.property i e).elim
    · exact (apart x.val x.property j e.symm).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  have dvd (i : Nodes) (_ : i∈(Finset.univ : Finset Nodes)) :
      (X-C (point i))^(order i)∣F := by
    rcases i with j|x
    · exact original j
    · exact exterior x.val x.property
  have b := B6407Table4Common.sum_ord_le_natDegree_of_dvd Finset.univ point distinct F fn order dvd
  have count : Fintype.card I=2097152 := BinaryIRSProfile.card_index
  have sum_eq : (∑ i : Nodes,order i)=11*2097152+r*outside.card := by
    simp only [Nodes,order,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id,count,Nat.mul_comm]
  rwa [sum_eq] at b




end ProximityPrize.SubmissionBinaryLower.B6407ExteriorDegenerateHits

end Merged_ExteriorDegenerateFactor6407

-- merged module P0Resultant6407
section Merged_P0Resultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407P0Resultant

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407Table4Common.KerD45Syzygy B6407ExteriorHasse B6407ExteriorNative B6407MixedRegular
open B6407ExteriorDegenerateHits
open scoped Classical BigOperators
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem plucker_ring {R : Type*} [CommRing R] [CharP R 2]
    (C₂ C₁ C₀ B₂ B₁ B₀ x : R) :
    (C₂+x*B₂)*(C₁*B₀+C₀*B₁)+(C₁+x*B₁)*(C₂*B₀+C₀*B₂)+
      (C₀+x*B₀)*(C₂*B₁+C₁*B₂)=0 := by
  linear_combination CharTwo.add_self_eq_zero
    (C₂*C₁*B₀+C₂*C₀*B₁+C₁*C₀*B₂+x*(B₂*C₁*B₀+B₂*C₀*B₁+B₁*C₂*B₀))

theorem native_plucker {D : KerD45Data} (S : KerD45Syzygy D) :
    D.gj 2*S.M10.comp (X^2)+D.gj 1*S.M20.comp (X^2)+D.gj 0*S.M21.comp (X^2)=0 := by
  let d := S.p.comp (X^2)
  have dn : d≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff S.p).mp z)
  have e₁ := congrArg (fun f : K[X] => f.comp (X^2)) S.p_mul_M10
  have e₂ := congrArg (fun f : K[X] => f.comp (X^2)) S.p_mul_M20
  have e₃ := congrArg (fun f : K[X] => f.comp (X^2)) S.p_mul_M21
  simp only [add_comp,mul_comp] at e₁ e₂ e₃
  apply mul_left_cancel₀ dn
  rw [mul_zero]
  calc
    _=D.gj 2*(d*S.M10.comp (X^2))+D.gj 1*(d*S.M20.comp (X^2))+D.gj 0*(d*S.M21.comp (X^2)) := by ring
    _=0 := by
      unfold d
      rw [e₁,e₂,e₃]
      unfold gj
      exact plucker_ring _ _ _ _ _ _ _

/-- The native Plücker relation connects the two resultant factors
without assuming that P0 vanishes identically. -/
theorem cleared_Q2_identity {D : KerD45Data} (S : KerD45Syzygy D) :
    (D.gj 1)^2*(S.p.comp (X^2))^8*S.Q2.comp (X^2)=
      (S.M21.comp (X^2))^2*S.H1^2+(D.gj 2)^2*(S.P0.comp (X^2))^2+
        (D.gj 1)^2*(S.p.comp (X^2))^4*(S.M21.comp (X^2))*(S.P0.comp (X^2)) := by
  let δ := S.p.comp (X^2)
  let m := S.M21.comp (X^2)
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let M₂ := S.M20.comp (X^2)
  let M₁ := S.M10.comp (X^2)
  let V := δ^2*M₂+S.R^2*m
  let P := S.P0.comp (X^2)
  have form : P=δ^4*M₁+(S.R^2)^2*m := by
    unfold P KerD45Syzygy.P0 δ M₁ m
    rw [add_comp,mul_comp,mul_comp,pow_comp,pow_comp,S.q_comp_X_sq]
  have h1 : m*S.H1+a*P=b*δ^2*V := by
    have pl : a*M₁+b*M₂+c*m=0 := native_plucker S
    rw [form]
    unfold KerD45Syzygy.H1
    change m*(δ^4*c+δ^2*S.R^2*b+S.R^4*a)+a*(δ^4*M₁+(S.R^2)^2*m)=_
    unfold V
    linear_combination δ^4*pl+CharTwo.add_self_eq_zero (a*S.R^4*m-b*δ^4*M₂)
  have sq : V^2=δ^4*S.Q2.comp (X^2)+m*P := by
    rw [form]
    unfold V KerD45Syzygy.Q2
    rw [add_pow_char _ _ 2,add_comp,pow_comp,mul_comp]
    change (δ^2*M₂)^2+(S.R^2*m)^2=δ^4*(M₂^2+m*M₁)+m*(δ^4*M₁+(S.R^2)^2*m)
    linear_combination -CharTwo.add_self_eq_zero (δ^4*m*M₁)
  change b^2*δ^8*S.Q2.comp (X^2)=m^2*S.H1^2+a^2*P^2+b^2*δ^4*m*P
  have e := congrArg (fun Q : K[X] => Q^2) h1
  rw [add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,mul_pow,sq] at e
  linear_combination -e-CharTwo.add_self_eq_zero (b^2*δ^4*m*P)

/-- A denominator-cleared P0-zero resultant identity from the native
H1/Q2 factorization and its Plücker relation. -/
theorem cleared_resultant_identity {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0) :
    (D.gj 1)^4*(S.p.comp (X^2))^16*D.ResY=(S.M21.comp (X^2))^4*S.H1^5 := by
  have h2 := cleared_Q2_identity S
  simp only [p0,zero_comp,zero_pow (by decide : 2≠0),mul_zero,add_zero] at h2
  calc
    _=((D.gj 1)^2*(S.p.comp (X^2))^8*S.Q2.comp (X^2))^2*S.H1 := by
      rw [S.ResY_eq_H1_mul_Q2_sq]
      ring
    _=_ := by rw [h2]; ring

/-- A vanishing P0 value forces two orders of the native H1 factor. -/
theorem H1_double_at_common_point {D : KerD45Data} (S : KerD45Syzygy D)
    (x : L) (δn : ((S.p.comp (X^2)).map ι).eval x≠0) (bn : ((D.gj 1).map ι).eval x≠0)
    (p0x : ((S.P0.comp (X^2)).map ι).eval x=0)
    (quad : taylor (exteriorOrdinate S x) (pointFibre ((mapCPoly ι D.F).coeff 1) x)=
      monomial 2 (((D.gj 1).map ι).eval x)) :
    (X-C x)^2∣S.H1.map ι := by
  let δ := (S.p.comp (X^2)).map ι
  let R := S.R.map ι
  let a := (D.gj 2).map ι
  let b := (D.gj 1).map ι
  let c := (D.gj 0).map ι
  let H := S.H1.map ι
  let y := exteriorOrdinate S x
  let ℓ := X-C x
  have val : a.eval x*y^4+b.eval x*y^2+c.eval x=0 := by
    have h := congrArg (Polynomial.eval (0:L)) quad
    rw [taylor_eval,zero_add,slope_at_point] at h
    simpa [a,b,c,y,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_monomial] using h
  have vy : δ.eval x*y=R.eval x := by
    change δ.eval x*(R.eval x/δ.eval x)=R.eval x
    rw [mul_comm,div_mul_cancel₀ _ δn]
  have H0 : H.eval x=0 := by
    unfold H KerD45Syzygy.H1
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,eval_add,eval_mul,eval_pow]
    change δ.eval x^4*c.eval x+δ.eval x^2*R.eval x^2*b.eval x+R.eval x^4*a.eval x=0
    rw [←vy]
    linear_combination (δ.eval x)^4*val
  have H1 : H.derivative.eval x=0 := by
    have t := congrArg (Polynomial.map ι) (B6407P0Derivative.derivative_identity S)
    rw [←derivative_map,Polynomial.map_mul,Polynomial.map_mul] at t
    have ev := congrArg (Polynomial.eval x) t
    have e : b.eval x*H.derivative.eval x=0 := by
      change (b*H).derivative.eval x=eval x (δ*(S.P0.comp (X^2)).map ι) at ev
      simpa only [derivative_mul,eval_add,eval_mul,H0,p0x,mul_zero,zero_add] using ev
    exact (mul_eq_zero.mp e).resolve_left bn
  obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr H0
  have uz : u.eval x=0 := by
    rw [hu,derivative_mul] at H1
    simp [ℓ] at H1
    exact H1
  change ℓ^2∣H
  rw [hu,pow_two]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr uz)

/-- At each common exterior point with the two retained units, P0=0
forces ten orders of the native ordinate resultant. -/
theorem ten_orders_at_common_point {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0)
    (x : L) (δn : ((S.p.comp (X^2)).map ι).eval x≠0) (bn : ((D.gj 1).map ι).eval x≠0)
    (quad : taylor (exteriorOrdinate S x) (pointFibre ((mapCPoly ι D.F).coeff 1) x)=
      monomial 2 (((D.gj 1).map ι).eval x)) :
    (X-C x)^10∣D.ResY.map ι := by
  let δ := (S.p.comp (X^2)).map ι
  let b := (D.gj 1).map ι
  let H := S.H1.map ι
  let ℓ := X-C x
  have d2 : ℓ^2∣H := H1_double_at_common_point S x δn bn (by simp [p0]) quad
  have d10 : ℓ^10∣H^5 := by
    have e := pow_dvd_pow_of_dvd d2 5
    rwa [←pow_mul] at e
  have eq := congrArg (Polynomial.map ι) (cleared_resultant_identity S p0)
  simp only [Polynomial.map_mul,Polynomial.map_pow] at eq
  have d : ℓ^10∣b^4*δ^16*(D.ResY.map ι) := by
    change b^4*δ^16*(D.ResY.map ι)=((S.M21.comp (X^2)).map ι)^4*H^5 at eq
    rw [eq]
    exact dvd_mul_of_dvd_right d10 _
  have copB : IsCoprime ℓ b := (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
    (fun e => bn (dvd_iff_isRoot.mp e))
  have copD : IsCoprime ℓ δ := (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
    (fun e => δn (dvd_iff_isRoot.mp e))
  have cop : IsCoprime (ℓ^10) (b^4*δ^16) :=
    (show IsCoprime (ℓ^10) (b^4) from copB.pow).mul_right (show IsCoprime (ℓ^10) (δ^16) from copD.pow)
  exact cop.dvd_of_dvd_mul_left d


end ProximityPrize.SubmissionBinaryLower.B6407P0Resultant

end Merged_P0Resultant6407

-- merged module P0Content6407
section Merged_P0Content6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407P0Resultant

open Polynomial B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407Table4Common.KerD45Syzygy B6407ExteriorNative B6407ExteriorDegenerateHits
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407ScaledShearPullback B6407ExteriorHasse
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

theorem content_resultant_dvd (D : KerD45Data) : (spatialContent D)^5∣D.ResY := by
  have all (j : Fin 3) : spatialContent D∣D.gj j := by
    have d : spatialContent D∣EuclideanDomain.gcd (D.gj 1) (D.gj 0) := EuclideanDomain.gcd_dvd_right _ _
    fin_cases j
    · exact d.trans (EuclideanDomain.gcd_dvd_right _ _)
    · exact d.trans (EuclideanDomain.gcd_dvd_left _ _)
    · exact content_dvd_g2 D
  have hd : (Polynomial.C (spatialContent D) : BiPoly K)∣D.f1 := by
    rw [D.f1_eq_sum]
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_left (_root_.map_dvd Polynomial.C (all j)) _
  obtain ⟨q,e⟩ := hd
  rw [ResY,e,resultant_C_mul_right]
  exact dvd_mul_right _ _

/-- The native content degree is charged in addition to original and exterior
orders, since the content is a unit at all of those accounted places. -/
theorem uniform_resultant_tail_with_content {L' : Type*} [Field L'] [CharP L' 2]
    (j : K→+*L') (inj : Function.Injective j) (D : KerD45Data)
    (two : ∀ i,D.k i=2) (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
    (outside : Finset L') (r : ℕ)
    (apart : ∀ x∈outside,∀ i : I,j (BinaryIRSProfile.domain i)≠x)
    (units : ∀ x∈outside,((spatialContent D).map j).eval x≠0)
    (exterior : ∀ x∈outside,(X-C x)^r∣D.ResY.map j) :
    11*2097152+r*outside.card+5*(spatialContent D).natDegree≤9*D.W_F-25*wY+5 := by
  let F := D.ResY.map j
  let G := (spatialContent D).map j
  have fn : F≠0 := (Polynomial.map_ne_zero_iff inj).mpr D.ResY_ne_zero
  have gn : G≠0 := (Polynomial.map_ne_zero_iff inj).mpr (content_ne D)
  have hd : G^5∣F := by
    have e := _root_.map_dvd (mapRingHom j) (content_resultant_dvd D)
    simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow] using e
  obtain ⟨R,eq⟩ := hd
  have rn : R≠0 := fun z => fn (by rw [eq,z,mul_zero])
  have remove {x : L'} (m : ℕ) (unit : G.eval x≠0) (d : (X-C x)^m∣F) :
      (X-C x)^m∣R := by
    have cop : IsCoprime (X-C x) G :=
      (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (fun h => unit (dvd_iff_isRoot.mp h))
    rw [eq] at d
    exact (show IsCoprime ((X-C x)^m) (G^5) from cop.pow).dvd_of_dvd_mul_left d
  have original (i : I) : (X-C (j (BinaryIRSProfile.domain i)))^11∣R := by
    refine remove 11 ?_ ?_
    · have h := _root_.map_dvd (mapRingHom j) (content_dvd_g2 D)
      obtain ⟨u,e⟩ := h
      intro z
      have h' : ((D.gj 2).map j).eval (j (BinaryIRSProfile.domain i))=0 := by
        change ((D.gj 2).map j).eval (j (BinaryIRSProfile.domain i))=0
        change (D.gj 2).map j=G*u at e
        rw [e,eval_mul,z,zero_mul]
      rw [eval_map_apply] at h'
      exact regular i (inj (h'.trans (map_zero j).symm))
    · have d := D.pow_dvd_ResY_U0 i
      rw [two i,show resOrdU0 2=11 by decide] at d
      have h := _root_.map_dvd (mapRingHom j) d
      simpa only [F,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,
        Polynomial.map_X,Polynomial.map_C] using h
  have away (x : L') (hx : x∈outside) : (X-C x)^r∣R := remove r (units x hx) (exterior x hx)
  have root := degree_of_uniform_root_orders j inj R rn outside r apart original away
  have cdeg : G.natDegree=(spatialContent D).natDegree := natDegree_map_eq_of_injective inj _
  have fd : F.natDegree=D.ResY.natDegree := natDegree_map_eq_of_injective inj _
  calc
    _ ≤ R.natDegree+5*(spatialContent D).natDegree := Nat.add_le_add_right root _
    _ = F.natDegree := by rw [eq,natDegree_mul (pow_ne_zero _ gn) rn,natDegree_pow,cdeg,add_comm]
    _ ≤ _ := fd.le.trans D.natDegree_ResY_le

/-- Native denominator estimate throughout the uniform weight band. -/
theorem denominator_of_zero_P0_band {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (low : 5504993≤ D.W_F) (high : D.W_F≤5511799)
    (two : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    15*(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree≤
      (9*D.W_F-49283042)+5*(D.W_F-5242874)+5*(D.W_F-5485757) := by
  obtain ⟨E,lo,sites⟩ := common_exterior_points_band S high two regular
  have room := uniform_resultant_tail_with_content ι ι.injective D two regular E 10
    (fun x hx => (sites x hx).1) (fun x hx => (sites x hx).2.2.2.2.2)
    (fun x hx => ten_orders_at_common_point S p0 x
      (sites x hx).2.2.2.2.1 (sites x hx).2.2.2.1 (sites x hx).2.2.1)
  have content := content_degree_general D two regular
  have top := D.natDegree_gj_le 2
  obtain ⟨g,gn,_,factor⟩ := denominator_factor (D.gj 2) D.g2_ne_zero
  have dn := (denominator_nonzero_and_relation (D.gj 2) D.g2_ne_zero).1
  rw [←factor,natDegree_mul gn dn] at top
  norm_num [wY] at room top
  omega


end ProximityPrize.SubmissionBinaryLower.B6407P0Resultant

end Merged_P0Content6407
end UnitOfP0Content6407

-- Source unit OrderOneProfile6407.lean
section UnitOfOrderOneProfile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407OrderOneProfile

open Polynomial B6407Table4Common B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Prefix
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5300
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem shifted_constant (f : BiPoly K) (x y : K) :
    (f.eval (C y)).comp (C x+X)=(shiftBi x y f).coeff 0 := by
  rw [coeff_zero_eq_eval_zero]
  unfold shiftBi
  rw [eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e := (Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=f) (C y)).symm
  simpa only [coe_compRingHom,C_comp] using e

private theorem free_shift_spatial_linear (D : KerD45Data) (x y : K) :
    ((shiftBi x y D.f0).coeff 0).coeff 1=0 := by
  rw [D.shiftBi_f0_eq,finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,ite_eq_right (by omega : ¬0=2*j.val+1),add_zero]
  split_ifs
  · exact comp_X_sq_coeff_odd _ 0
  · simp

private theorem coupled_shift_linear (D : KerD45Data) (x y : K) :
    ((shiftBi x y D.f0).coeff 1).coeff 0=((shiftBi x y D.f1).coeff 0).coeff 1 := by
  rw [D.shiftBi_f0_eq,D.shiftBi_f1_eq,Fin.sum_univ_three,Fin.sum_univ_three]
  norm_num [coeff_add,coeff_C_mul_X_pow,coeff_even_odd_pair]
  exact comp_X_sq_coeff_odd _ 0

theorem raw_double_of_order_one {D : KerD45Data} (i : I) (one : D.k i=1)
    (dbl : (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i))) :
    OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) 2 ∧
      OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) 2 := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  have sh : ((shiftBi x y D.f1).coeff 0).coeff 1=0 := by
    rw [←shifted_constant]
    exact shift_coeff_zero_of_pow_dvd _ _ _ dbl 1 (by decide)
  constructor
  · intro a b ab
    have cases : (a=0 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (D.local_biMult_f0_f1 i).1 0 0 (by rw [one]; decide)
    · rw [coupled_shift_linear]
      exact sh
    · exact free_shift_spatial_linear D x y
  · intro a b ab
    have cases : (a=0 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (D.local_biMult_f0_f1 i).2 0 0 (by rw [one]; decide)
    · rw [native_shift_slope_parity D i 1 (by decide),coeff_zero]
    · exact sh


section Field
variable {F : Type*} [Field F] [CharP F 2]

private theorem derivative_odd_order (p : F[X]) (x : F) (pn : p≠0)
    (odd : p.rootMultiplicity x%2=1) :
    p.derivative≠0 ∧ p.derivative.rootMultiplicity x+1=p.rootMultiplicity x := by
  let m := p.rootMultiplicity x
  let ell := X-C x
  obtain ⟨g,e,gd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
  have gn : g.eval x≠0 := fun z => gd (dvd_iff_isRoot.mpr z)
  have mc : (m:F)≠0 := by
    intro zero
    have d := (CharP.cast_eq_zero_iff F 2 m).mp zero
    have t := Nat.mod_eq_zero_of_dvd d
    change m%2=1 at odd
    omega
  have mp : m-1+1=m := by change m%2=1 at odd; omega
  let H := C (m:F)*g+ell*g.derivative
  have Hx : H.eval x≠0 := by
    simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
  have Hn : H≠0 := fun z => Hx (by simp [z])
  have h : p.derivative=ell^(m-1)*H := by
    rw [e,derivative_mul,derivative_X_sub_C_pow]
    change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
    conv_lhs => arg 2; arg 1; rw [←mp,pow_succ]
    unfold H
    ring
  have en : p.derivative≠0 := by
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
  refine ⟨en,?_⟩
  rw [h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
    rootMultiplicity_eq_zero Hx]
  change ((X-C x)^(m-1)).rootMultiplicity x+0+1=m
  rw [rootMultiplicity_X_sub_C_pow,add_zero,mp]

/-- At a simple horizontal root, the native two derivative contacts force
the rational displacement to vanish, rather than allowing a pole or a wrong value. -/
theorem matched_order_of_simple_contact (a c δ U f : F[X]) (x : F)
    (ax : a.eval x≠0) (cn : c≠0) (cx : c.rootMultiplicity x=1) (dn : δ≠0)
    (origin : f.eval x=0) (linear : δ∣(a*U).derivative)
    (constant : (c*U).derivative=δ*f) :
    U=0 ∨ δ.rootMultiplicity x< U.rootMultiplicity x := by
  by_cases un : U=0
  · exact Or.inl un
  right
  by_contra! le
  have an : a≠0 := fun z => ax (by simp [z])
  have aU := rootMultiplicity_mul (x:=x) (mul_ne_zero an un)
  rw [rootMultiplicity_eq_zero ax,zero_add] at aU
  have even : U.rootMultiplicity x%2=0 := by
    rcases Nat.mod_two_eq_zero_or_one (U.rootMultiplicity x) with he|ho
    · exact he
    · have ⟨ne,ord⟩ := derivative_odd_order (a*U) x (mul_ne_zero an un) (by rwa [aU])
      have dl := rootMultiplicity_le_rootMultiplicity_of_dvd ne linear x
      omega
  have cU := rootMultiplicity_mul (x:=x) (mul_ne_zero cn un)
  rw [cx] at cU
  have ⟨ne,ord⟩ := derivative_odd_order (c*U) x (mul_ne_zero cn un) (by rw [cU]; omega)
  have fn : f≠0 := fun z => ne (by rw [constant,z,mul_zero])
  have fpos : 0< f.rootMultiplicity x := (rootMultiplicity_pos fn).mpr origin
  rw [constant,rootMultiplicity_mul (mul_ne_zero dn fn),cU] at ord
  omega

end Field

open B6407ExteriorNative B6407ExteriorHasse

theorem native_horizontal_derivative_contact {D : KerD45Data} (S : KerD45Syzygy D) (y : K) :
    ((D.f1.eval (C y))*(S.R+(S.p.comp (X^2))*C y)).derivative=
      (S.p.comp (X^2))*(D.f0.eval (C y)) := by
  let δ := S.p.comp (X^2)
  let U := S.R+δ*C y
  have flat : δ.derivative=0 := derivative_comp_square _
  have each (j : Fin 3) : (D.gj j*U).derivative=
      δ*((D.Pj j).comp (X^2)+(D.gj j).derivative*C y) := by
    unfold U
    rw [mul_add,derivative_add,syzygy_derivative S j]
    simp only [derivative_mul,flat,derivative_C,zero_mul,mul_zero,add_zero]
    ring
  change ((D.f1.eval (C y))*U).derivative=δ*(D.f0.eval (C y))
  rw [D.f1_eq_sum,D.f0_eq_sum,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,eval_add,eval_mul,eval_C,eval_pow,eval_X,
    ←gj_derivative]
  norm_num only [Nat.reduceMul,Nat.reduceAdd,pow_zero,pow_one,mul_one]
  have de0 := each 0
  have de1 := each 1
  have de2 := each 2
  have eq : (D.gj 0+D.gj 1*(C y)^2+D.gj 2*(C y)^4)*U=
      D.gj 0*U+(D.gj 1*U)*(C y)^2+(D.gj 2*U)*(C y)^4 := by ring
  rw [eq,derivative_add,derivative_add,derivative_mul (f:=D.gj 1*U) (g:=(C y)^2),
    derivative_mul (f:=D.gj 2*U) (g:=(C y)^4),de0,de1,de2]
  simp only [derivative_square,derivative_fourth,mul_zero,add_zero]
  ring

theorem native_matched_order_of_simple_contact_at_unit {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (one : D.k i=1) (j : Fin 3) (reg : (D.gj j).eval (BinaryIRSProfile.domain i)≠0)
    (cn : D.f1.eval (C (D.y i))≠0)
    (simple : (D.f1.eval (C (D.y i))).rootMultiplicity (BinaryIRSProfile.domain i)=1) :
    let δ := S.p.comp (X^2)
    let U := S.R+δ*C (D.y i)
    U=0 ∨ δ.rootMultiplicity (BinaryIRSProfile.domain i)< U.rootMultiplicity (BinaryIRSProfile.domain i) := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let a := D.gj j
  let δ := S.p.comp (X^2)
  let U := S.R+δ*C y
  have v : (D.f0.eval (C y)).eval x=0 := by
    have e := (D.local_biMult_f0_f1 i).1 0 0 (by rw [one]; decide)
    rw [←shifted_constant,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
    exact e
  have dn : δ≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have d : δ∣(a*U).derivative := by
    unfold U
    rw [mul_add,derivative_add,show (a*S.R).derivative=δ*((D.Pj j).comp (X^2)) from syzygy_derivative S j]
    apply dvd_add (dvd_mul_right _ _)
    simp only [derivative_mul,show δ.derivative=0 from derivative_comp_square _,
      derivative_C,zero_mul,mul_zero,add_zero]
    rw [show a.derivative*(δ*C y)=δ*(a.derivative*C y) by ring]
    exact dvd_mul_right _ _
  exact matched_order_of_simple_contact a (D.f1.eval (C y)) δ U (D.f0.eval (C y)) x
    reg cn simple dn v d (native_horizontal_derivative_contact S y)

theorem native_matched_order_of_simple_contact {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (one : D.k i=1) (reg : (D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
    (cn : D.f1.eval (C (D.y i))≠0)
    (simple : (D.f1.eval (C (D.y i))).rootMultiplicity (BinaryIRSProfile.domain i)=1) :
    let δ := S.p.comp (X^2)
    let U := S.R+δ*C (D.y i)
    U=0 ∨ δ.rootMultiplicity (BinaryIRSProfile.domain i)< U.rootMultiplicity (BinaryIRSProfile.domain i) :=
  native_matched_order_of_simple_contact_at_unit S i one 2 reg cn simple

section NormalForm
variable {F : Type*} [Field F] [CharP F 2]

private theorem root_pow (p : F[X]) (pn : p≠0) (x : F) (n : ℕ) :
    (p^n).rootMultiplicity x=n*p.rootMultiplicity x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]

private theorem sum_order_of_dvd_above (p q : F[X]) (x : F) (pn : p≠0)
    (d : (X-C x)^(p.rootMultiplicity x+1)∣q) :
    p+q≠0 ∧ (p+q).rootMultiplicity x=p.rootMultiplicity x := by
  have sub (u : ℕ) (e : (X-C x)^u∣p+q) (f : (X-C x)^u∣q) : (X-C x)^u∣p := by
    simpa using dvd_sub e f
  have h := pow_rootMultiplicity_not_dvd pn x
  have hn : p+q≠0 := fun z => h (sub _ (z.symm ▸ dvd_zero _) d)
  refine ⟨hn, le_antisymm ((rootMultiplicity_le_iff hn _ _).mpr (fun e => h (sub _ e d))) ?_⟩
  apply (le_rootMultiplicity_iff hn).mpr
  exact dvd_add (pow_rootMultiplicity_dvd _ _) ((pow_dvd_pow _ (Nat.le_succ _)).trans d)

private theorem normal_form_order_mod_four (M A B : F[X]) (x : F)
    (M1 : M.rootMultiplicity x=1) (Mn : M≠0)
    (nz : M^3*A^4+M^4*B^4≠0) :
    (M^3*A^4+M^4*B^4).rootMultiplicity x%4=0 ∨
      (M^3*A^4+M^4*B^4).rootMultiplicity x%4=3 := by
  by_cases na : A=0
  · have nb : B≠0 := fun z => nz (by simp [na,z])
    left
    rw [na,zero_pow (by decide : 4≠0),mul_zero,zero_add,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ nb)),
      root_pow M Mn,root_pow B nb,M1]
    omega
  by_cases nb : B=0
  · right
    rw [nb,zero_pow (by decide : 4≠0),mul_zero,add_zero,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ na)),
      root_pow M Mn,root_pow A na,M1]
    omega
  let p := M^3*A^4
  let q := M^4*B^4
  have pn : p≠0 := mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ na)
  have qn : q≠0 := mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ nb)
  have mp : p.rootMultiplicity x=3+4*A.rootMultiplicity x := by
    unfold p
    rw [rootMultiplicity_mul pn,root_pow M Mn,root_pow A na,M1]
  have mq : q.rootMultiplicity x=4+4*B.rootMultiplicity x := by
    unfold q
    rw [rootMultiplicity_mul qn,root_pow M Mn,root_pow B nb,M1]
  by_cases lt : p.rootMultiplicity x< q.rootMultiplicity x
  · right
    have e := (sum_order_of_dvd_above p q x pn ((le_rootMultiplicity_iff qn).mp (by omega))).2
    change (p+q).rootMultiplicity x%4=3
    rw [e,mp]
    omega
  · left
    have e := (sum_order_of_dvd_above q p x qn ((le_rootMultiplicity_iff pn).mp (by omega))).2
    change (p+q).rootMultiplicity x%4=0
    rw [add_comm,e,mq]
    omega

theorem matched_contact_numerator_order (a b c δ U : F[X]) (x : F)
    (cn : c≠0) (dn : δ≠0)
    (matched : U=0 ∨ δ.rootMultiplicity x< U.rootMultiplicity x)
    (simple : c.rootMultiplicity x=1) :
    let h := δ^4*c+b*δ^2*U^2+a*U^4
    h≠0 ∧ h.rootMultiplicity x=4*δ.rootMultiplicity x+1 := by
  let p := δ^4*c
  let h := δ^4*c+b*δ^2*U^2+a*U^4
  have pn : p≠0 := mul_ne_zero (pow_ne_zero _ dn) cn
  have pm : p.rootMultiplicity x=4*δ.rootMultiplicity x+1 := by
    unfold p
    rw [rootMultiplicity_mul pn,root_pow δ dn,simple]
  have hd : h≠0 ∧ h.rootMultiplicity x=p.rootMultiplicity x := by
    rcases matched with z|lt
    · simpa [h,p,z] using (show p≠0 ∧ p.rootMultiplicity x=p.rootMultiplicity x from ⟨pn,rfl⟩)
    let n := p.rootMultiplicity x+1
    have hU : (X-C x)^(δ.rootMultiplicity x+1)∣U :=
      (pow_dvd_pow _ (Nat.succ_le_of_lt lt)).trans (pow_rootMultiplicity_dvd _ _)
    have hd : (X-C x)^δ.rootMultiplicity x∣δ := pow_rootMultiplicity_dvd _ _
    have d1 : (X-C x)^n∣b*δ^2*U^2 := by
      have e := mul_dvd_mul (pow_dvd_pow_of_dvd hd 2) (pow_dvd_pow_of_dvd hU 2)
      rw [←pow_mul,←pow_mul,←pow_add] at e
      have en : n≤δ.rootMultiplicity x*2+(δ.rootMultiplicity x+1)*2 := by unfold n; omega
      have q := (pow_dvd_pow _ en).trans e
      simpa only [mul_assoc] using (dvd_mul_of_dvd_right q b)
    have d2 : (X-C x)^n∣a*U^4 := by
      have e := pow_dvd_pow_of_dvd hU 4
      rw [←pow_mul] at e
      exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by unfold n; omega)).trans e) _
    have h₁ := sum_order_of_dvd_above p (b*δ^2*U^2+a*U^4) x pn (dvd_add d1 d2)
    simpa only [p,h,add_assoc] using h₁
  exact ⟨hd.1,hd.2.trans pm⟩

/-- The normal form, written with a common denominator cleared, cannot
give a simple horizontal zero when the plane displacement vanishes. -/
theorem normal_form_excludes_simple_contact
    (a b c δ U M A B Q : F[X]) (x : F) (ax : a.eval x≠0)
    (cn : c≠0) (dn : δ≠0) (Qn : Q≠0) (Mn : M≠0) (M1 : M.rootMultiplicity x=1)
    (matched : U=0 ∨ δ.rootMultiplicity x< U.rootMultiplicity x)
    (simple : c.rootMultiplicity x=1)
    (form : Q^4*(δ^4*c+b*δ^2*U^2+a*U^4)=a*δ^4*(M^3*A^4+M^4*B^4)) : False := by
  let h := δ^4*c+b*δ^2*U^2+a*U^4
  have hd := matched_contact_numerator_order a b c δ U x cn dn matched simple
  have an : a≠0 := fun z => ax (by simp [z])
  have nonzero : M^3*A^4+M^4*B^4≠0 := by
    intro z
    rw [z,mul_zero] at form
    exact (mul_ne_zero (pow_ne_zero _ Qn) hd.1) form
  have e := congrArg (Polynomial.rootMultiplicity x) form
  change (Q^4*h).rootMultiplicity x=_
    at e
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Qn) hd.1),root_pow Q Qn,hd.2,
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero an (pow_ne_zero _ dn)) nonzero),
    rootMultiplicity_mul (mul_ne_zero an (pow_ne_zero _ dn)),rootMultiplicity_eq_zero ax,
    zero_add,root_pow δ dn] at e
  rcases normal_form_order_mod_four M A B x M1 Mn nonzero with e₀|e₃ <;> omega

end NormalForm

open B6401Params

private theorem native_locator_simple (i : I) :
    Ndom≠0 ∧ Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1 := by
  let x := BinaryIRSProfile.domain i
  obtain ⟨line,mu,_⟩ := locator_structure
  have dn : Ndom.derivative≠0 := by rw [line]; exact C_ne_zero.mpr mu
  have nn : Ndom≠0 := fun z => dn (by rw [z,derivative_zero])
  have dm : Ndom.derivative.rootMultiplicity x=0 := by rw [line,rootMultiplicity_C]
  have lo : 0< Ndom.rootMultiplicity x := (rootMultiplicity_pos nn).mpr (locator_root i)
  have hi := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom x dn
  rw [dm] at hi
  refine ⟨nn,?_⟩
  change Ndom.rootMultiplicity x=1
  omega

/-- Native order-one contact bootstrap from a cleared fourth-power normal
form. The plane can be rational and its denominator can vanish at the node. -/
theorem order_one_double_of_cleared_normal_form {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (one : D.k i=1) (reg : (D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
    (A B Q : K[X]) (Qn : Q≠0)
    (form :
      let a := D.gj 2
      let b := D.gj 1
      let c := D.f1.eval (C (D.y i))
      let δ := S.p.comp (X^2)
      let U := S.R+δ*C (D.y i)
      Q^4*(δ^4*c+b*δ^2*U^2+a*U^4)=a*δ^4*(Ndom^3*A^4+Ndom^4*B^4)) :
    (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)) := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let c := D.f1.eval (C y)
  let δ := S.p.comp (X^2)
  let U := S.R+δ*C y
  by_cases cn : c=0
  · change _∣c
    rw [cn]
    exact dvd_zero _
  by_contra h
  have root : c.eval x=0 := by
    have e := (D.local_biMult_f0_f1 i).2 0 0 (by rw [one]; decide)
    rw [←shifted_constant,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
    exact e
  have lo : 0< c.rootMultiplicity x := (rootMultiplicity_pos cn).mpr root
  have hi : ¬2≤ c.rootMultiplicity x := fun e => h ((le_rootMultiplicity_iff cn).mp e)
  have simple : c.rootMultiplicity x=1 := by omega
  obtain ⟨Mn,M1⟩ := native_locator_simple i
  have dn : δ≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  exact normal_form_excludes_simple_contact (D.gj 2) (D.gj 1) c δ U Ndom A B Q x
    reg cn dn Qn Mn M1 (native_matched_order_of_simple_contact S i one reg cn simple) simple form

open B6407TerminalResultant
local notation "E" => FractionRing K[X]

private theorem rational_clearing {F : Type*} [Field F] [CharP F 2] (d r a b c y M A B Q : F)
    (dn : d≠0) (an : a≠0) (qn : Q≠0)
    (normal : (a*(r/d)^4+b*(r/d)^2+c)/a=M^3*(A/Q)^4+M^4*(B/Q)^4) :
    Q^4*(d^4*(a*y^4+b*y^2+c)+b*d^2*(r+d*y)^2+a*(r+d*y)^4)=
      a*d^4*(M^3*A^4+M^4*B^4) := by
  have eq (u v : F) : (u+v)^4=u^4+v^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  rw [eq,add_pow_char _ _ 2]
  have rest : d^4*(a*y^4+b*y^2+c)+b*d^2*(r^2+(d*y)^2)+a*(r^4+(d*y)^4)=
      a*r^4+b*d^2*r^2+d^4*c := by
    linear_combination CharTwo.add_self_eq_zero (d^4*a*y^4+d^4*b*y^2)
  rw [rest]
  calc
    _ = Q^4*d^4*a*((a*(r/d)^4+b*(r/d)^2+c)/a) := by field_simp <;> ring
    _ = _ := by rw [normal]; field_simp <;> ring

/-- The same order-one statement formulated in the true fraction-field plane. -/
theorem order_one_double_of_fourth_normal_form {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (one : D.k i=1) (reg : (D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)) := by
  let y := D.y i
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  let U := S.R+δ*C y
  obtain ⟨A,Q₁,Q₁n,r⟩ := IsFractionRing.div_surjective K[X] R
  obtain ⟨B,Q₂,Q₂n,t⟩ := IsFractionRing.div_surjective K[X] T
  let Q := Q₁*Q₂
  have Qn : Q≠0 := mul_ne_zero (nonZeroDivisors.ne_zero Q₁n) (nonZeroDivisors.ne_zero Q₂n)
  have inj := IsFractionRing.injective K[X] E
  have nz (q : K[X]) (qn : q≠0) : planeMap q≠0 :=
    fun z => qn (inj (z.trans (map_zero planeMap).symm))
  have q1 := nz Q₁ (nonZeroDivisors.ne_zero Q₁n)
  have q2 := nz Q₂ (nonZeroDivisors.ne_zero Q₂n)
  have R' : planeMap (A*Q₂)/planeMap Q=R := by
    rw [←r]
    simp only [Q,map_mul]
    field_simp
  have T' : planeMap (B*Q₁)/planeMap Q=T := by
    rw [←t]
    simp only [Q,map_mul]
    field_simp
  have form1 := (mapped_native_contact_forms S).1
  have eq : D.f1.eval (C y)=a*(C y)^4+b*(C y)^2+c := by
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
    ring
  have dn : planeMap δ≠0 := nz δ (fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z))
  have an : planeMap a≠0 := nz a D.g2_ne_zero
  rw [form1,←R',←T'] at normal
  simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
  apply order_one_double_of_cleared_normal_form S i one reg (A*Q₂) (B*Q₁) Q Qn
  dsimp only
  apply inj
  change planeMap (Q^4*(δ^4*D.f1.eval (C y)+b*δ^2*U^2+a*U^4))=
    planeMap (a*δ^4*(Ndom^3*(A*Q₂)^4+Ndom^4*(B*Q₁)^4))
  rw [eq]
  simp only [U,map_add,map_mul,map_pow]
  simpa only [map_mul] using rational_clearing (planeMap δ) (planeMap S.R) (planeMap a) (planeMap b) (planeMap c)
    (planeMap (C y)) (planeMap Ndom) (planeMap (A*Q₂)) (planeMap (B*Q₁)) (planeMap Q)
    dn an (nz Q Qn) normal



open B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)




private theorem shifted_H1 {D : KerD45Data} (S : KerD45Syzygy D) (y : K) :
    let δ := S.p.comp (X^2)
    let U := S.R+δ*C y
    δ^4*(D.f1.eval (C y))+(D.gj 1)*δ^2*U^2+(D.gj 2)*U^4=S.H1 := by
  dsimp only
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  let cy := D.f1.eval (C y)
  let U := S.R+δ*C y
  change δ^4*cy+b*δ^2*U^2+a*U^4=_
  have cyform : cy=a*(C y)^4+b*(C y)^2+c := by
    unfold cy
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
    ring
  have pow4 (u v : K[X]) : (u+v)^4=u^4+v^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  unfold U
  rw [cyform,pow4,add_pow_char _ _ 2]
  unfold KerD45Syzygy.H1
  change _=δ^4*c+δ^2*S.R^2*b+S.R^4*a
  linear_combination CharTwo.add_self_eq_zero (δ^4*a*(C y)^4+δ^4*b*(C y)^2)



/-- The exact shifted zero-P₀ derivative identity, before cancelling the
possibly vanishing plane denominator. -/
theorem zero_P0_shifted_derivative {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (y : K) :
    let δ := S.p.comp (X^2)
    let U := S.R+δ*C y
    δ^4*(D.gj 1*(D.f1.eval (C y))).derivative=(D.gj 2*D.gj 1).derivative*U^4 := by
  dsimp only
  let a := D.gj 2
  let b := D.gj 1
  let cy := D.f1.eval (C y)
  let δ := S.p.comp (X^2)
  let U := S.R+δ*C y
  have shift : δ^4*cy+b*δ^2*U^2+a*U^4=S.H1 := shifted_H1 S y
  have e := B6407P0Derivative.derivative_identity S
  change (b*S.H1).derivative=δ*S.P0.comp (X^2) at e
  rw [p0,zero_comp,mul_zero,←shift] at e
  have form : b*(δ^4*cy+b*δ^2*U^2+a*U^4)=δ^4*(b*cy)+(b*δ*U)^2+U^4*(a*b) := by ring
  rw [form] at e
  simp only [derivative_add,derivative_square,derivative_mul,derivative_fourth,zero_mul,zero_add,add_zero] at e
  change δ^4*(b*cy).derivative=(a*b).derivative*U^4
  -- Recombine the ordinary derivatives to keep the conclusion in native notation.
  rw [derivative_mul,derivative_mul]
  linear_combination e-CharTwo.add_self_eq_zero ((a.derivative*b+a*b.derivative)*U^4)

theorem order_one_double_of_zero_P0 {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (i : I) (one : D.k i=1)
    (bu : (D.gj 1).eval (BinaryIRSProfile.domain i)≠0) :
    (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)) := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let c := D.f1.eval (C y)
  let b := D.gj 1
  let δ := S.p.comp (X^2)
  let U := S.R+δ*C y
  by_cases cn : c=0
  · change _∣c
    rw [cn]
    exact dvd_zero _
  by_contra bad
  have root : c.eval x=0 := by
    have e := (D.local_biMult_f0_f1 i).2 0 0 (by rw [one]; decide)
    rw [←shifted_constant,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
    exact e
  have lo : 0< c.rootMultiplicity x := (rootMultiplicity_pos cn).mpr root
  have hi : ¬2≤ c.rootMultiplicity x := fun e => bad ((le_rootMultiplicity_iff cn).mp e)
  have simple : c.rootMultiplicity x=1 := by omega
  have matched := native_matched_order_of_simple_contact_at_unit S i one 1 bu cn simple
  obtain ⟨derN,derM⟩ := derivative_odd_order c x cn (by rw [simple])
  have derUnit : c.derivative.eval x≠0 := by
    intro z
    have m := (rootMultiplicity_pos derN).mpr z
    omega
  have u : (b*c).derivative.eval x≠0 := by
    rw [derivative_mul,eval_add,eval_mul,eval_mul,root,mul_zero,zero_add]
    exact mul_ne_zero bu derUnit
  have un : (b*c).derivative≠0 := fun z => u (by simp [z])
  have dn : δ≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have ldn : δ^4*(b*c).derivative≠0 := mul_ne_zero (pow_ne_zero _ dn) un
  have e : δ^4*(b*c).derivative=(D.gj 2*b).derivative*U^4 := zero_P0_shifted_derivative S p0 y
  rcases matched with z|lt
  · change U=0 at z
    exact ldn (by rw [e,z,zero_pow (by decide : 4≠0),mul_zero])
  change δ.rootMultiplicity x< U.rootMultiplicity x at lt
  have rn : (D.gj 2*b).derivative*U^4≠0 := e ▸ ldn
  have Un : U≠0 := fun z => rn (by simp [z])
  have eq := congrArg (Polynomial.rootMultiplicity x) e
  rw [rootMultiplicity_mul ldn,rootMultiplicity_mul rn,root_pow δ dn,root_pow U Un,
    rootMultiplicity_eq_zero u,add_zero] at eq
  omega


private theorem leading_unit_of_nonzero_slope_fibre {D : KerD45Data}
    (i : I) (one : D.k i=1)
    (fibre : D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (bz : (D.gj 1).eval (BinaryIRSProfile.domain i)=0) :
    (D.gj 2).eval (BinaryIRSProfile.domain i)≠0 := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  intro az
  change (D.gj 2).eval x=0 at az
  change (D.gj 1).eval x=0 at bz
  have e := (D.local_biMult_f0_f1 i).2 0 0 (by rw [one]; decide)
  rw [←shifted_constant,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at e
  change (D.f1.eval (C y)).eval x=0 at e
  have form : D.f1.eval (C y)=(D.gj 2)*(C y)^4+(D.gj 1)*(C y)^2+D.gj 0 := by
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [eval_add,eval_mul,eval_C,eval_pow,eval_X]
    ring
  rw [form,eval_add,eval_add,eval_mul,eval_mul,az,bz,zero_mul,zero_mul,zero_add,zero_add] at e
  apply fibre
  change D.f1.map (evalRingHom x)=0
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_C,Polynomial.coe_evalRingHom,az,bz,e]

theorem order_one_double_of_zero_P0_nonzero_fibre {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (i : I) (one : D.k i=1)
    (fibre : D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (pure : (D.gj 1).eval (BinaryIRSProfile.domain i)=0 → ∃ R T : E,
      (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
        (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    : (X-C (BinaryIRSProfile.domain i))^2∣D.f1.eval (C (D.y i)) := by
  by_cases b : (D.gj 1).eval (BinaryIRSProfile.domain i)=0
  · obtain ⟨R,T,normal⟩ := pure b
    exact order_one_double_of_fourth_normal_form S i one
      (leading_unit_of_nonzero_slope_fibre i one fibre b) R T normal
  · exact order_one_double_of_zero_P0 S p0 i one b












end ProximityPrize.SubmissionBinaryLower.B6407OrderOneProfile
end UnitOfOrderOneProfile6407

-- Source unit HighThreeProfile6407.lean
section UnitOfHighThreeProfile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HighThreeProfile

open Polynomial B6407Table4Common B6401ContactKerD B6401KerDOrders B6407Prefix
open B6407ExteriorNative B6407ExteriorHasse
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem order_three_fibre {D : KerD45Data} (i : I) (three : D.k i=3)
    (primitive : D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let x := BinaryIRSProfile.domain i
    let y := D.y i
    D.f1.map (evalRingHom x)=0 ∧
    taylor y (D.f0.map (evalRingHom x))=monomial 5 ((D.gj 2).derivative.eval x) ∧
    (D.gj 2).derivative.eval x≠0 ∧ (D.gj 2).rootMultiplicity x=1 := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let sf := shiftBi x y D.f0
  let sh := shiftBi x y D.f1
  have raw := D.local_biMult_f0_f1 i
  have h0 (j : ℕ) (lo : j<5) : (sh.coeff j).coeff 0=0 :=
    raw.2 0 j (by rw [three]; simpa using lo)
  have f0 (j : ℕ) (lo : j<5) : (sf.coeff j).coeff 0=0 :=
    raw.1 0 j (by rw [three]; simpa using lo)
  have hc : sh.natDegree≤4 := (shift_degree _ _ _).le.trans D.f1_natDegree_eq.le
  have fc : sf.natDegree≤5 := (shift_degree _ _ _).le.trans D.f0_natDegree_le
  have zero : residue sh=0 := by
    apply Polynomial.ext_iff.mpr
    intro j
    rw [residue,coeff_map,coeff_zero]
    change (sh.coeff j).eval 0=0
    by_cases ht : j<5
    · rw [←coeff_zero_eq_eval_zero,h0 _ ht]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
  have zr : D.f1.map (evalRingHom x)=0 := by
    change residue (shiftBi x y D.f1)=0 at zero
    rw [shifted_fibre] at zero
    exact (taylorEquiv y).injective (by simpa using zero)
  have top : (residue sf).coeff 5=(D.gj 2).derivative.eval x := by
    change (residue (shiftBi x y D.f0)).coeff 5=_
    rw [residue,coeff_map,D.shiftBi_f0_eq,Fin.sum_univ_three]
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
    norm_num [gj_derivative,KerD45Data.Bsh,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_pow]
  have e : residue sf=monomial 5 ((D.gj 2).derivative.eval x) := by
    apply Polynomial.ext_iff.mpr
    intro j
    by_cases h : j=5
    · simpa [h] using top
    · rw [coeff_monomial,Finsupp.single_eq_of_ne h]
      change (residue sf).coeff j=0
      rw [residue,coeff_map]
      change (sf.coeff j).eval 0=0
      by_cases ht : j<5
      · rw [←coeff_zero_eq_eval_zero,f0 _ ht]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
  have dn : (D.gj 2).derivative.eval x≠0 := by
    intro z
    rw [z,monomial_zero_right] at e
    change residue (shiftBi x y D.f0)=0 at e
    rw [shifted_fibre] at e
    have ff := (taylorEquiv y).injective (by simpa using e)
    exact ((primitive.resolve_right (fun nz => nz zr)) ff)
  have az : (D.gj 2).eval x=0 := by
    have z := congrArg (fun p : K[X] => p.coeff 4) zr
    rw [coeff_map,coeff_zero,D.f1_eq_sum,Fin.sum_univ_three] at z
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] at z
    norm_num at z
    exact z
  have dd : (D.gj 2).derivative≠0 := fun z => dn (by simp [z])
  have dl := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 2) x dd
  rw [rootMultiplicity_eq_zero dn] at dl
  have pos := (rootMultiplicity_pos D.g2_ne_zero).mpr az
  change 0<(D.gj 2).rootMultiplicity x at pos
  change residue (shiftBi x y D.f0)=_ at e
  rw [shifted_fibre] at e
  refine ⟨zr,e,dn,?_⟩
  change (D.gj 2).rootMultiplicity x=1
  omega

private theorem spatial_shift_coeff {F : Type*} [Field F] (f : BiPoly F) (x y : F) (j : ℕ) :
    ((taylor (C y) f).coeff j).comp (C x+X)=(shiftBi x y f).coeff j := by
  let j₀ := compRingHom (C x+X)
  have inside : (X+C (C y) : BiPoly F).map j₀=C (C y)+X := by
    rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
    change X+C ((C y).comp (C x+X))=C (C y)+X
    rw [C_comp,add_comm]
  have e : (taylor (C y) f).map j₀=shiftBi x y f := by
    rw [taylor_apply,Polynomial.map_comp,inside]
    rfl
  have h := congrArg (fun p : BiPoly F => p.coeff j) e
  rw [coeff_map] at h
  exact h

private theorem horizontal_shift_odd_zero (D : KerD45Data) (x y : K) (j n : ℕ) :
    ((shiftBi x y D.f0).coeff j).coeff (2*n+1)=0 := by
  rw [D.shiftBi_f0_eq,finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k _
  rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  split_ifs <;> simp only [coeff_add,coeff_zero,zero_add,add_zero] <;>
    first | exact comp_X_sq_coeff_odd _ n | rw [comp_X_sq_coeff_odd,comp_X_sq_coeff_odd,add_zero]

private theorem order_three_even_ordinate_coefficient {D : KerD45Data}
    (i : I) (three : D.k i=3) (j : ℕ) (j₀ : j=0 ∨ j=2 ∨ j=4) :
    (X-C (BinaryIRSProfile.domain i))^(6-j)∣(taylor (C (D.y i)) D.f0).coeff j := by
  apply pow_dvd_of_shift_coeff_zero
  intro n hn
  rw [spatial_shift_coeff]
  by_cases lo : n+j<5
  · exact (D.local_biMult_f0_f1 i).1 n j (by rw [three]; exact lo)
  · have e : n=2*(n/2)+1 := by omega
    rw [e]
    exact horizontal_shift_odd_zero D _ _ j (n/2)

theorem native_even_ordinate_contact {D : KerD45Data} (i : I) (j : ℕ)
    (hj : j=0 ∨ j=2 ∨ j=4) :
    (X-C (BinaryIRSProfile.domain i))^(2*D.k i-j) ∣ (taylor (C (D.y i)) D.f0).coeff j := by
  apply pow_dvd_of_shift_coeff_zero
  intro n hn
  rw [spatial_shift_coeff]
  by_cases lo : n+j<2*D.k i-1
  · exact (D.local_biMult_f0_f1 i).1 n j lo
  · have e : n=2*(n/2)+1 := by rcases hj with rfl|rfl|rfl <;> omega
    rw [e]
    exact horizontal_shift_odd_zero D _ _ j (n/2)

private theorem taylor_coeff_congr_dvd {R : Type*} [CommRing R] (P : R[X])
    (liftY y z : R) (j : ℕ) (divides : z ∣ liftY-y) (h : z ∣ (taylor y P).coeff j) :
    z ∣ (taylor liftY P).coeff j := by
  rw [taylor_coeff] at h ⊢
  let H := hasseDeriv j P
  change z ∣ H.eval y at h
  have d := _root_.map_dvd (evalRingHom liftY) (X_sub_C_dvd_sub_C_eval (p := H) (a := y))
  have e : liftY-y ∣ H.eval liftY-H.eval y := by
    simpa only [map_sub, coe_evalRingHom, eval_X, eval_C] using d
  have e' := dvd_add (divides.trans e) h
  simpa only [sub_add_cancel] using e'

/-- Any ordinate lift congruent to the received ordinate through order eight
preserves the even Taylor contacts of the native free row. -/
theorem native_even_ordinate_contact_flat_lift {D : KerD45Data} (i : I) (j : ℕ)
    (hj : j=0 ∨ j=2 ∨ j=4) (small : D.k i≤4) (liftY : K[X])
    (lift : (X-C (BinaryIRSProfile.domain i))^8 ∣ liftY-C (D.y i)) :
    (X-C (BinaryIRSProfile.domain i))^(2*D.k i-j) ∣ (taylor liftY D.f0).coeff j := by
  exact taylor_coeff_congr_dvd D.f0 liftY (C (D.y i)) _ j
    ((pow_dvd_pow _ (by omega)).trans lift) (native_even_ordinate_contact i j hj)

theorem order_three_horizontal_orders {D : KerD45Data} (i : I) (three : D.k i=3) :
    let x := BinaryIRSProfile.domain i
    let y := D.y i
    (X-C x)^5∣D.f1.eval (C y) ∧
    (X-C x)^6∣D.f0.eval (C y) ∧
    (X-C x)^4∣(taylor (C y) D.f0).coeff 2 ∧
    (X-C x)^2∣(taylor (C y) D.f0).coeff 4 := by
  dsimp only
  have eq (f : BiPoly K) : (taylor (C (D.y i)) f).coeff 0=f.eval (C (D.y i)) := by
    rw [coeff_zero_eq_eval_zero,taylor_eval,zero_add]
  refine ⟨?_,?_,?_,?_⟩
  · rw [←eq]
    apply pow_dvd_of_shift_coeff_zero
    intro n hn
    rw [spatial_shift_coeff]
    exact (D.local_biMult_f0_f1 i).2 n 0 (by rw [three]; simpa using hn)
  · rw [←eq]
    exact order_three_even_ordinate_coefficient i three 0 (Or.inl rfl)
  · exact order_three_even_ordinate_coefficient i three 2 (Or.inr (Or.inl rfl))
  · exact order_three_even_ordinate_coefficient i three 4 (Or.inr (Or.inr rfl))

theorem native_middle_contact {D : KerD45Data} (i : I) :
    (X-C (BinaryIRSProfile.domain i))^(2*D.k i-3) ∣ D.gj 1 := by
  let y := D.y i
  have sq : (X + C (C y) : BiPoly K)^2 = X^2 + C ((C y)^2) := by
    rw [add_pow_char _ _ 2, map_pow]
  have fourth : (X + C (C y) : BiPoly K)^4 = X^4 + C ((C y)^4) := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, sq, add_pow_char _ _ 2, ← pow_mul, ← map_pow,
      ← pow_mul]
  have mid : (taylor (C y) D.f1).coeff 2 = D.gj 1 := by
    have constCoeff (n : ℕ) : (((C (C y) : BiPoly K)^n).coeff 2) = 0 := by
      rw [← map_pow (C : K[X] →+* BiPoly K), coeff_C]
      rfl
    rw [taylor_apply, D.f1_eq_sum, Fin.sum_univ_three]
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [sq, fourth, mul_add, coeff_add, coeff_C_mul_X_pow]
    rw [constCoeff, constCoeff, mul_zero, mul_zero, add_zero, add_zero]
  rw [← mid]
  apply pow_dvd_of_shift_coeff_zero
  intro n hn
  rw [spatial_shift_coeff]
  exact (D.local_biMult_f0_f1 i).2 n 2 (by omega)

theorem order_three_middle_dvd {D : KerD45Data} (i : I) (three : D.k i=3) :
    (X-C (BinaryIRSProfile.domain i))^3 ∣ D.gj 1 := by
  have h := native_middle_contact (D := D) i
  rw [three] at h
  exact h

theorem native_slope_divisibility_of_flat_lift {D : KerD45Data} (i : I) (n : ℕ) (small : n≤8)
    (liftY : K[X]) (lift : (X-C (BinaryIRSProfile.domain i))^8 ∣ liftY-C (D.y i))
    (raw : (X-C (BinaryIRSProfile.domain i))^n ∣ D.f1.eval (C (D.y i))) :
    (X-C (BinaryIRSProfile.domain i))^n ∣ D.f1.eval liftY := by
  rw [← taylor_coeff_zero] at raw ⊢
  exact taylor_coeff_congr_dvd D.f1 liftY (C (D.y i)) _ 0
    ((pow_dvd_pow _ small).trans lift) raw

theorem native_horizontal_slope_contact_flat_lift {D : KerD45Data} (i : I)
    (small : D.k i ≤ 4) (liftY : K[X])
    (lift : (X-C (BinaryIRSProfile.domain i))^8 ∣ liftY-C (D.y i)) :
    (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1) ∣ D.f1.eval liftY := by
  rw [← taylor_coeff_zero]
  apply taylor_coeff_congr_dvd D.f1 liftY (C (D.y i)) _ 0 ((pow_dvd_pow _ (by omega)).trans lift)
  apply pow_dvd_of_shift_coeff_zero
  intro n hn
  rw [spatial_shift_coeff]
  exact (D.local_biMult_f0_f1 i).2 n 0 (by omega)

private theorem shifted_f0_coefficients (D : KerD45Data) (y : K) :
    (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y ∧
    (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y := by
  have noShift (j : ℕ) : (taylor (C y) D.f0).coeff j=(shiftBi 0 y D.f0).coeff j := by
    have e := spatial_shift_coeff D.f0 0 y j
    simpa only [map_zero,zero_add,comp_X] using e
  rw [noShift 2,noShift 4,D.shiftBi_f0_eq,Fin.sum_univ_three]
  constructor <;>
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] <;>
    norm_num [gj_derivative,KerD45Data.A0sh,KerD45Data.Bsh,add_comp,mul_comp,C_comp] <;> ring

/-- Preserve all three differentiated contact bounds while substituting a
flat polynomial ordinate. The plane denominator may vanish at the node. -/
theorem native_derivative_contacts_of_flat_lift {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (small : D.k i ≤ 4) (liftY : K[X]) (flat : liftY.derivative = 0)
    (lift : (X-C (BinaryIRSProfile.domain i))^8 ∣ liftY-C (D.y i)) :
    let z := X-C (BinaryIRSProfile.domain i)
    let δ := S.p.comp (X^2)
    let U := S.R+δ*liftY
    (z^(2*D.k i)*δ ∣ ((D.f1.eval liftY)*U).derivative) ∧
    (z^(2*D.k i-2)*δ ∣ (D.gj 1*U).derivative) ∧
    (z^(2*D.k i-4)*δ ∣ (D.gj 2*U).derivative) := by
  dsimp only
  let z := X-C (BinaryIRSProfile.domain i)
  let δ := S.p.comp (X^2)
  let U := S.R+δ*liftY
  have each (j : Fin 3) : (D.gj j*U).derivative =
      δ*((D.Pj j).comp (X^2)+(D.gj j).derivative*liftY) := by
    unfold U
    rw [mul_add, derivative_add, syzygy_derivative S j]
    simp only [derivative_mul, show δ.derivative = 0 from derivative_comp_square _, flat,
      zero_mul, mul_zero, add_zero]
    ring
  have main : ((D.f1.eval liftY)*U).derivative = δ*(D.f0.eval liftY) := by
    rw [D.f1_eq_sum, D.f0_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, eval_add, eval_mul, eval_C, eval_pow,
      eval_X, ← gj_derivative]
    norm_num only [Nat.reduceMul, Nat.reduceAdd, pow_zero, pow_one, mul_one]
    have eq : (D.gj 0+D.gj 1*liftY^2+D.gj 2*liftY^4)*U =
        D.gj 0*U+(D.gj 1*U)*liftY^2+(D.gj 2*U)*liftY^4 := by ring
    rw [eq, derivative_add, derivative_add, derivative_mul (f := D.gj 1*U),
      derivative_mul (f := D.gj 2*U), each 0, each 1, each 2]
    simp only [derivative_square, derivative_fourth, mul_zero, add_zero]
    ring
  have dc := native_even_ordinate_contact_flat_lift i 0 (Or.inl rfl) small liftY lift
  rw [taylor_coeff_zero, Nat.sub_zero] at dc
  obtain ⟨h1, h2⟩ := shifted_f0_coefficients D (D.y i)
  have dm (j : Fin 3) (n : ℕ) (nle : n ≤ 8)
      (h : z^n ∣ (D.Pj j).comp (X^2)+(D.gj j).derivative*C (D.y i)) :
      z^n ∣ (D.Pj j).comp (X^2)+(D.gj j).derivative*liftY := by
    have d : z^n ∣ (D.gj j).derivative*(liftY-C (D.y i)) :=
      dvd_mul_of_dvd_right ((pow_dvd_pow z nle).trans lift) _
    convert dvd_add h d using 1 <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [main, mul_comm (z^(2*D.k i)) δ]
    exact mul_dvd_mul_left _ dc
  · rw [each 1, mul_comm (z^(2*D.k i-2)) δ]
    apply mul_dvd_mul_left δ
    apply dm 1 _ (by omega)
    rw [← h1]
    exact native_even_ordinate_contact i 2 (Or.inr (Or.inl rfl))
  · rw [each 2, mul_comm (z^(2*D.k i-4)) δ]
    apply mul_dvd_mul_left δ
    apply dm 2 _ (by omega)
    rw [← h2]
    exact native_even_ordinate_contact i 4 (Or.inr (Or.inr rfl))



section Chart
variable {F : Type*} [Field F] [CharP F 2]



end Chart






section OriginalChart
variable {F : Type*} [Field F] [CharP F 2]





end OriginalChart





end ProximityPrize.SubmissionBinaryLower.B6407HighThreeProfile
end UnitOfHighThreeProfile6407
