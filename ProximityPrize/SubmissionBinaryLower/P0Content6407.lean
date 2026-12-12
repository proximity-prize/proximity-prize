import ProximityPrize.SubmissionBinaryLower.ExteriorNativePoints6407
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
    11*2097152+r*outside.card≤F.natDegree := by
  classical
  let Nodes := I ⊕ (↥outside)
  let point : Nodes→L := Sum.elim (fun i => ι (BinaryIRSProfile.domain i)) (fun x => x.val)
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
    (p0 : S.P0=0) (low : 5504993≤D.W_F) (high : D.W_F≤5511799)
    (two : ∀ i,D.k i=2)
    (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    15*(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree≤
      (9*D.W_F-49283042)+5*(D.W_F-5242874)+5*(D.W_F-5493212) := by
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
