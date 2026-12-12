import ProximityPrize.SubmissionBinaryLower.ReceiverGradedJets6411
import ProximityPrize.SubmissionBinaryLower.ReceiverNativeOddPole6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
open B6401ResLineOrd B6401ContactKerD B6401QuotInterp B6407HomogeneousShear B6407GradedShear
open B6402QuotientSpace B6402SeedCoordinates B6402PrimarySystem
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
local notation (priority := high) "X" => Polynomial.X
variable {K L:Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]

noncomputable def exteriorChart6411 (e:K→+*L) (x:L) : K[X][X]→+*L[X][X] :=
    (taylorAlgHom (C x)).toRingHom.comp (Polynomial.mapRingHom (Polynomial.mapRingHom e))

private theorem chart_zero (e:K→+*L) (x:L) (p:K[X][X]) :
    (exteriorChart6411 e x p).coeff 0=(p.map (Polynomial.mapRingHom e)).eval (C x) := by
  change (taylor (C x) _).coeff 0=_
  rw [taylor_coeff_zero,Polynomial.coe_mapRingHom]

private theorem slope_odd_coeffs (F:ContactPoly (Polynomial K)) (lin:F.natDegree ≤ 1)
    (inv:contactDeriv F=0) : (F.coeff 1).coeff 1=0 ∧ (F.coeff 1).coeff 3=0 := by
  have d := (contact_coefficients F lin inv).1
  have eq0 := congrArg (fun p:BiPoly (Polynomial K) => p.coeff 0) d
  have eq2 := congrArg (fun p:BiPoly (Polynomial K) => p.coeff 2) d
  simp only [coeff_derivative,coeff_zero] at eq0 eq2
  have three : (3:K[X][X])=1 := by
    have z : (2:K[X][X])=0:=CharTwo.two_eq_zero
    linear_combination z
  constructor
  · simpa using eq0
  · have cast : ((2:ℕ):K[X][X])+1=1 := by rw [Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add]
    rw [cast,mul_one] at eq2
    exact eq2

theorem mapped_source_exterior_high6411 (e:K→+*L) (x:L) (F:ContactPoly (Polynomial K))
    (d:K[X][X]) (red:IsReduced ((F.coeff 1).coeff 4) d)
    (lin:F.natDegree ≤ 1) (inv:contactDeriv F=0) (f0:(F.coeff 0).natDegree ≤ 5)
    (f1:(F.coeff 1).natDegree ≤ 4) (mid:(F.coeff 1).coeff 2=0)
    (van:((((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e)).eval (C x))=0 ∧
         (((F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom e)).eval (C x)=0 ∧
         (d.map (Polynomial.mapRingHom e)).eval (C x)=0)
    (w W s q T J:ℕ) (hw:1<w) (u:Global K w W s q T)
    (cap:(changedOrdinate (shearRatio d) (source q T u)).natDegree ≤ J) :
    JetCap (resultant (F.map (Polynomial.mapRingHom (exteriorChart6411 e x)))
      ((source q T u).map (Polynomial.mapRingHom (exteriorChart6411 e x))) 1 s) (J+3*s) := by
  let φ := exteriorChart6411 e x
  let f:=F.map (Polynomial.mapRingHom φ)
  have Fcoef (k n:ℕ) : ((f.coeff k).coeff n).coeff 0=
      ((((F.coeff k).coeff n).map (Polynomial.mapRingHom e)).eval (C x)) := by
    simp only [f,coeff_map,Polynomial.coe_mapRingHom,φ,chart_zero]
  have ma := natDegree_map_le (p:=F.coeff 0) (f:=φ)
  have mb := natDegree_map_le (p:=F.coeff 1) (f:=φ)
  have top (k:ℕ): (f.coeff k).natDegree ≤ (F.coeff k).natDegree := by
    change ((F.map (Polynomial.mapRingHom φ)).coeff k).natDegree ≤ _
    simp only [coeff_map,Polynomial.coe_mapRingHom]
    exact natDegree_map_le
  obtain ⟨one,three⟩ := slope_odd_coeffs F lin inv
  have fa (j:ℕ) (small:4<j) : ((f.coeff 0).coeff j).coeff 0=0 := by
    by_cases h:5<j
    · rw [coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt h)),coeff_zero]
    · have z:j=5:=by omega
      rw [z,Fcoef,contact_leading F lin inv]
      exact van.2.1
  have fb (j:ℕ) (small:0<j) : ((f.coeff 1).coeff j).coeff 0=0 := by
    by_cases h:4<j
    · rw [coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)),coeff_zero]
    · rw [Fcoef]
      have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4:=by omega
      rcases cases with rfl|rfl|rfl|rfl
      · simp [one]
      · simp [mid]
      · simp [three]
      · exact van.1
  have firstFour : ((f.coeff 1).coeff 4).coeff 1=0 := by
    simp only [f, coeff_map, Polynomial.coe_mapRingHom, φ]
    change (taylor (C x) (((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e))).coeff 1=0
    rw [taylor_coeff_one,derivative_map]
    exact van.2.1
  obtain ⟨A,B,E⟩:=native_jet_inputs (f.coeff 0) (f.coeff 1) (φ d) (φ d.derivative)
    ((top 0).trans f0) ((top 1).trans f1) ((chart_zero e x d).trans van.2.2) fa fb firstFour
  obtain ⟨ci,cs,cw,ct⟩:=source_bounds (show 0<w by omega) u
  obtain ⟨v,ve⟩:=gradedSource_complete red.1 red.2.1 w W s q T J hw (source q T u) ci cw cs ct cap
  have bound := native_graded_jet_cap6411 φ f d w W s q T J (by omega) v (natDegree_map_le.trans lin) A B E
  rw [ve] at bound
  exact bound

theorem source_exterior_high6411 (e:K→+*L) (x:L) (F:ContactPoly (Polynomial K))
    (d:K[X][X]) (red:IsReduced ((F.coeff 1).coeff 4) d)
    (lin:F.natDegree ≤ 1) (inv:contactDeriv F=0) (f0:(F.coeff 0).natDegree ≤ 5)
    (f1:(F.coeff 1).natDegree ≤ 4) (mid:(F.coeff 1).coeff 2=0)
    (van:((((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e)).eval (C x))=0 ∧
         (((F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom e)).eval (C x)=0 ∧
         (d.map (Polynomial.mapRingHom e)).eval (C x)=0)
    (w W s q T J:ℕ) (hw:1<w) (u:Global K w W s q T)
    (cap:(changedOrdinate (shearRatio d) (source q T u)).natDegree ≤ J) :
    JetCap ((resultant F (source q T u) 1 s).map (exteriorChart6411 e x)) (J+3*s) := by
  have h:=mapped_source_exterior_high6411 e x F d red lin inv f0 f1 mid van w W s q T J hw u cap
  have eq:=resultant_map_map (R:=BiPoly (Polynomial K)) (S:=BiPoly (Polynomial L)) F (source q T u) 1 s (Polynomial.mapRingHom (exteriorChart6411 e x))
  exact (congrArg (fun p : L[X][X][X] => JetCap p (J+3*s)) eq).mp h

#print axioms mapped_source_exterior_high6411
#print axioms source_exterior_high6411
end ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
