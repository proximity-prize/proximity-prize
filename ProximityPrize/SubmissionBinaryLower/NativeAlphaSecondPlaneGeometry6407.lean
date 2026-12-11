import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstSites6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstPlaneOrders6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open B6407ExteriorNative ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4350
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

/-- Native shifted plane information used by the second alpha layer.
The integer m is its effective local pole order. -/
theorem native_alpha_shifted_plane_geometry_credit {D : KerD45Data} (s : KerD45Syzygy D)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    ∃ (y : K) (e m : ℤ),
      let i := squarePolarAllowance D x
      let c := alphaThreeCredit D x
      let V := ext (planeValue s+planeMap (C y))
      let P := ext (planeMap (p+q*C y))
      let Q := ext (planeMap q)
      let a := ext (planeMap (D.gj 2))
      let b := ext (planeMap (D.gj 1))
      let M := ext (planeMap Ndom)
      let k := ext (nativeDeterminantValue p q r)
      let U := ext (nativeShiftedQuotient s q r)
      let F := ext (planeMap (D.f1.eval (C y)))
      ((e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1)) ∧
      ord x M=e ∧ -i ≤ ord x b-e ∧ 0 ≤ m ∧ m+4*c ≤ 2*ord x Q ∧
      2*((m+1)/2)-2*i+4*c ≤ ord x k ∧
      -ord x U ≤ max 0 (2*m-ord x Q)+2*i ∧
      (V=0 ∨ e-i-m ≤ ord x V) ∧ (P=0 ∨ (m+1)/2+e-i ≤ ord x P) ∧
      (0 < m → V≠0 ∧ ord x V=e-i-m) ∧
      (rationalDerivative (a*V)=0 ∨ 0 ≤ ord x (rationalDerivative (a*V))) ∧
      (rationalDerivative (b*V)=0 ∨ 2*(e-i) ≤ ord x (rationalDerivative (b*V))) ∧
      (F=0 ∨ 3*(e-i) ≤ ord x F) := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let M := ext (planeMap Ndom)
  let v := ext (planeValue s)
  let P₀ := ext (planeMap p)
  let Q := ext (planeMap q)
  let B₀ := ext (planeMap r)
  let k := ext (nativeDeterminantValue p q r)
  let U := ext (nativeShiftedQuotient s q r)
  let i := squarePolarAllowance D x
  let c := alphaThreeCredit D x
  have mN : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have qN : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have kN : k≠0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
  have uN : U≠0 := (_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
  have det : M^2*k=P₀^2+Q*B₀ := by
    have h : (planeMap Ndom)^2*nativeDeterminantValue p q r=(planeMap p)^2+planeMap q*planeMap r := by
      unfold nativeDeterminantValue
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,k,P₀,Q,B₀,map_mul,map_pow,map_add] using congrArg ext h
  have quo : M^2*U=B₀+Q*v^2 := by
    have h : (planeMap Ndom)^2*nativeShiftedQuotient s q r=planeMap r+planeMap q*(planeValue s)^2 := by
      unfold nativeShiftedQuotient
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,U,B₀,Q,v,map_mul,map_pow,map_add] using congrArg ext h
  have reg (u : K[X]) : 0 ≤ ord x (ext (planeMap u)) := by rw [extended_polynomial_order]; positivity
  have Pv : 0 ≤ ord x (P₀^2*v) := polynomial_product_regular s 2 0 p p2 x
  have Qv : 0 ≤ ord x (Q^2*v) := polynomial_product_regular s 2 1 q q2 x
  have Bv : 0 ≤ ord x (B₀^2*v) := polynomial_product_regular s 1 0 r r2 x
  have off (e : ℤ) (me : ord x M=e) (ic : i=e) (site : e=0 ∨ e=1) (cc : c=0) :
      ∃ m : ℤ, ((e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1)) ∧
        ord x M=e ∧ -i ≤ ord x b-e ∧ 0 ≤ m ∧ m+4*c ≤ 2*ord x Q ∧
        2*((m+1)/2)-2*i+4*c ≤ ord x k ∧
        -ord x U ≤ max 0 (2*m-ord x Q)+2*i ∧
        (v=0 ∨ e-i-m ≤ ord x v) ∧ (P₀=0 ∨ (m+1)/2+e-i ≤ ord x P₀) ∧
        (0 < m → v≠0 ∧ ord x v=e-i-m) ∧
        (rationalDerivative (a*v)=0 ∨ 0 ≤ ord x (rationalDerivative (a*v))) ∧
        (rationalDerivative (b*v)=0 ∨ 2*(e-i) ≤ ord x (rationalDerivative (b*v))) ∧
        ((ext (planeMap (D.f1.eval (C 0))))=0 ∨ 3*(e-i) ≤ ord x (ext (planeMap (D.f1.eval (C 0))))) := by
    obtain ⟨m,m0,mθ,kC,uC,vC,pC,pos⟩ := alpha_plane_off_high_full
      (p:=P₀) (q:=Q) (r:=B₀) (V:=v) (M:=M) (k:=k) (U:=U)
      x qN mN kN uN det quo e me (reg p) (reg q) (reg r) Pv Qv Bv
    have side : (e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1) := by
      rcases site with h|h
      · exact Or.inl ⟨h,ic.trans h⟩
      · exact Or.inr (Or.inr ⟨h,ic.trans h⟩)
    have b0 : 0 ≤ ord x b := reg _
    have bh : -i ≤ ord x b-e := by rw [ic]; linarith only [b0]
    refine ⟨m,side,me,bh,m0,by rw [cc,mul_zero,add_zero]; exact mθ,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [ic,cc,mul_zero,add_zero] using kC
    · simpa only [ic] using uC
    · right
      rw [ic,sub_self,zero_sub]
      exact vC
    · rw [ic,add_sub_assoc,sub_self,add_zero]
      exact pC
    · rw [ic,sub_self,zero_sub]
      exact pos
    · exact Or.inr (coefficient_derivative_regular s 2 x)
    · rw [ic,sub_self,mul_zero]
      exact Or.inr (coefficient_derivative_regular s 1 x)
    · rw [ic,sub_self,mul_zero]
      exact Or.inr (reg _)
  by_cases loc : ∃ n : I, x=jK (BinaryIRSProfile.domain n)
  · obtain ⟨j,ix⟩ := loc
    have me : ord x M=1 := square_polar_order_locator x ⟨j,ix⟩
    have credit : c=(if D.k j=3 then 1 else 0) := alphaThreeCredit_at D j x ix
    by_cases hi : 2 ≤ D.k j
    · have ic : i=0 := by
        unfold i squarePolarAllowance
        apply if_neg
        intro hx
        obtain ⟨z,mz,eq⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain z)=x at eq
        have h := BinaryIRSProfile.domain.injective ((jK).injective (eq.trans ix))
        have o := (Finset.mem_filter.mp mz).2
        rw [h] at o
        omega
      let y := D.y j
      let Y₀ := ext (planeMap (C y))
      let V := ext (planeValue s+planeMap (C y))
      let P := ext (planeMap (p+q*C y))
      let R := ext (planeMap (r+q*(C y)^2))
      let cy := D.f1.eval (C y)
      let F := ext (planeMap cy)
      have ve : V=v+Y₀ := by simp only [V,v,Y₀,map_add]
      have pe : P=P₀+Q*Y₀ := by simp only [P,P₀,Q,Y₀,map_add,map_mul]
      have re : R=B₀+Q*Y₀^2 := by simp only [R,B₀,Q,Y₀,map_add,map_mul,map_pow]
      obtain ⟨_,a₂,a₃⟩ := translated_sums Q P₀ B₀ v Y₀
      have det' : M^2*k=P^2+Q*R := by rw [pe,re,a₂]; exact det
      have quo' : M^2*U=R+Q*V^2 := by rw [re,ve,a₃]; exact quo
      have c0 : 0 ≤ c := by rw [credit]; split <;> omega
      have data := alpha_high_contact_extension s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
      have data' : (P=0 ∨ 1+2*c ≤ ord x P) ∧ 2*c ≤ ord x Q ∧ (R=0 ∨ 2+2*c ≤ ord x R) ∧
          (V≠0 → ord x V ≤ 0 → (P=0 ∨ 3+4*c ≤ 2*ord x P+ord x V) ∧
            1+4*c ≤ 2*ord x Q+ord x V ∧ (R=0 ∨ 5+4*c ≤ 2*ord x R+ord x V)) := by
        rw [credit]
        exact data
      obtain ⟨pC,qC,rC,mixed⟩ := data'
      obtain ⟨m,m0,mθ,kC,uC,vC,pC,pos⟩ := alpha_plane_high_full (p:=P) (q:=Q) (r:=R)
        (V:=V) (M:=M) (k:=k) (U:=U) x qN mN kN uN det' quo' me c c0 pC qC rC mixed
      have b1 : 1 ≤ ord x b := by
        dsimp only [b]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        have h := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site j hi)
        omega
      obtain ⟨ad,bd⟩ := native_high_shifted_contacts s j (cap j)
      have ad' : rationalDerivative (a*V)=0 ∨ 0 ≤ ord x (rationalDerivative (a*V)) := by
        dsimp only [a,V]
        rw [←map_mul,rationalDerivative_extend,ix]
        exact extended_order_at_least _ _ 0 (ad.imp_right ((by positivity : (0:ℤ) ≤ ↑(2*D.k j-4:ℕ)).trans ·))
      have bd' : rationalDerivative (b*V)=0 ∨ 2 ≤ ord x (rationalDerivative (b*V)) := by
        dsimp only [b,V]
        rw [←map_mul,rationalDerivative_extend,ix]
        have h : (2:ℤ) ≤ ↑(2*D.k j-2:ℕ) := by omega
        exact extended_order_at_least _ _ 2 (bd.imp_right (h.trans ·))
      have f3 : F=0 ∨ 3 ≤ ord x F := by
        by_cases z : cy=0
        · exact Or.inl (by dsimp only [F]; rw [z,map_zero,map_zero])
        have h : 2*D.k j-1 ≤ cy.rootMultiplicity (BinaryIRSProfile.domain j) :=
          (le_rootMultiplicity_iff z).mpr (native_shifted_slope_contact j)
        right
        dsimp only [F]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        omega
      refine ⟨y,1,m,Or.inr (Or.inl ⟨rfl,ic⟩),me,?_,m0,mθ,?_,?_,?_,?_,?_,ad',?_,?_⟩
      · rw [show squarePolarAllowance D x=0 from ic]
        linarith only [b1]
      · simpa only [show squarePolarAllowance D x=0 from ic,mul_zero,sub_zero] using kC
      · simpa only [show squarePolarAllowance D x=0 from ic,mul_zero,add_zero] using uC
      · simpa only [show squarePolarAllowance D x=0 from ic,sub_zero] using vC
      · simpa only [show squarePolarAllowance D x=0 from ic,sub_zero] using pC
      · simpa only [show squarePolarAllowance D x=0 from ic,sub_zero] using pos
      · simpa only [show squarePolarAllowance D x=0 from ic,sub_zero,mul_one] using bd'
      · simpa only [show squarePolarAllowance D x=0 from ic,sub_zero,mul_one] using f3
    · have ic : i=1 := by
        unfold i squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      have cc : c=0 := credit.trans (if_neg (by omega))
      obtain ⟨m,h⟩ := off 1 me ic (Or.inr rfl) cc
      exact ⟨0,1,m,by simpa only [C_0,map_zero,add_zero,mul_zero] using h⟩
  · have me : ord x M=0 := square_polar_order_locator_exterior x loc
    have ic : i=0 := by
      unfold i squarePolarAllowance
      apply if_neg
      intro hx
      obtain ⟨j,_,e⟩ := Finset.mem_map.mp hx
      exact loc ⟨j,e.symm⟩
    obtain ⟨m,h⟩ := off 0 me ic (Or.inl rfl) (alphaThreeCredit_exterior D x loc)
    exact ⟨0,0,m,by simpa only [C_0,map_zero,add_zero,mul_zero] using h⟩

theorem native_alpha_shifted_plane_geometry {D : KerD45Data} (s : KerD45Syzygy D)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    ∃ (y : K) (e m : ℤ),
      let i := squarePolarAllowance D x
      let c := alphaThreeCredit D x
      let V := ext (planeValue s+planeMap (C y))
      let P := ext (planeMap (p+q*C y))
      let Q := ext (planeMap q)
      let a := ext (planeMap (D.gj 2))
      let b := ext (planeMap (D.gj 1))
      let M := ext (planeMap Ndom)
      let k := ext (nativeDeterminantValue p q r)
      let U := ext (nativeShiftedQuotient s q r)
      let F := ext (planeMap (D.f1.eval (C y)))
      ((e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1)) ∧
      ord x M=e ∧ -i ≤ ord x b-e ∧ 0 ≤ m ∧ m ≤ 2*ord x Q ∧
      2*((m+1)/2)-2*i+4*c ≤ ord x k ∧
      -ord x U ≤ max 0 (2*m-ord x Q)+2*i ∧
      (V=0 ∨ e-i-m ≤ ord x V) ∧ (P=0 ∨ (m+1)/2+e-i ≤ ord x P) ∧
      (0 < m → V≠0 ∧ ord x V=e-i-m) ∧
      (rationalDerivative (a*V)=0 ∨ 0 ≤ ord x (rationalDerivative (a*V))) ∧
      (rationalDerivative (b*V)=0 ∨ 2*(e-i) ≤ ord x (rationalDerivative (b*V))) ∧
      (F=0 ∨ 3*(e-i) ≤ ord x F) := by
  obtain ⟨y,e,m,site,me,bh,m0,mθ,rest⟩ :=
    native_alpha_shifted_plane_geometry_credit s p0 bn p q r qn p2 q2 r2 cap primitive x
  have c0 : 0 ≤ alphaThreeCredit D x := by unfold alphaThreeCredit; split <;> decide
  exact ⟨y,e,m,site,me,bh,m0,by linarith only [mθ,c0],rest⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
