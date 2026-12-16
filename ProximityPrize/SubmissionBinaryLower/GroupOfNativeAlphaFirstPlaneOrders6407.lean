import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayerNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstThree6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralPolarMassLocal6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407

-- Source unit NativeAlphaFirstSites6407.lean
section UnitOfNativeAlphaFirstSites6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 6900

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

theorem NativeAlphaData.shifted_odd_plane_equations {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T) (qn : q≠0) (y : K) :
    let a := planeMap (D.gj 2)
    let b := planeMap (D.gj 1)
    let v := planeValue s+planeMap (C y)
    let Q := planeMap q
    let py := planeMap (p+q*C y)
    let v₀ := py/Q
    let g := planeMap (C A.gamma)
    Q*v+py=planeMap Ndom*a*(g*R)^2 ∧
      rationalOdd (b*v)=rationalOdd (b*v₀)+g*planeMap Ndom*R/planeMap A.G*A.P ∧
      rationalOdd (a*v)=rationalOdd (a*v₀)+g*a*R/(A.layer.next*planeMap A.G)*A.Q := by
  dsimp only
  let a := planeMap (D.gj 2)
  let b := planeMap (D.gj 1)
  let Q := planeMap q
  let p₀ := planeMap p
  let yy := planeMap (C y)
  let v := planeValue s
  let g := planeMap (C A.gamma)
  let py := planeMap (p+q*C y)
  have Qn : Q≠0 := nz _ qn
  have pye : py=p₀+Q*yy := by simp only [py,p₀,Q,yy,map_add,map_mul]
  have vo : py/Q=p₀/Q+yy := by
    rw [pye,add_div,mul_comm Q, mul_div_cancel_right₀ _ Qn]
  have line : Q*v+p₀=planeMap Ndom*a*(g*R)^2 := by
    have f : v=p₀/Q+g^2*planeMap Ndom*a*R^2/Q := A.line
    rw [←add_div,eq_div_iff Qn] at f
    linear_combination f+(p₀)*CharTwo.two_eq_zero (R:=E)
  have line' : Q*(v+yy)+py=planeMap Ndom*a*(g*R)^2 := by
    rw [pye,(translated_sums Q p₀ 0 v yy).1]
    exact line
  obtain ⟨e₁,e₂⟩ := A.plane_equations qn
  change rationalOdd (b*v)=rationalOdd (b*(p₀/Q))+g*planeMap Ndom*R/planeMap A.G*A.P at e₁
  change rationalOdd (a*v)=rationalOdd (a*(p₀/Q))+g*a*R/(A.layer.next*planeMap A.G)*A.Q at e₂
  refine ⟨line',?_,?_⟩
  · change rationalOdd (b*(v+yy))=rationalOdd (b*(py/Q))+_
    rw [vo,mul_add,mul_add,odd_add,odd_add,e₁]
    ring
  · change rationalOdd (a*(v+yy))=rationalOdd (a*(py/Q))+_
    rw [vo,mul_add,mul_add,odd_add,odd_add,e₂]
    ring

theorem alpha_high_contact_extension {D : KerD45Data} (s : KerD45Syzygy D)
    (i : I) (hi : 2≤ D.k i) (cap : D.k i≤3)
    (primitive : D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (x : L) (ix : x=jK (BinaryIRSProfile.domain i)) :
    let y := C (D.y i)
    let V := ext (planeValue s+planeMap y)
    let P := ext (planeMap (p+q*y))
    let Q := ext (planeMap q)
    let R := ext (planeMap (r+q*y^2))
    let c : ℤ := if D.k i=3 then 1 else 0
    (P=0 ∨ 1+2*c≤ ord x P) ∧ 2*c≤ ord x Q ∧ (R=0 ∨ 2+2*c≤ ord x R) ∧
      (V≠0 → ord x V≤0 → (P=0 ∨ 3+4*c≤2*ord x P+ord x V) ∧
        1+4*c≤2*ord x Q+ord x V ∧ (R=0 ∨ 5+4*c≤2*ord x R+ord x V)) := by
  let x₀ := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let V := planeValue s+planeMap y
  let P := planeMap (p+q*y)
  let Q := planeMap q
  let R := planeMap (r+q*y^2)
  let c : ℤ := if D.k i=3 then 1 else 0
  have bOrd (u : E) (un : u≠0) : ord x (ext u)=ord x₀ u := by rw [ix,ord_extend jK x₀ u un]
  have shift :
      (P=0 ∨ 1+2*c≤ ord x₀ P) ∧ 2*c≤ ord x₀ Q ∧ (R=0 ∨ 2+2*c≤ ord x₀ R) ∧
      (V≠0 → (P=0 ∨ 3+4*c≤2*ord x₀ P+ord x₀ V) ∧
        1+4*c≤2*ord x₀ Q+ord x₀ V ∧ (R=0 ∨ 5+4*c≤2*ord x₀ R+ord x₀ V)) := by
    by_cases three : D.k i=3
    · simpa only [c,three,ite_true,mul_one,show (1:ℤ)+2=3 by decide,show (2:ℤ)+2=4 by decide,
        show (3:ℤ)+4=7 by decide,show (1:ℤ)+4=5 by decide,show (5:ℤ)+4=9 by decide] using
        native_three_shifted_wronskian_credit s i three primitive bn p q r qn p2 q2 r2
    have P1 : P=0 ∨ 1≤ ord x₀ P := by
      have d := (native_high_shifted_wronskian_orders i hi p q r p2 q2 r2).1
      exact d.imp (by intro z; change planeMap (p+q*y)=0; rw [z,map_zero])
        (by intro z; change (1:ℤ)≤ ord x₀ (planeMap (p+q*y)); rw [ord_algebraMap]; exact_mod_cast z)
    have R2 : R=0 ∨ 2≤ ord x₀ R := by
      have d := native_high_shifted_r_order_two i hi bn p q r p2 q2 r2
      exact d.imp (by intro z; change planeMap (r+q*y^2)=0; rw [z,map_zero])
        (by intro z; change (2:ℤ)≤ ord x₀ (planeMap (r+q*y^2)); rw [ord_algebraMap]; exact_mod_cast z)
    have Q0 : 0≤ ord x₀ Q := by change 0≤ ord x₀ (planeMap q); rw [ord_algebraMap]; positivity
    have rest (n : V≠0) :
        (P=0 ∨ 3≤2*ord x₀ P+ord x₀ V) ∧ 1≤2*ord x₀ Q+ord x₀ V ∧
          (R=0 ∨ 5≤2*ord x₀ R+ord x₀ V) :=
      native_high_shifted_three_wronskians s i hi cap bn p q r qn p2 q2 r2 n
    simpa only [c,three,ite_false,mul_zero,add_zero] using And.intro P1 (And.intro Q0 (And.intro R2 rest))
  obtain ⟨P0,Q0,R0,mx⟩ := shift
  have P0' : ext P=0 ∨ 1+2*c≤ ord x (ext P) := by
    rw [ix]
    exact extended_order_at_least _ _ _ P0
  have Q0' : 2*c≤ ord x (ext Q) := by rw [bOrd Q (nz _ qn)]; exact Q0
  have R0' : ext R=0 ∨ 2+2*c≤ ord x (ext R) := by
    rw [ix]
    exact extended_order_at_least _ _ _ R0
  refine ⟨P0',Q0',R0',?_⟩
  intro vn _
  change ext V≠0 at vn
  have vn₀ : V≠0 := fun e => vn (by rw [e,map_zero])
  change (ext P=0 ∨ 3+4*c≤2*ord x (ext P)+ord x (ext V)) ∧
    1+4*c≤2*ord x (ext Q)+ord x (ext V) ∧
    (ext R=0 ∨ 5+4*c≤2*ord x (ext R)+ord x (ext V))
  obtain ⟨mp,mq,mr⟩ := mx vn₀
  refine ⟨?_,?_,?_⟩
  · by_cases pn : P=0
    · exact Or.inl (by rw [pn,map_zero])
    exact Or.inr (by rw [bOrd P pn,bOrd V vn₀]; exact mp.resolve_left pn)
  · rw [bOrd Q (nz _ qn),bOrd V vn₀]
    exact mq
  · by_cases rn : R=0
    · exact Or.inl (by rw [rn,map_zero])
    exact Or.inr (by rw [bOrd R rn,bOrd V vn₀]; exact mr.resolve_left rn)

noncomputable def alphaThreeSites (D : KerD45Data) : Finset L :=
  ((Finset.univ : Finset I).filter fun i => D.k i=3).map
    ⟨fun i => jK (BinaryIRSProfile.domain i),fun _ _ h => BinaryIRSProfile.domain.injective ((jK).injective h)⟩

noncomputable def alphaThreeCredit (D : KerD45Data) (x : L) : ℤ :=
  if x∈alphaThreeSites D then 1 else 0

theorem alphaThreeCredit_at (D : KerD45Data) (i : I) (x : L) (ix : x=jK (BinaryIRSProfile.domain i)) :
    alphaThreeCredit D x=(if D.k i=3 then 1 else 0) := by
  unfold alphaThreeCredit
  have h : x∈alphaThreeSites D ↔ D.k i=3 := by
    constructor
    · intro h
      obtain ⟨k,hk,e⟩ := Finset.mem_map.mp h
      change jK (BinaryIRSProfile.domain k)=x at e
      have ki := BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
      exact ki ▸ (Finset.mem_filter.mp hk).2
    · intro h
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ix.symm⟩
  by_cases z : x∈alphaThreeSites D
  · rw [if_pos z,if_pos (h.mp z)]
  · rw [if_neg z,if_neg (fun e => z (h.mpr e))]

theorem alphaThreeCredit_exterior (D : KerD45Data) (x : L)
    (away : ¬∃ i : I, x=jK (BinaryIRSProfile.domain i)) : alphaThreeCredit D x=0 := by
  unfold alphaThreeCredit
  apply if_neg
  intro h
  obtain ⟨i,_,e⟩ := Finset.mem_map.mp h
  exact away ⟨i,e.symm⟩

theorem alphaThreeSites_card (D : KerD45Data) (cap : ∀ i,D.k i≤3) :
    (alphaThreeSites D).card=D.n3 := by
  unfold alphaThreeSites KerD45Data.n3
  rw [Finset.card_map]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have h := cap i
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaFirstSites6407

-- Source unit NativeAlphaFirstPlaneOrders6407.lean
section UnitOfNativeAlphaFirstPlaneOrders6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6650

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

private theorem off_square_contact (x : F) {p V : E}
    (p0 : 0≤ ord x p) (pV : 0≤ ord x (p^2*V)) :
    p=0 ∨ (max 0 (-ord x V)+1)/2≤ ord x p := by
  by_cases z : p=0
  · exact Or.inl z
  by_cases v : ord x V<0
  · have vn : V≠0 := fun z => by rw [z,general_ord_zero] at v; omega
    rw [ord_mul x (pow_ne_zero _ z) vn,ord_pow x z] at pV
    rw [max_eq_right (by omega)]
    exact Or.inr (by omega)
  · rw [max_eq_left (by omega)]
    exact Or.inr (by omega)

private theorem determinant_even_budget (x : F) {p q r M k : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0)
    (det : M^2*k=p^2+q*r) (s : ℤ)
    (pB : p=0 ∨ s≤2*ord x p) (rB : r=0 ∨ s≤ ord x q+ord x r) :
    s-2*ord x M≤ ord x k := by
  have pb : p^2=0 ∨ s≤ ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    rw [ord_pow x z]
    exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
  have qb : q*r=0 ∨ s≤ ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (rB.resolve_left z)
  have m := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pb qb
  rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn] at m
  omega

/-- Exterior and low original places, with the pole convention m=max(0,−ord V). -/
theorem alpha_plane_off_high_full (x : F) {p q r V M k U : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0) (Un : U≠0)
    (det : M^2*k=p^2+q*r) (quot : M^2*U=r+q*V^2)
    (e : ℤ) (me : ord x M=e)
    (p0 : 0≤ ord x p) (q0 : 0≤ ord x q) (r0 : 0≤ ord x r)
    (pV : 0≤ ord x (p^2*V)) (qV : 0≤ ord x (q^2*V)) (rV : 0≤ ord x (r^2*V)) :
    ∃ m : ℤ, 0≤ m ∧ m≤2*ord x q ∧ 2*((m+1)/2)-2*e≤ ord x k ∧
      -ord x U≤ max 0 (2*m-ord x q)+2*e ∧
      -m≤ ord x V ∧ (p=0 ∨ (m+1)/2≤ ord x p) ∧
      (0 < m → V≠0 ∧ ord x V= -m) := by
  let m := max 0 (-ord x V)
  have pC : p=0 ∨ (m+1)/2≤ ord x p := off_square_contact x p0 pV
  have qC : (m+1)/2≤ ord x q := (off_square_contact x q0 qV).resolve_left qn
  have rC : r=0 ∨ (m+1)/2≤ ord x r := off_square_contact x r0 rV
  have kC := determinant_even_budget x qn Mn kn det (2*((m+1)/2))
    (pC.imp_right (by omega)) (rC.imp_right (by omega))
  rw [me] at kC
  have uC := general_quotient_order x qn Mn Un quot (le_max_right _ _) (Or.inr r0)
  rw [me] at uC
  change min 0 (ord x q-2*m)-2*e≤ ord x U at uC
  have m0 : 0≤ m := le_max_left _ _
  have vLower : -m≤ ord x V := by
    have h := le_max_right (0:ℤ) (-ord x V)
    omega
  refine ⟨m,m0,by omega,kC,?_,vLower,pC,?_⟩
  · rcases le_total 0 (ord x q-2*m) with z|z
    · rw [min_eq_left z] at uC
      rw [max_eq_left (by omega)]
      omega
    · rw [min_eq_right z] at uC
      rw [max_eq_right (by omega)]
      omega
  · intro mp
    have vo : ord x V= -m := by
      unfold m at mp ⊢
      have vn : ord x V<0 := by
        by_contra! h
        rw [max_eq_left (by omega)] at mp
        omega
      rw [max_eq_right (by omega),neg_neg]
    have vn : V≠0 := fun z => by rw [z,general_ord_zero] at vo; omega
    exact ⟨vn,vo⟩

theorem alpha_plane_off_high (x : F) {p q r V M k U : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0) (Un : U≠0)
    (det : M^2*k=p^2+q*r) (quot : M^2*U=r+q*V^2)
    (e : ℤ) (me : ord x M=e)
    (p0 : 0≤ ord x p) (q0 : 0≤ ord x q) (r0 : 0≤ ord x r)
    (pV : 0≤ ord x (p^2*V)) (qV : 0≤ ord x (q^2*V)) (rV : 0≤ ord x (r^2*V)) :
    ∃ m : ℤ, 0≤ m ∧ m≤2*ord x q ∧ 2*((m+1)/2)-2*e≤ ord x k ∧
      -ord x U≤ max 0 (2*m-ord x q)+2*e ∧
      (ord x q< m → V≠0 ∧ ord x V= -m ∧ (p=0 ∨ (m+1)/2≤ ord x p)) := by
  obtain ⟨m,m0,mt,kC,uC,_,pC,vC⟩ :=
    alpha_plane_off_high_full x qn Mn kn Un det quot e me p0 q0 r0 pV qV rV
  refine ⟨m,m0,by omega,kC,uC,?_⟩
  intro deep
  obtain ⟨vn,vo⟩ := vC (lt_of_le_of_lt q0 deep)
  exact ⟨vn,vo,pC⟩

/-- At a high site the effective pole is one larger than the translated
pole order. The actual three-site Wronskians pay four extra orders of k. -/
theorem alpha_plane_high_full (x : F) {p q r V M k U : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0) (Un : U≠0)
    (det : M^2*k=p^2+q*r) (quot : M^2*U=r+q*V^2) (me : ord x M=1)
    (c : ℤ) (c0 : 0≤ c)
    (p0 : p=0 ∨ 1+2*c≤ ord x p) (q0 : 2*c≤ ord x q) (r0 : r=0 ∨ 2+2*c≤ ord x r)
    (mixed : V≠0 → ord x V≤0 →
      (p=0 ∨ 3+4*c≤2*ord x p+ord x V) ∧
      (1+4*c≤2*ord x q+ord x V) ∧ (r=0 ∨ 5+4*c≤2*ord x r+ord x V)) :
    ∃ m : ℤ, 0≤ m ∧ m+4*c≤2*ord x q ∧ 2*((m+1)/2)+4*c≤ ord x k ∧
      -ord x U≤ max 0 (2*m-ord x q) ∧
      (V=0 ∨ 1-m≤ ord x V) ∧ (p=0 ∨ (m+1)/2+1≤ ord x p) ∧
      (0 < m → V≠0 ∧ ord x V=1-m) := by
  have θ0 : 0≤ ord x q := by omega
  have r₂ : r=0 ∨ 2≤ ord x r := r0.imp_right (by omega)
  by_cases fit : V=0 ∨ 1≤ ord x V
  · have uC := general_quotient_at_high_fit x qn Mn Un me θ0 r₂ fit quot
    have kC := determinant_even_budget x qn Mn kn det (2+4*c) (p0.imp_right (by omega))
      (r0.imp_right (by omega))
    rw [me] at kC
    exact ⟨0,by omega,by omega,by omega,by
      have z := le_max_left (0:ℤ) (2*0-ord x q)
      omega,by simpa only [sub_zero] using fit,p0.imp_right (by omega),fun h => (lt_irrefl _ h).elim⟩
  have vn : V≠0 := fun z => fit (Or.inl z)
  have v0 : ord x V≤0 := by by_contra! h; exact fit (Or.inr (by omega))
  obtain ⟨pb,qb,rb⟩ := mixed vn v0
  let m := 1-ord x V
  have vo : ord x V=1-m := by unfold m; omega
  rw [vo] at pb qb rb
  have m0 : 0≤ m := by unfold m; omega
  have qc : (m+1)/2+2*c≤ ord x q := by omega
  have pC : p=0 ∨ (m+1)/2+1+2*c≤ ord x p := pb.imp_right (by omega)
  have rC : r=0 ∨ (m+1)/2+2+2*c≤ ord x r := rb.imp_right (by omega)
  have kC := determinant_even_budget x qn Mn kn det (2*((m+1)/2)+2+4*c)
    (pC.imp_right (by omega)) (rC.imp_right (by omega))
  rw [me] at kC
  have uC := general_quotient_at_high_mismatch x qn vn Mn Un me r₂ quot
  rw [vo] at uC
  have u : min 0 (ord x q-2*m)≤ ord x U := by
    simpa only [show ord x q+2*(1-m)-2=ord x q-2*m by ring] using uC
  refine ⟨m,m0,by omega,by omega,?_,Or.inr vo.ge,pC.imp_right (by omega),fun _ => ⟨vn,vo⟩⟩
  rcases le_total 0 (ord x q-2*m) with z|z
  · rw [min_eq_left z] at u
    rw [max_eq_left (by omega)]
    omega
  · rw [min_eq_right z] at u
    rw [max_eq_right (by omega)]
    omega

theorem alpha_plane_high (x : F) {p q r V M k U : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0) (Un : U≠0)
    (det : M^2*k=p^2+q*r) (quot : M^2*U=r+q*V^2) (me : ord x M=1)
    (c : ℤ) (c0 : 0≤ c)
    (p0 : p=0 ∨ 1+2*c≤ ord x p) (q0 : 2*c≤ ord x q) (r0 : r=0 ∨ 2+2*c≤ ord x r)
    (mixed : V≠0 → ord x V≤0 →
      (p=0 ∨ 3+4*c≤2*ord x p+ord x V) ∧
      (1+4*c≤2*ord x q+ord x V) ∧ (r=0 ∨ 5+4*c≤2*ord x r+ord x V)) :
    ∃ m : ℤ, 0≤ m ∧ m≤2*ord x q ∧ 2*((m+1)/2)+4*c≤ ord x k ∧
      -ord x U≤ max 0 (2*m-ord x q) ∧
      (ord x q< m → V≠0 ∧ ord x V=1-m ∧ (p=0 ∨ (m+1)/2+1≤ ord x p)) := by
  obtain ⟨m,m0,mt,kC,uC,_,pC,vC⟩ :=
    alpha_plane_high_full x qn Mn kn Un det quot me c c0 p0 q0 r0 mixed
  refine ⟨m,m0,by omega,kC,uC,?_⟩
  intro deep
  have qn : 0≤ ord x q := by omega
  obtain ⟨vn,vo⟩ := vC (lt_of_le_of_lt qn deep)
  exact ⟨vn,vo,pC⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaFirstPlaneOrders6407
