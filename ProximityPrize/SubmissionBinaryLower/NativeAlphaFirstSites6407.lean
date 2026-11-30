import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstPayerNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstThree6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleNative6407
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
    (i : I) (hi : 2≤D.k i) (cap : D.k i≤3)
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
    (P=0 ∨ 1+2*c≤ord x P) ∧ 2*c≤ord x Q ∧ (R=0 ∨ 2+2*c≤ord x R) ∧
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
      (P=0 ∨ 1+2*c≤ord x₀ P) ∧ 2*c≤ord x₀ Q ∧ (R=0 ∨ 2+2*c≤ord x₀ R) ∧
      (V≠0 → (P=0 ∨ 3+4*c≤2*ord x₀ P+ord x₀ V) ∧
        1+4*c≤2*ord x₀ Q+ord x₀ V ∧ (R=0 ∨ 5+4*c≤2*ord x₀ R+ord x₀ V)) := by
    by_cases three : D.k i=3
    · simpa only [c,three,ite_true,mul_one,show (1:ℤ)+2=3 by decide,show (2:ℤ)+2=4 by decide,
        show (3:ℤ)+4=7 by decide,show (1:ℤ)+4=5 by decide,show (5:ℤ)+4=9 by decide] using
        native_three_shifted_wronskian_credit s i three primitive bn p q r qn p2 q2 r2
    have P1 : P=0 ∨ 1≤ord x₀ P := by
      have d := (native_high_shifted_wronskian_orders i hi p q r p2 q2 r2).1
      exact d.imp (by intro z; change planeMap (p+q*y)=0; rw [z,map_zero])
        (by intro z; change (1:ℤ)≤ord x₀ (planeMap (p+q*y)); rw [ord_algebraMap]; exact_mod_cast z)
    have R2 : R=0 ∨ 2≤ord x₀ R := by
      have d := native_high_shifted_r_order_two i hi bn p q r p2 q2 r2
      exact d.imp (by intro z; change planeMap (r+q*y^2)=0; rw [z,map_zero])
        (by intro z; change (2:ℤ)≤ord x₀ (planeMap (r+q*y^2)); rw [ord_algebraMap]; exact_mod_cast z)
    have Q0 : 0≤ord x₀ Q := by change 0≤ord x₀ (planeMap q); rw [ord_algebraMap]; positivity
    have rest (n : V≠0) :
        (P=0 ∨ 3≤2*ord x₀ P+ord x₀ V) ∧ 1≤2*ord x₀ Q+ord x₀ V ∧
          (R=0 ∨ 5≤2*ord x₀ R+ord x₀ V) :=
      native_high_shifted_three_wronskians s i hi cap bn p q r qn p2 q2 r2 n
    simpa only [c,three,ite_false,mul_zero,add_zero] using And.intro P1 (And.intro Q0 (And.intro R2 rest))
  obtain ⟨P0,Q0,R0,mx⟩ := shift
  have P0' : ext P=0 ∨ 1+2*c≤ord x (ext P) := by
    rw [ix]
    exact extended_order_at_least _ _ _ P0
  have Q0' : 2*c≤ord x (ext Q) := by rw [bOrd Q (nz _ qn)]; exact Q0
  have R0' : ext R=0 ∨ 2+2*c≤ord x (ext R) := by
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
