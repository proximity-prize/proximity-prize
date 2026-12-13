import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstSites6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSFinite6407
import ProximityPrize.SubmissionBinaryLower.OrderOneProfile6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalOrderOne6407

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private theorem extended_ne6430 (p : K[X]) (pn : p≠0) : ext (planeMap p)≠0 :=
  (_root_.map_ne_zero ext).mpr (fun z =>
    pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)))

theorem one_allowance6430 (D : KerD45Data) (x : L) :
    0 ≤ orderOneCredit D x ∧ orderOneCredit D x ≤ squarePolarAllowance D x := by
  unfold orderOneCredit squarePolarAllowance
  split
  · rename_i hx
    obtain ⟨j,hj,ix⟩ := Finset.mem_map.mp hx
    have one := (Finset.mem_filter.mp hj).2
    have mem : x ∈ squarePolarLowNodes D :=
      Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix⟩
    rw [if_pos mem]; decide
  · split <;> decide

/-- A shift by a constant preserves the pole and its exact order. -/
private theorem change_shift6430 (v : E) (x : L) (y z : K) (m : ℤ) (pos : 0 < m)
    (vn : ext (v+planeMap (C y)) ≠ 0) (vo : ord x (ext (v+planeMap (C y))) = -m) :
    ext (v+planeMap (C z)) ≠ 0 ∧ ord x (ext (v+planeMap (C z))) = -m := by
  have eq : ext (v+planeMap (C z)) = ext (v+planeMap (C y))+ext (planeMap (C (z-y))) := by
    rw [map_sub,map_sub,map_sub,map_add,map_add]; ring
  rw [eq]
  by_cases h : ext (planeMap (C (z-y)))=0
  · rw [h,add_zero]; exact ⟨vn,vo⟩
  obtain ⟨n,o⟩ := ord_add_of_lt x vn h (by rw [vo,extended_constant_order]; omega)
  exact ⟨n,o.trans vo⟩

/-- Differentiating a multiple of the square leaves a root even for the zero multiple. -/
private theorem double_shift6430 (x : L) (u : K) (ix : x=jK u) (a c w : K[X])
    (hc : (X-C u)^2 ∣ c) (hw : w^2=(a*c).derivative) :
    ext (planeMap w)=0 ∨ 1 ≤ ord x (ext (planeMap w)) := by
  obtain ⟨d,hd⟩ := hc
  have vanish : w.eval u=0 := by
    have he := congrArg (Polynomial.eval u) hw
    rw [hd,eval_pow,show a*((X-C u)^2*d)=(X-C u)^2*(a*d) by ring,
      derivative_mul,derivative_pow] at he
    simpa using he
  by_cases wz : w=0
  · left; rw [wz,map_zero,map_zero]
  right
  rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
  have hv : 0 < w.rootMultiplicity u := (rootMultiplicity_pos wz).mpr vanish
  omega

-- Use the determinant budget of NativeAlphaFirstPlaneOrders6407 at an arbitrary integer.
private theorem determinant_budget6430 (x : L) {p q r M k : FractionRing L[X]}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0)
    (det : M^2*k=p^2+q*r) (s : ℤ)
    (pB : p=0 ∨ s≤2*ord x p) (rB : r=0 ∨ s≤ord x q+ord x r) :
    s-2*ord x M≤ord x k := by
  have pb : p^2=0 ∨ s≤ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    rw [ord_pow x z]
    exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
  have qb : q*r=0 ∨ s≤ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (rB.resolve_left z)
  have m := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pb qb
  rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn] at m
  omega

/-- At a one-site with regular leading coefficient the determinant pays one more than
the pole order. The shift used in the pole witness need not be the node value. -/
theorem one_determinant6430 {D : KerD45Data} (s : KerD45Syzygy D)
    (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (x : L) (y : K) (e m : ℤ)
    (me : ord x (ext (planeMap Ndom))=e) (m0 : 0≤m)
    (mq : m ≤ 2*ord x (ext (planeMap q)))
    (positive : 0 < m → ext (planeValue s+planeMap (C y))≠0 ∧
      ord x (ext (planeValue s+planeMap (C y)))=e-squarePolarAllowance D x-m)
    (b : orderOneCredit D x=1) (a : ord x (ext (planeMap (D.gj 2)))=0) :
    m+1 ≤ ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x+
      2*squarePolarAllowance D x := by
  have mem : x ∈ orderOneSites D := by
    by_contra h
    rw [orderOneCredit,if_neg h] at b; omega
  obtain ⟨j,hj,hx⟩ := Finset.mem_map.mp mem
  have ix : x=jK (BinaryIRSProfile.domain j) := hx.symm
  have one : D.k j=1 := (Finset.mem_filter.mp hj).2
  have ic : squarePolarAllowance D x=1 := if_pos
    (Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩)
  have cc : alphaThreeCredit D x=0 := (alphaThreeCredit_at D j x ix).trans (if_neg (by omega))
  have loc : ord x (ext (planeMap Ndom))=1 := square_polar_order_locator x ⟨j,ix⟩
  have mn : ext (planeMap Ndom)≠0 := extended_ne6430 _ (fun h => by
    have hd := locator_degree
    rw [h,natDegree_zero] at hd; omega)
  have kn := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
  let z := C (D.y j)
  let P := ext (planeMap (p+q*z))
  let J := ext (planeMap (r+q*z^2))
  have both : (P=0 ∨ m+1≤2*ord x P) ∧
      (J=0 ∨ m+1≤ord x (ext (planeMap q))+ord x J) := by
    by_cases hm : 0<m
    · obtain ⟨vn,vo⟩ := positive hm
      have ee : e=1 := me.symm.trans loc
      rw [ee,ic,sub_self,zero_sub] at vo
      obtain ⟨vn',vo'⟩ := change_shift6430 (planeValue s) x y (D.y j) m hm vn vo
      obtain ⟨hp,hr⟩ := native_order_one_mixed_extension s j one p q r p2 q2 r2 x ix vn'
      rw [vo'] at hp hr
      dsimp only [P,J,z]
      exact ⟨hp.imp_right (by omega),hr.imp_right (by omega)⟩
    · have reg : (D.gj 2).eval (BinaryIRSProfile.domain j)≠0 := by
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at a
        intro h
        have hj' : 0 < (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) :=
          (rootMultiplicity_pos D.g2_ne_zero).mpr h
        omega
      have dbl := B6407OrderOneProfile.order_one_double_of_fourth_normal_form s j one reg R T norm
      obtain ⟨pp,rr⟩ := native_shifted_wronskians p q r z p2 q2 r2
      have hp := double_shift6430 x _ ix _ _ _ dbl pp
      have hr := double_shift6430 x _ ix _ _ _ dbl rr
      dsimp only [P,J]
      exact ⟨hp.imp_right (by omega),hr.imp_right (by omega)⟩
  have bound := determinant_budget6430 x (extended_ne6430 _ qn) mn kn
    (native_terminal_shifted_determinant p q r z) (m+1) both.1 both.2
  rw [cc,ic]
  omega

/-- A one-site at the lowest determinant order forces the shifted plane to fit.
The polar equation then rules out a pole of R at a simple leading root. -/
theorem one_regular39 {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}
    (A : NativeAlphaData s p q R T) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (x : L) (b : orderOneCredit D x=1)
    (a : ord x (ext (planeMap (D.gj 2)))=1)
    (k : ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x= -2) :
    0 ≤ ord x (ext R) := by
  have mem : x ∈ orderOneSites D := by
    by_contra h
    rw [orderOneCredit,if_neg h] at b; omega
  obtain ⟨j,hj,hx⟩ := Finset.mem_map.mp mem
  have ix : x=jK (BinaryIRSProfile.domain j) := hx.symm
  have one : D.k j=1 := (Finset.mem_filter.mp hj).2
  have cc : alphaThreeCredit D x=0 := (alphaThreeCredit_at D j x ix).trans (if_neg (by omega))
  have loc : ord x (ext (planeMap Ndom))=1 := square_polar_order_locator x ⟨j,ix⟩
  have mn : ext (planeMap Ndom)≠0 := extended_ne6430 _ (fun h => by
    have hd := locator_degree
    rw [h,natDegree_zero] at hd; omega)
  have kn := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
  let z := C (D.y j)
  let P := ext (planeMap (p+q*z))
  let V := ext (planeValue s+planeMap z)
  let Q := ext (planeMap q)
  have q0 : 0 ≤ ord x Q := by unfold Q; rw [extended_polynomial_order]; positivity
  have qn' := extended_ne6430 _ qn
  have fit : Q*V=0 ∨ 1≤ord x (Q*V) := by
    by_cases zero : V=0
    · left; rw [zero,mul_zero]
    right
    rw [ord_mul x qn' zero]
    change 1 ≤ ord x Q + ord x V
    by_contra! low
    obtain ⟨hp,hr⟩ := native_order_one_mixed_extension s j one p q r p2 q2 r2 x ix zero
    change P=0 ∨ 1 ≤ 2*ord x P + ord x V at hp
    change _ = 0 ∨ 1 ≤ 2*ord x (ext (planeMap (r+q*z^2))) + ord x V at hr
    have h := determinant_budget6430 x qn' mn kn (native_terminal_shifted_determinant p q r z)
      1 (hp.imp_right (by intro w; change 1≤2*ord x P; omega))
      (hr.imp_right (by intro w; change 1≤ord x Q + ord x (ext (planeMap (r+q*z^2))); omega))
    clear * - h k cc loc
    omega
  have ph : P=0 ∨ 1≤ord x P := by
    by_cases zero : p+q*z=0
    · left; unfold P; rw [zero,map_zero,map_zero]
    right
    have va : (D.gj 2).eval (BinaryIRSProfile.domain j)=0 := by
      rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at a
      exact (rootMultiplicity_pos D.g2_ne_zero).mp (by omega)
    have vc : (D.f1.eval z).eval (BinaryIRSProfile.domain j)=0 := by
      have dv : (X-C (BinaryIRSProfile.domain j))^(2*D.k j-1) ∣ D.f1.eval z := native_shifted_slope_contact j
      rw [one,show 2*(1:ℕ)-1=1 by decide,pow_one] at dv
      exact dvd_iff_isRoot.mp dv
    have vanish : (p+q*z).eval (BinaryIRSProfile.domain j)=0 := by
      have h := congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
        (native_shifted_wronskians p q r z p2 q2 r2).1
      rw [eval_pow,derivative_mul] at h
      simpa [eval_add,eval_mul,va,vc] using h
    have h := (rootMultiplicity_pos zero).mpr vanish
    unfold P
    rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
    omega
  let γ := ext (planeMap (C A.gamma))
  have gn : γ≠0 := extended_ne6430 _ (C_ne_zero.mpr A.gamma_ne)
  have go : ord x γ=0 := extended_constant_order x _
  have rn := (_root_.map_ne_zero ext).mpr Rn
  have an := extended_ne6430 _ D.g2_ne_zero
  have eq : Q*V+P=ext (planeMap Ndom)*ext (planeMap (D.gj 2))*(γ*ext R)^2 := by
    simpa only [Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext (A.shifted_odd_plane_equations qn (D.y j)).1
  have w := general_ord_add_lower x (eq.symm ▸ mul_ne_zero (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn))) fit ph
  rw [eq,ord_mul x (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn)),ord_mul x mn an,
    ord_pow x (mul_ne_zero gn rn),ord_mul x gn rn] at w
  clear * - w a go loc
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
