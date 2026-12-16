import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407HighThreeProfile B6407ExteriorHasse
open B6407TerminalResultant ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem nz (a : K[X]) (an : a≠0) : planeMap a≠0 :=
  fun z => an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem derivative_square_charge (x : K) (a b u : K[X]) (un : u≠0)
    (sq : u^2=(a*b).derivative) (n : ℕ)
    (h : 2*n≤ a.rootMultiplicity x+b.rootMultiplicity x) : n≤ u.rootMultiplicity x := by
  have an : a≠0 := fun z => pow_ne_zero 2 un (by rw [sq,z,zero_mul,derivative_zero])
  have bn : b≠0 := fun z => pow_ne_zero 2 un (by rw [sq,z,mul_zero,derivative_zero])
  have d : rationalDerivative (planeMap (a*b))=(planeMap u)^2 := by
    rw [rationalDerivative_algebraMap,←sq,map_pow]
  have e := rational_derivative_lower_of_bound x (nz _ (mul_ne_zero an bn))
    (d.symm ▸ pow_ne_zero _ (nz _ un)) (2*(n:ℤ)) (by rw [ord_algebraMap,rootMultiplicity_mul (mul_ne_zero an bn)]; omega)
  rw [d,ord_pow x (nz _ un),ord_algebraMap] at e
  omega

private theorem weighted_orders (x : K) {a b u v : E} (an : a≠0) (bn : b≠0)
    (n m nn mm : ℤ) (aN : n≤ ord x a) (bN : m≤ ord x b)
    (uN : u=0 ∨ nn≤ ord x u) (vN : v=0 ∨ mm≤ ord x v)
    (sum : a*u+b*v≠0) : min (n+nn) (m+mm)≤ ord x (a*u+b*v) := by
  have first : a*u=0 ∨ n+nn≤ ord x (a*u) := by
    by_cases z : u=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x an z]
    exact Or.inr (add_le_add aN (uN.resolve_left z))
  have second : b*v=0 ∨ m+mm≤ ord x (b*v) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x bn z]
    exact Or.inr (add_le_add bN (vN.resolve_left z))
  exact general_ord_add_lower x sum first second

/-- At a three-site the three native Wronskians acquire four extra
orders, both for a regular fit and in the translated product bounds. -/
theorem native_three_shifted_wronskian_credit {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (three : D.k i=3)
    (primitive : D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    let x := BinaryIRSProfile.domain i
    let y := C (D.y i)
    let V := planeValue S+planeMap y
    let P := planeMap (p+q*y)
    let Q := planeMap q
    let R := planeMap (r+q*y^2)
    (P=0 ∨ 3≤ ord x P) ∧ 2≤ ord x Q ∧ (R=0 ∨ 4≤ ord x R) ∧
      (V≠0 → (P=0 ∨ 7≤2*ord x P+ord x V) ∧
        5≤2*ord x Q+ord x V ∧ (R=0 ∨ 9≤2*ord x R+ord x V)) := by
  let x := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let δ := S.p.comp (X^2)
  let u := S.R+δ*y
  let V := planeValue S+planeMap y
  let P := p+q*y
  let R := r+q*y^2
  let c := D.f1.eval y
  have A : (D.gj 2).rootMultiplicity x=1 := (order_three_fibre i three primitive).2.2.2
  have B : 3≤(D.gj 1).rootMultiplicity x := by
    have h := (le_rootMultiplicity_iff bn).mpr (native_middle_contact (D:=D) i)
    rw [three] at h
    exact h
  have cc (cn : c≠0) : 5≤ c.rootMultiplicity x := by
    have h := (le_rootMultiplicity_iff cn).mpr (native_shifted_slope_contact i)
    rw [three] at h
    exact h
  have ps : P^2=(D.gj 2*c).derivative := (native_shifted_wronskians p q r y p2 q2 r2).1
  have rs : R^2=(D.gj 1*c).derivative := (native_shifted_wronskians p q r y p2 q2 r2).2
  have P0 : planeMap P=0 ∨ 3≤ ord x (planeMap P) := by
    by_cases pn : P=0
    · exact Or.inl (by rw [pn,map_zero])
    have cn : c≠0 := fun z => pow_ne_zero 2 pn (by rw [ps,z,mul_zero,derivative_zero])
    right
    rw [ord_algebraMap]
    exact_mod_cast derivative_square_charge x (D.gj 2) c P pn ps 3 (by have h := cc cn; omega)
  have R0 : planeMap R=0 ∨ 4≤ ord x (planeMap R) := by
    by_cases rn : R=0
    · exact Or.inl (by rw [rn,map_zero])
    have cn : c≠0 := fun z => pow_ne_zero 2 rn (by rw [rs,z,mul_zero,derivative_zero])
    right
    rw [ord_algebraMap]
    exact_mod_cast derivative_square_charge x (D.gj 1) c R rn rs 4 (by have h := cc cn; omega)
  have Q0 : 2≤ ord x (planeMap q) := by
    rw [ord_algebraMap]
    exact_mod_cast derivative_square_charge x (D.gj 2) (D.gj 1) q qn q2 2 (by omega)
  refine ⟨P0,Q0,R0,?_⟩
  intro Vn
  change V≠0 at Vn
  have dn : δ≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have eq : V=planeMap u/planeMap δ := by
    unfold V u
    change planeMap S.R/planeMap δ+planeMap y=_
    rw [map_add,map_mul,add_div]
    field_simp [nz _ dn] <;> ring
  have un : u≠0 := fun z => Vn (by rw [eq,z,map_zero,zero_div])
  have jets : (X-C x)^8∣y-C (D.y i) := by
    unfold y
    rw [sub_self]
    exact dvd_zero _
  obtain ⟨dc,db,da⟩ := native_derivative_contacts_of_flat_lift S i (by omega) y derivative_C jets
  have Pmix : planeMap P=0 ∨ 7≤2*ord x (planeMap P)+ord x V := by
    by_cases pn : P=0
    · exact Or.inl (by rw [pn,map_zero])
    have cn : c≠0 := fun z => pow_ne_zero 2 pn (by rw [ps,z,mul_zero,derivative_zero])
    have h := mixed_wronskian_contact x (D.gj 2) c u δ P (2*D.k i-4) (2*D.k i)
      un dn pn ps da dc
    rw [←eq,three] at h
    right
    rw [ord_algebraMap]
    apply le_trans _ h
    have b := cc cn
    apply le_min <;> omega
  have Rmix : planeMap R=0 ∨ 9≤2*ord x (planeMap R)+ord x V := by
    by_cases rn : R=0
    · exact Or.inl (by rw [rn,map_zero])
    have cn : c≠0 := fun z => pow_ne_zero 2 rn (by rw [rs,z,mul_zero,derivative_zero])
    have h := mixed_wronskian_contact x (D.gj 1) c u δ R (2*D.k i-2) (2*D.k i)
      un dn rn rs db dc
    rw [←eq,three] at h
    right
    rw [ord_algebraMap]
    apply le_trans _ h
    have b := cc cn
    apply le_min <;> omega
  have Qmix : 5≤2*ord x (planeMap q)+ord x V := by
    let a := planeMap (D.gj 2)
    let b := planeMap (D.gj 1)
    let ad := rationalDerivative (a*V)
    let bd := rationalDerivative (b*V)
    have qP : (planeMap q)^2*V=a*bd+b*ad := native_square_plane_q_product S q q2 (D.y i)
    have qN := mul_ne_zero (pow_ne_zero 2 (nz _ qn)) Vn
    have a1 : 1≤ ord x a := by dsimp only [a]; rw [ord_algebraMap,A]; exact le_rfl
    have b3 : 3≤ ord x b := by dsimp only [b]; rw [ord_algebraMap]; exact_mod_cast B
    obtain ⟨u,v⟩ := native_high_shifted_contacts S i (by omega)
    rw [three] at u v
    have h := weighted_orders x (nz _ D.g2_ne_zero) (nz _ bn) 1 3 4 2 a1 b3 v u (qP ▸ qN)
    rw [←qP,ord_mul x (pow_ne_zero 2 (nz _ qn)) Vn,ord_pow x (nz _ qn)] at h
    exact h
  exact ⟨Pmix,Qmix,Rmix⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
