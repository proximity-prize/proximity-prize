import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralTPoleLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6650

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

private theorem off_square_contact (x : F) {p V : E}
    (p0 : 0≤ord x p) (pV : 0≤ord x (p^2*V)) :
    p=0 ∨ (max 0 (-ord x V)+1)/2≤ord x p := by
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

/-- Exterior and low original places, with the pole convention m=max(0,−ord V). -/
theorem alpha_plane_off_high_full (x : F) {p q r V M k U : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0) (Un : U≠0)
    (det : M^2*k=p^2+q*r) (quot : M^2*U=r+q*V^2)
    (e : ℤ) (me : ord x M=e)
    (p0 : 0≤ord x p) (q0 : 0≤ord x q) (r0 : 0≤ord x r)
    (pV : 0≤ord x (p^2*V)) (qV : 0≤ord x (q^2*V)) (rV : 0≤ord x (r^2*V)) :
    ∃ m : ℤ, 0≤m ∧ m≤2*ord x q ∧ 2*((m+1)/2)-2*e≤ord x k ∧
      -ord x U≤max 0 (2*m-ord x q)+2*e ∧
      -m≤ord x V ∧ (p=0 ∨ (m+1)/2≤ord x p) ∧
      (0 < m → V≠0 ∧ ord x V= -m) := by
  let m := max 0 (-ord x V)
  have pC : p=0 ∨ (m+1)/2≤ord x p := off_square_contact x p0 pV
  have qC : (m+1)/2≤ord x q := (off_square_contact x q0 qV).resolve_left qn
  have rC : r=0 ∨ (m+1)/2≤ord x r := off_square_contact x r0 rV
  have kC := determinant_even_budget x qn Mn kn det (2*((m+1)/2))
    (pC.imp_right (by omega)) (rC.imp_right (by omega))
  rw [me] at kC
  have uC := general_quotient_order x qn Mn Un quot (le_max_right _ _) (Or.inr r0)
  rw [me] at uC
  change min 0 (ord x q-2*m)-2*e≤ord x U at uC
  have m0 : 0≤m := le_max_left _ _
  have vLower : -m≤ord x V := by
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
    (p0 : 0≤ord x p) (q0 : 0≤ord x q) (r0 : 0≤ord x r)
    (pV : 0≤ord x (p^2*V)) (qV : 0≤ord x (q^2*V)) (rV : 0≤ord x (r^2*V)) :
    ∃ m : ℤ, 0≤m ∧ m≤2*ord x q ∧ 2*((m+1)/2)-2*e≤ord x k ∧
      -ord x U≤max 0 (2*m-ord x q)+2*e ∧
      (ord x q<m → V≠0 ∧ ord x V= -m ∧ (p=0 ∨ (m+1)/2≤ord x p)) := by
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
    (c : ℤ) (c0 : 0≤c)
    (p0 : p=0 ∨ 1+2*c≤ord x p) (q0 : 2*c≤ord x q) (r0 : r=0 ∨ 2+2*c≤ord x r)
    (mixed : V≠0 → ord x V≤0 →
      (p=0 ∨ 3+4*c≤2*ord x p+ord x V) ∧
      (1+4*c≤2*ord x q+ord x V) ∧ (r=0 ∨ 5+4*c≤2*ord x r+ord x V)) :
    ∃ m : ℤ, 0≤m ∧ m+4*c≤2*ord x q ∧ 2*((m+1)/2)+4*c≤ord x k ∧
      -ord x U≤max 0 (2*m-ord x q) ∧
      (V=0 ∨ 1-m≤ord x V) ∧ (p=0 ∨ (m+1)/2+1≤ord x p) ∧
      (0 < m → V≠0 ∧ ord x V=1-m) := by
  have θ0 : 0≤ord x q := by omega
  have r₂ : r=0 ∨ 2≤ord x r := r0.imp_right (by omega)
  by_cases fit : V=0 ∨ 1≤ord x V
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
  have m0 : 0≤m := by unfold m; omega
  have qc : (m+1)/2+2*c≤ord x q := by omega
  have pC : p=0 ∨ (m+1)/2+1+2*c≤ord x p := pb.imp_right (by omega)
  have rC : r=0 ∨ (m+1)/2+2+2*c≤ord x r := rb.imp_right (by omega)
  have kC := determinant_even_budget x qn Mn kn det (2*((m+1)/2)+2+4*c)
    (pC.imp_right (by omega)) (rC.imp_right (by omega))
  rw [me] at kC
  have uC := general_quotient_at_high_mismatch x qn vn Mn Un me r₂ quot
  rw [vo] at uC
  have u : min 0 (ord x q-2*m)≤ord x U := by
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
    (c : ℤ) (c0 : 0≤c)
    (p0 : p=0 ∨ 1+2*c≤ord x p) (q0 : 2*c≤ord x q) (r0 : r=0 ∨ 2+2*c≤ord x r)
    (mixed : V≠0 → ord x V≤0 →
      (p=0 ∨ 3+4*c≤2*ord x p+ord x V) ∧
      (1+4*c≤2*ord x q+ord x V) ∧ (r=0 ∨ 5+4*c≤2*ord x r+ord x V)) :
    ∃ m : ℤ, 0≤m ∧ m≤2*ord x q ∧ 2*((m+1)/2)+4*c≤ord x k ∧
      -ord x U≤max 0 (2*m-ord x q) ∧
      (ord x q<m → V≠0 ∧ ord x V=1-m ∧ (p=0 ∨ (m+1)/2+1≤ord x p)) := by
  obtain ⟨m,m0,mt,kC,uC,_,pC,vC⟩ :=
    alpha_plane_high_full x qn Mn kn Un det quot me c c0 p0 q0 r0 mixed
  refine ⟨m,m0,by omega,kC,uC,?_⟩
  intro deep
  have qn : 0≤ord x q := by omega
  obtain ⟨vn,vo⟩ := vC (lt_of_le_of_lt qn deep)
  exact ⟨vn,vo,pC⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
