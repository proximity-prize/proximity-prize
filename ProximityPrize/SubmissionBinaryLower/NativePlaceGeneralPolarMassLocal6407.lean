import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

theorem general_determinant_order_off_high (x : F) {p q r v M k : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0) (det : M^2*k=p^2+q*r)
    (p0 : 0≤ord x p) (q0 : 0≤ord x q) (r0 : 0≤ord x r)
    (p2v : 0≤ord x (p^2*v)) (q2v : 0≤ord x (q^2*v)) (r2v : 0≤ord x (r^2*v)) :
    max 0 (-ord x v)-2*ord x M≤ord x k := by
  let m := max 0 (-ord x v)
  have p2 : p^2=0 ∨ m≤ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    by_cases pole : 0>ord x v
    · have vn : v≠0 := fun e => by rw [e,general_ord_zero] at pole; omega
      rw [ord_mul x (pow_ne_zero _ z) vn] at p2v
      refine Or.inr ?_
      unfold m
      rw [max_eq_right (by omega)]
      omega
    · right
      unfold m
      rw [max_eq_left (by omega),ord_pow x z]
      simp only [Nat.cast_ofNat]
      omega
  have qr : q*r=0 ∨ m≤ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    by_cases pole : 0>ord x v
    · have vn : v≠0 := fun e => by rw [e,general_ord_zero] at pole; omega
      rw [ord_mul x (pow_ne_zero _ qn) vn,ord_pow x qn] at q2v
      rw [ord_mul x (pow_ne_zero _ z) vn,ord_pow x z] at r2v
      right
      unfold m
      rw [max_eq_right (by omega),ord_mul x qn z]
      omega
    · right
      unfold m
      rw [max_eq_left (by omega),ord_mul x qn z]
      omega
  have kmin := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) p2 qr
  rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn] at kmin
  change m-2*ord x M≤ord x k
  omega

theorem general_determinant_order_high (x : F) {p q r V M k : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0) (det : M^2*k=p^2+q*r) (me : ord x M=1)
    (q0 : 0≤ord x q) (p1 : p=0 ∨ 1≤ord x p) (r2 : r=0 ∨ 2≤ord x r)
    (mixed : V≠0 → ord x V≤0 →
      (p=0 ∨ 3≤2*ord x p+ord x V) ∧ (1≤2*ord x q+ord x V) ∧
      (r=0 ∨ 5≤2*ord x r+ord x V)) :
    0≤ord x k ∧ (V≠0 → ord x V≤0 → 1-ord x V≤ord x k) := by
  have cost (m : ℤ) (pB : p=0 ∨ m+2≤2*ord x p)
      (rB : r=0 ∨ m+2≤ord x q+ord x r) : m≤ord x k := by
    have p2 : p^2=0 ∨ m+2≤ord x (p^2) := by
      by_cases z : p=0
      · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
      rw [ord_pow x z]
      exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
    have rb : q*r=0 ∨ m+2≤ord x (q*r) := by
      by_cases z : r=0
      · exact Or.inl (by rw [z,mul_zero])
      rw [ord_mul x qn z]
      exact Or.inr (rB.resolve_left z)
    have h := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) p2 rb
    rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,me] at h
    omega
  refine ⟨cost 0 (p1.imp_right (by omega)) (r2.imp_right (by omega)),?_⟩
  intro vn vo
  obtain ⟨pB,qB,rB⟩ := mixed vn vo
  exact cost (1-ord x V) (pB.imp_right (by omega)) (rB.imp_right (by omega))

/-- Cost of the polar divisor off the high nodes, including the two
denominator orders at low original sites. -/
theorem general_polar_mass_off_high (x : F) {p q r v M J k : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0)
    (line : M*J=q*v+p) (det : M^2*k=p^2+q*r)
    (e : ℤ) (e0 : 0≤e) (me : ord x M=e)
    (p0 : 0≤ord x p) (q0 : 0≤ord x q) (r0 : 0≤ord x r)
    (p2v : 0≤ord x (p^2*v)) (q2v : 0≤ord x (q^2*v)) (r2v : 0≤ord x (r^2*v)) :
    2*max 0 (-ord x J)≤ord x k+4*e := by
  let m := max 0 (-ord x v)
  let θ := ord x q
  have m0 : 0≤m := le_max_left _ _
  have vBound : -m≤ord x v := by have h := le_max_right (0:ℤ) (-ord x v); omega
  have qV : q*v=0 ∨ θ-m≤ord x (q*v) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (by unfold θ; omega)
  have kmin := general_determinant_order_off_high x qn Mn kn det p0 q0 r0 p2v q2v r2v
  change m-2*ord x M≤ord x k at kmin
  rw [me] at kmin
  by_cases jz : J=0
  · rw [jz,general_ord_zero,neg_zero,max_self,mul_zero]
    omega
  have jmin := general_ord_add_lower x (line ▸ mul_ne_zero Mn jz) qV (Or.inr p0)
  rw [←line,ord_mul x Mn jz,me] at jmin
  have q2 : m≤2*θ := by
    by_cases pole : 0>ord x v
    · have vn : v≠0 := fun e => by rw [e,general_ord_zero] at pole; omega
      rw [ord_mul x (pow_ne_zero _ qn) vn,ord_pow x qn] at q2v
      unfold m θ
      rw [max_eq_right (by omega)]
      omega
    · unfold m θ
      rw [max_eq_left (by omega)]
      omega
  by_cases pole : 0>ord x J
  · rw [max_eq_right (by omega)]
    rcases le_total (θ-m) 0 with z|z
    · rw [min_eq_left z] at jmin
      omega
    · rw [min_eq_right z] at jmin
      omega
  · rw [max_eq_left (by omega),mul_zero]
    omega

/-- No low-site allowance is needed at a high original point. -/
theorem general_polar_mass_high (x : F) {p q r V M J k : E}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0)
    (line : M*J=q*V+p) (det : M^2*k=p^2+q*r) (me : ord x M=1)
    (q0 : 0≤ord x q) (p1 : p=0 ∨ 1≤ord x p) (r2 : r=0 ∨ 2≤ord x r)
    (mixed : V≠0 → ord x V≤0 →
      (p=0 ∨ 3≤2*ord x p+ord x V) ∧ (1≤2*ord x q+ord x V) ∧
      (r=0 ∨ 5≤2*ord x r+ord x V)) :
    2*max 0 (-ord x J)≤ord x k := by
  let m := -ord x V
  have p2min : p^2=0 ∨ 2≤ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    rw [ord_pow x z]
    exact Or.inr (by have p := p1.resolve_left z; omega)
  have qr2min : q*r=0 ∨ 2≤ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (by have r := r2.resolve_left z; omega)
  have knn := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) p2min qr2min
  rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,me] at knn
  by_cases jz : J=0
  · rw [jz,general_ord_zero,neg_zero,max_self,mul_zero]
    omega
  have close (h : V=0 ∨ 1≤ord x V) : 0≤ord x J := by
    have qV : q*V=0 ∨ 1≤ord x (q*V) := by
      by_cases z : V=0
      · exact Or.inl (by rw [z,mul_zero])
      rw [ord_mul x qn z]
      exact Or.inr (by have h := h.resolve_left z; omega)
    have o := general_ord_add_lower x (line ▸ mul_ne_zero Mn jz) qV p1
    rw [min_self,←line,ord_mul x Mn jz,me] at o
    omega
  by_cases e : V=0 ∨ 1≤ord x V
  · rw [max_eq_left (by have h := close e; omega),mul_zero]
    omega
  have Vn : V≠0 := fun z => e (Or.inl z)
  have v0 : ord x V≤0 := by by_contra! h; exact e (Or.inr (by omega))
  obtain ⟨pp,qq,rr⟩ := mixed Vn v0
  have vm : ord x V= -m := by simp only [m,neg_neg]
  rw [vm] at pp qq rr
  have pmin : p^2=0 ∨ m+3≤ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    rw [ord_pow x z]
    exact Or.inr (by have p := pp.resolve_left z; omega)
  have qrmin : q*r=0 ∨ m+3≤ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (by have r := rr.resolve_left z; omega)
  have kk := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pmin qrmin
  rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,me] at kk
  have qV : q*V=0 ∨ ord x q-m≤ord x (q*V) := by
    rw [ord_mul x qn Vn,vm]
    exact Or.inr (by omega)
  have jj := general_ord_add_lower x (line ▸ mul_ne_zero Mn jz) qV p1
  rw [←line,ord_mul x Mn jz,me] at jj
  by_cases pole : ord x J<0
  · rw [max_eq_right (by omega)]
    have g : ord x q-m≤1 := by
      by_contra! contr
      rw [min_eq_right contr.le] at jj
      omega
    rw [min_eq_left g] at jj
    omega
  · rw [max_eq_left (by omega),mul_zero]
    omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
