-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary002

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- QuotaTable71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Quota71
open Finset
def loss (k t : ℕ) : ℕ := (min k t)^2 + 2*k*(t-k)
def Quota (M m n E d q : ℕ) : Prop :=
  ∀ k j : ℕ, 1 ≤ k → k+j ≤ M →
    k*(k*n + 2*k*(E-j*d) - k*k*d - n*loss k (m-j)) ≤ q
structure Profile (p N L n b A d m s M E H e q : ℕ) : Prop where
  available : fastSpace M E d H n m b s 1 b p
  adequate : E ≤ m*A+(s*b+s*b)
  live : 0 < E
  degree : M < p
  bound : 2*M*d ≤ n+2*E
  expression : M*(n+E)+M*E ≤ e+M*M*d
  char : e < p
  field : e*(2*M) < N
  sites : n + 4*M*E + L*E < N
  quota : Quota M m n E d q
  flat : M*e ≤ p*q
  tight : (4*q+(4*M+1)*(A-d))*H + M*(A-d) < L*(A-d)
def scan (u q : ℕ) : Bool :=
  (List.range 36).all fun k => (List.range (36-k)).all fun j =>
    decide (k*(k*262144 + 2*k*(24*178469+70*u-j*(131071+u))
      - k*k*(131071+u) - 262144*loss k (24-j)) ≤ q)
theorem of_scan {u q : ℕ} (h : scan u q = true) :
    Quota 35 24 262144 (24*178469+70*u) (131071+u) q := by
  intro k j _ hkj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem first : Quota 35 24 262144 (24*178469+70*11498) (131071+11498) 1441875968 :=
  of_scan (by decide +kernel)
theorem middle : Quota 35 24 262144 (24*178469+70*11525) (131071+11525) 1444696064 :=
  of_scan (by decide +kernel)
theorem last : Quota 35 24 262144 (24*178469+70*12245) (131071+12245) 1519898624 :=
  of_scan (by decide +kernel)
theorem below {u q b a : ℕ} (hl : 11498 ≤ b+a) (hu : b+a ≤ u) (hu' : u ≤ 12245)
    (hc : Quota 35 24 262144 (24*178469+70*u) (131071+u) q) :
    Quota 35 24 262144 (24*178469+70*b) (131071+b-a) q := by
  intro k j hk hkj
  have hd : a ≤ 131071+b := by omega
  have hb : j*(131071+b-a) ≤ 24*178469+70*b :=
    (Nat.mul_le_mul_right _ (by omega : j ≤ 35)).trans (by omega)
  have he : j*(131071+u) ≤ 24*178469+70*u :=
    (Nat.mul_le_mul_right _ (by omega : j ≤ 35)).trans (by omega)
  have h₀ := Nat.mul_le_mul_right (u+a-b) (by omega : 2*j+k ≤ 70)
  have h₁ :
      2*(24*178469+70*b-j*(131071+b-a)) + k*(131071+u) ≤
      2*(24*178469+70*u-j*(131071+u)) + k*(131071+b-a) := by
    zify [hd,hb,he,show b ≤ u+a by omega] at h₀ ⊢
    linarith only [h₀, show (b:ℤ)+a ≤ u by omega]
  have h₂ := Nat.mul_le_mul_left k h₁
  rw [mul_add k (2*_),mul_add k (2*_),← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    mul_comm k 2] at h₂
  refine le_trans ?_ (hc k j hk hkj)
  exact Nat.mul_le_mul_left k (Nat.sub_le_sub_right (by omega) _)
end Koala73.Polar.Quota71
end
end

/- FairPrime71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {M n E e p A d H k m h j W B L : ℕ}
variable {S s : Finset F} {U : F[X]} {f : F → F[X]} {q b r : Polynomial (Polynomial (Polynomial F))}
variable [Fintype F] [CharP F p] [Fact p.Prime]
theorem fee_prime (hc : ScaleCap F p M S.card E e d)
    (hs : S.card+4*M*E+L*E < Fintype.card F) (hb : M*e ≤ p*B)
    (hq : Quota71.Quota M m S.card E d B)
    (hn : q*r ≠ 0) (hm : (q*r).natDegree ≤ M) (hw : Fit (q*r) E d)
    (ho : ∀ x ∈ S, m ≤ contact (q*r) x (U.eval x))
    (hi : Irreducible q) (hy : 0 < q.natDegree) (hz : 0 < highZ q) :
    Fee A d (tollRate M B (A-d)) L S U q := by
  rw [natDegree_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hm
  have hk : q.natDegree ≤ M := by omega
  intro t g ht hr hL
  by_cases hflat : fleck q = 0
  · exact fee_fleck hc le_rfl hs hb hi.ne_zero hk (hw.factor hn (dvd_mul_right _ _)) hz hflat
      ht hr hL
  obtain ⟨W,hfit,hprice⟩ := complement rfl hn hw ho
  have hw' : W ≤ E := by omega
  have hd : q.natDegree*d ≤ W :=
    (Nat.le_add_left _ _).trans (hfit _ (mt leadingCoeff_eq_zero.mp hi.ne_zero))
  have hp := cap_factor hc hw' hk hd
  have hprim := hi.isPrimitive hy.ne'
  let v := fun x => contact q x (U.eval x)
  have hl (x : F) (_ : x ∈ S) : v x ≤ q.natDegree := by
    simpa only [v,contact,mul_one] using
      ScaleProfile.ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
  have he := (Nat.mul_le_mul_left q.natDegree (effective v hl hprice)).trans
    (hq q.natDegree r.natDegree hy hm)
  have hcard : S.card+4*q.natDegree*W+t.card*W < Fintype.card F := by
    apply lt_of_le_of_lt _ hs
    gcongr
  have hx := contact_flat hp le_rfl ht hr rfl hy le_rfl hfit (highZ_le.mp le_rfl)
    (test_y hi hy hp.fac) (test_z hi hy hflat) hcard hprim
  exact hx.trans ((Nat.mul_le_mul_right _ (price_small hk he)).trans (Nat.le_add_right _ _))
end Koala73.Polar.ScaleBoard
end
end

/- ScaleAssignSource73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {ι κ : Type*} {S T : Finset ι} {J : Finset κ}
variable {x r : ι → F} {π : κ → F[X]} {α β : κ → (F[X])[X]} {u : κ → ℕ}
variable {P Q : Polynomial (Polynomial (Polynomial F))} {z : F}
variable {f g : F[X]} {m b d M : ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
variable {E H w : ℕ} {v : Source F M E d H} {A B : Bi}
theorem bend_eq (v : Source F M E d H) (A : Bi) :
    bend v A = C (A^(M-(relation v).natDegree)) * adjust A (relation v) := by
  have hm := (relation_small (v:=v)).1
  ext i : 2
  rw [coeff_C_mul,adjust_coeff]
  have hh : (bend v A).coeff i = (relation v).coeff i * A^(M-i) := by
    by_cases hi : i < M+1
    · rw [bend,relation,ofFn_coeff_eq_val_of_lt _ hi,ofFn_coeff_eq_val_of_lt _ hi]
    rw [bend,relation,ofFn_coeff_eq_zero_of_ge _ (not_lt.mp hi),
      ofFn_coeff_eq_zero_of_ge _ (not_lt.mp hi),zero_mul]
  rw [hh]
  by_cases hi : i ≤ (relation v).natDegree
  · rw [mul_left_comm,← pow_add,show M-(relation v).natDegree+((relation v).natDegree-i) = M-i by omega]
  rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi),zero_mul,zero_mul,mul_zero]
theorem mark_eq (v : Source F M E d H) (A B : Bi) (i : ℕ) :
    mark v A B i = A^(M-(relation v).natDegree) * (taylor B (adjust A (relation v))).coeff i := by
  rw [mark,bend_eq,taylor_mul,taylor_C,coeff_C_mul]
theorem pin_of_marks {p D : F[X]} {t : ℕ} {v : Source F M E d H} {a c : Bi} (hp : Prime p)
    (ha : ¬ p.map (C : F →+* F[X]) ∣ a)
    (hd : p^t ∣ D) (hh : ∀ i : ℕ, i < M → (D^(M-i)).map (C : F →+* F[X]) ∣ mark v a c i) (i : ℕ) :
    (p.map (C : F →+* F[X])) ^ (M*t-i*t) ∣ (taylor c (adjust a (relation v))).coeff i := by
  rw [← Nat.sub_mul]
  by_cases hi : i < M
  · have h := _root_.map_dvd (mapRingHom (C (R:=F))) (pow_dvd_pow_of_dvd hd (M-i))
    rw [coe_mapRingHom,← pow_mul,mul_comm t,Polynomial.map_pow] at h
    have h' := h.trans (hh i hi)
    rw [mark_eq] at h'
    exact (lift_prime hp).pow_dvd_of_dvd_mul_left _ (fun hx => ha ((lift_prime hp).dvd_of_dvd_pow hx)) h'
  rw [Nat.sub_eq_zero_of_le (not_lt.mp hi),zero_mul,pow_zero]
  exact one_dvd _
theorem shift_coeff {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {D a c : R} {G : R[X]} (hd : Prime D) (hg : G ≠ 0) (hc : D ∣ c-a)
    (hh : ∀ i, D^(m-i) ∣ (taylor a G).coeff i) (j : ℕ) :
    D^(m-j) ∣ (taylor c G).coeff j := by
  obtain ⟨L,hL⟩ := hc
  have hu : m ≤ ord D a 1 G := le_ord hd hg (by simpa only [mul_one] using hh)
  have h₁ : C D ^ m ∣ (taylor a G).comp (C D * Polynomial.X) := by
    simpa only [pow_one] using dvd_trans (pow_dvd_pow (C D) hu)
      (pow_multiplicity_dvd (C D) ((taylor a G).comp (C (D^1) * Polynomial.X)))
  have h₂ : C D ^ m ∣ (taylor c G).comp (C D * Polynomial.X) := by
    obtain ⟨Q,hQ⟩ := h₁
    refine ⟨taylor L Q,?_⟩
    have hx := congrArg (taylor L) hQ
    rw [taylor_mul,← map_pow,taylor_C] at hx
    rw [← map_pow,← hx]
    simp only [taylor_apply,comp_assoc,add_comp,mul_comp,X_comp,C_comp]
    rw [show c = D * L + a from sub_eq_iff_eq_add.mp hL,map_add,map_mul]
    ring_nf
  rw [← map_pow,C_dvd_iff_dvd_coeff] at h₂
  have he := h₂ j
  rw [comp_C_mul_X_coeff] at he
  by_cases hj : j ≤ m
  · apply (mul_dvd_mul_iff_right (pow_ne_zero j hd.ne_zero)).mp
    rwa [← pow_add,Nat.sub_add_cancel hj]
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _
theorem slots_coeff {S : Finset F} {U : F[X]} (hn : v ≠ 0)
    (hs : slots S U M E d H m v = 0) (x : F) (hx : x ∈ S) (j : ℕ) :
    (ξ-C (C x))^(m-j) ∣ (taylor (C (C (U.eval x))) (relation v)).coeff j := by
  have hc : τ-C x ∣ C (U.eval x) - U := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,sub_self]
  have hu := _root_.map_dvd (mapRingHom (C (R:=F))) hc
  rw [coe_mapRingHom,Polynomial.map_sub,map_X,map_C,Polynomial.map_sub,map_C] at hu
  apply shift_coeff (prime_X_sub_C _) (relation_ne hn) hu _ j
  intro i
  by_cases hi : i < m
  · have hd : τ-C x ∣ nodes S := dvd_prod_of_mem (fun i => τ-C i) hx
    have hd' := _root_.map_dvd (mapRingHom (C (R:=F))) (pow_dvd_pow_of_dvd hd (m-i))
    rw [coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C] at hd'
    have hh := hd'.trans (read_block (nodes_ne S) (show narrow (1 : Bi) 0 from
      (Size.deg F).lift.one) (constant_height U) hs hi)
    have he : bend v 1 = relation v := by
      ext t : 2
      rw [bend_eq,coeff_C_mul,adjust_coeff,one_pow,one_pow,mul_one,one_mul]
    rwa [mark,he] at hh
  rw [Nat.sub_eq_zero_of_le (not_lt.mp hi),pow_zero]
  exact one_dvd _
end Koala73.Polar.ScaleProfile
end
end

/- FairGenerate71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {M n E e p A d H k m h j W B L : ℕ}
variable {S s : Finset F} {U : F[X]} {f : F → F[X]} {q b r : Polynomial (Polynomial (Polynomial F))}
variable {P Q : Post F} {l w w' : ℕ} {t : Finset F} {g : F → F[X]}
theorem generate_contacts (ht : Instance S U g t A d) (hp : Works P w S t g)
    (hq : Works Q w' S t g) (hc : IsCoprime P.D Q.D)
    (hF : Fast P.D P.α P.β w) (hG : Fast Q.D Q.α Q.β w')
    (h : fastSpace M E d H S.card m P.D.natDegree l w Q.D.natDegree w')
    (he : E ≤ m*A+(l*P.D.natDegree+l*Q.D.natDegree)) (he' : 0 < E) :
    ∃ q : Aj, q ≠ 0 ∧ q.natDegree ≤ M ∧ Fit q E d ∧
      (∀ i, narrow (q.coeff i) H) ∧ (∀ x ∈ S, m ≤ contact q x (U.eval x)) ∧ Rooted q t g := by
  obtain ⟨v,hv,h₁,h₂,h₃⟩ := kernel_fast h U
  obtain ⟨hM,hf,hh⟩ := relation_small (v:=v)
  refine ⟨relation v,relation_ne hv,hM,fun i hi =>
    (hf i hi).trans (Nat.sub_le _ _),hh,?_,?_⟩
  · intro x hx
    unfold contact
    apply ScaleProfile.le_ord (prime_X_sub_C _) (relation_ne hv)
    intro j
    rw [mul_one]
    exact ScaleProfile.slots_coeff hv h₁ x hx j
  intro z hz
  obtain ⟨T,hs,hA,hu⟩ := ht.rich z hz
  have hd := forces_fast hp hq hc hF hG hz hs hu h₁ h₂ h₃
  have hw : Fit (specialize (relation v) z) (E-1) d := hf.mapping (evalRingHom z)
  have hj := hw.eval_le (ht.deg z hz)
  by_contra hn
  have hk := (natDegree_le_of_dvd hd hn).trans hj
  rw [natDegree_mul (pow_ne_zero _ (nodes_ne T))
      (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
    natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
    natDegree_pow,nodes_deg,natDegree_pow,natDegree_pow] at hk
  have := Nat.mul_le_mul_left m hA
  omega
end Koala73.Polar.ScaleBoard
end
end

/- Quota71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Quota71
open Polynomial Finset Module
open scoped Polynomial Classical
theorem toll_c (n H : ℕ) : toll 35 H n 24 0 = 300*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 24, (24-i.val)) = 300 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 35*p ≤ H) :
    feeFast 35 H b 35 p = 630*b*(H+1)+7770*b*p :=
  fast_exact (t:=7140) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    36*E*(H+1) ≤ supply 35 E d H+630*d*(H+1) :=
  supply_floor (M:=35) (by decide +kernel) E d H
theorem room_enough (b a H : ℕ)
    (hh : 35*2130706433 ≤ H)
    (hc : 300*262144*(H+1)+(630*b*(H+1)+7770*b*1+
       (630*b*(H+1)+7770*b*2130706433))+630*(131071+b-a)*(H+1) <
        36*(24*178469+70*b)*(H+1)) :
    fastSpace 35 (24*178469+70*b) (131071+b-a) H 262144 24 b 35 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
theorem upper_of_sum {b a : ℕ} (hl : 11498 ≤ b+a) (hu : b+a ≤ 12245) :
    ∃ H q, Profile 2130706433 Box71.fieldSize73 Box71.listSize73 262144 b 178469
      (131071+b-a) 24 35 35 (24*178469+70*b) H 200000000 q := by
  by_cases hh : 11526 ≤ b+a
  · refine ⟨792900000000,1519898624,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hl hu le_rfl last,by decide,?_⟩ <;>
      (try simp only [Box71.fieldSize73,Box71.listSize73]) <;> omega
  by_cases hm : 11499 ≤ b+a
  · refine ⟨851200000000,1444696064,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hl (by omega) (by decide) middle,by decide,?_⟩ <;>
      (try simp only [Box71.fieldSize73,Box71.listSize73]) <;> omega
  refine ⟨853550000000,1441875968,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
    ?_,?_,by decide,?_,?_,below hl (by omega) (by decide) first,by decide,?_⟩ <;>
    (try simp only [Box71.fieldSize73,Box71.listSize73]) <;> omega
end Koala73.Polar.Quota71
end
end

/- FairQuota71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {M n E e p A d H k m h j W B L : ℕ}
variable {S s : Finset F} {U : F[X]} {f : F → F[X]} {q b r : Polynomial (Polynomial (Polynomial F))}
variable {P Q : Post F} {l w w' : ℕ} {t : Finset F} {g : F → F[X]}
variable [Fintype F] [CharP F p] [Fact p.Prime]
theorem accounted (hc : ScaleCap F p M S.card E e d)
    (hs : S.card+4*M*E+s.card*E < Fintype.card F) (hb : M*e ≤ p*B)
    (hq : Quota71.Quota M m S.card E d B)
    (hn : q ≠ 0) (hm : q.natDegree ≤ M) (hw : Fit q E d)
    (ho : ∀ x ∈ S, m ≤ contact q x (U.eval x))
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (hz : ∀ i, narrow (q.coeff i) H) :
    s.card*(A-d) ≤ tollRate M B (A-d)*H + M*(A-d) := by
  have hpay : Fee A d (tollRate M B (A-d)) s.card S U q := by
    apply fee_all _ hn
    · intro b he hi hy hZ
      obtain ⟨r,rfl⟩ := he
      intro t g h₁ h₂ h₃
      exact fee_prime hc hs hb hq hn hm hw ho hi hy hZ h₁ h₂ h₃
    unfold tollRate
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  exact (hpay ht hr le_rfl).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (highZ_le.mpr hz)) (Nat.mul_le_mul_right _ hm))
theorem quota_impossible (ht : Instance S U g t A d) (hp : Works P 1 S t g)
    (hq : Works Q p S t g) (hc : IsCoprime P.D Q.D)
    (hF : Fast P.D P.α P.β 1) (hG : Fast Q.D Q.α Q.β p)
    (hh : Q.D.natDegree = P.D.natDegree)
    (h : Quota71.Profile p (Fintype.card F) t.card S.card P.D.natDegree A d m l M E H e B) :
    False := by
  have hcap : ScaleCap F p M S.card E e d :=
    ⟨h.degree,h.bound,h.expression,h.char,h.field⟩
  obtain ⟨q,hn,hm,hf,hz,ho,hr⟩ := generate_contacts (m:=m) (l:=l) (M:=M) (E:=E) (H:=H)
    ht hp hq hc hF hG (by rw [hh]; exact h.available) (by rw [hh]; exact h.adequate) h.live
  exact h.tight.not_ge (accounted hcap h.sites h.flat h.quota hn hm hf ho ht hr hz)
end Koala73.Polar.ScaleBoard
end
end

/- FairChord71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin Koala73.Polar
variable {g : Decoders} {t : Finset K} {a b : ℕ}
variable {w : K} {B V : Polynomial K} {r : I → K} {F : Decoders}
namespace Chord
theorem fair_profile71 (h : Chord r g t B V F a w) (hmass : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hl : 137259514797812248 ≤ t.card)
    {m s M E H e q : ℕ}
    (hc : Quota71.Profile 2130706433 Box71.fieldSize73 137259514797812246 262144
      B.natDegree 178469 (131071+B.natDegree-a) m s M E H e q) : False := by
  obtain ⟨u,hu,he⟩ := Finset.exists_subset_card_eq (show 137259514797812246 ≤ t.card by omega)
  obtain ⟨U,ht⟩ := h.packets71 hmass hu
  have hv : Fintype.card K = Box71.fieldSize73 := Sol1.C64.native_field_card
  have hm : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hq : Quota71.Profile p (Fintype.card K) u.card arena.card
      (primary B V F w).D.natDegree 178469 (131071+B.natDegree-a) m s M E H e q := by
    rw [size_arena,hv,he]
    exact hc
  exact ScaleBoard.quota_impossible ht (h.primary_works hu) (h.secondary_works hu) h.sep
    h.primary_fast h.secondary_fast hm hq
theorem fair_upper71 (h : Chord r g t B V F a w) (hl : 137259514797812248 ≤ t.card)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) : B.natDegree+a ≤ 11497 := by
  by_contra! hb
  obtain ⟨H,q,hc⟩ := Quota71.upper_of_sum hb (h.upper71 hl hm)
  exact h.fair_profile71 hm hl hc
end Chord
end Koala73.Slices.Orbit
end
end

/- Simplex71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
noncomputable section
namespace Koala73.Slab71
open Finset
open scoped Classical
abbrev Pair := Σ _ : ℕ, ℕ
abbrev Triple := Σ _ : ℕ, Pair
abbrev Four := Σ _ : ℕ, Triple
theorem step (f : ℕ → ℕ) (k v : ℕ) (hk : 1 ≤ k) (h : f 0 = 0) :
    (∑ i ∈ range (v+k), f (v+k-k*i)) = f (v+k) + ∑ i ∈ range v, f (v-k*i) := by
  rw [show v+k=v+(k-1)+1 by omega,sum_range_succ',Nat.mul_zero,Nat.sub_zero,add_comm]
  congr 1
  rw [sum_range_add]
  have hu : ∀ i, f (v+(k-1)+1-k*(i+1)) = f (v-k*i) := by
    intro i
    rw [Nat.mul_succ]
    congr 1
    omega
  simp_rw [hu]
  rw [show (∑ i ∈ range (k-1), f (v-k*(v+i))) = 0 by
    apply sum_eq_zero
    intro i _
    rw [Nat.sub_eq_zero_of_le ((Nat.le_add_right v i).trans (Nat.le_mul_of_pos_left _ hk)),h]]
  rw [add_zero]
end Koala73.Slab71
end
end
