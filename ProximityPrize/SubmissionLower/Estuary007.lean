-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary006

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- PinFlat71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A k : ℕ} {s S t : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f g : F → F[X]} {c : F}
    {P Q : Post F} {w w' : ℕ}
variable [Fintype F] [CharP F p]
theorem contact_flat (h₁ : Works P w S t g) (h₂ : Works Q w' S t g)
    (hcop : IsCoprime P.D Q.D) (hdeg : Q.D.natDegree = P.D.natDegree)
    (hg : ∀ z ∈ t, (g z).natDegree ≤ d) (hroom : (2*m+1)*H < t.card) (ht' : m < t.card)
    (hc : ScaleCap F p M n E e d) (hn : S.card ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (he : q.natDegree = m) (hm : 0 < m) (hM : m ≤ M)
    (hx : Fit q E d) (hz : ∀ i, narrow (q.coeff i) H)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0)
    (hcard : n + 2*P.D.natDegree + 4*M*E + s.card*E < Fintype.card F) (hprim : q.IsPrimitive) :
    s.card*(A-d) ≤ priceTag M (e - charge S U P Q q m) (A-d)*H := by
  let R := resultant q (derivative q) m m * resultant q (fleck q) m m
  have hR : R.natDegree ≤ 4*M*E := by
    let v := Size.deg F[X]
    have hq : v.lift.ok q E := hx.limit
    have h₁ := v.res m m hq (v.der_ok hq)
    have h₂ := v.res m m hq (show v.lift.ok (fleck q) E from hx.fleck_ok.limit)
    apply le_trans (v.mul h₁ h₂)
    rw [show m*E+m*E+(m*E+m*E) = 4*m*E by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
  have hw (z : F) (hz : z ∈ s) : (slope q f z).natDegree ≤ E := by
    have hk : Fit (specialize q z) E d := hx.mapping (evalRingHom z)
    exact (hk.dy.eval_le (ht.deg z hz)).trans (Nat.sub_le _ _)
  let D := P.D*Q.D
  have hD : D ≠ 0 := mul_ne_zero h₁.nonzero h₂.nonzero
  have hd : D.roots.toFinset.card ≤ 2*P.D.natDegree := by
    apply Multiset.toFinset_card_le _ |>.trans
    apply (card_roots' _).trans
    rw [show D = P.D*Q.D from rfl, natDegree_mul h₁.nonzero h₂.nonzero,hdeg,two_mul]
  have hsize := (card_union_le S D.roots.toFinset).trans (Nat.add_le_add hn hd)
  obtain ⟨c,hbad,hc₁,hc₂⟩ := choose_point R (s:=s) (slope q f) (mul_ne_zero hy hb)
    hR hw (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hsize _) _) hcard)
  have hcs : c ∉ S := fun h => hbad (mem_union_left _ h)
  have hcd : eval c (P.D*Q.D) ≠ 0 := fun h => hbad (mem_union_right _
    (Multiset.mem_toFinset.mpr ((mem_roots hD).mpr h)))
  obtain ⟨S',U',hS',hU',hs',hu',htm⟩ := move_exact ht hcs
  have hp : (speed F) (C c) = 0 := by rw [speed_eq,derivative_C]
  have hv := hx.shifting (C c)
  have hz' : ∀ i, narrow ((shift E d (C c) q).coeff i) H :=
    (Size.deg F).shift_ok (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
  dsimp only [R] at hc₁
  rw [eval_mul] at hc₁
  refine ScaleBoard.bill hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
    (shift_deg.trans he) hm hM hv hz' ?_ ?_
    (make_top hx (hm.trans_eq he.symm) hr ht.deg hc₂) (charge_move h₁ h₂ hcop hg hz' hroom ht'
      hcd hcs he hm hx hprim hs' hu')
  · intro h
    apply (left_ne_zero_of_mul hc₁)
    rw [← shift_sep (c:=C c) hx,h,eval_zero]
  intro h
  apply (right_ne_zero_of_mul hc₁)
  rw [fleck,← shift_check hx hp]
  rw [fleck] at h
  rw [h,eval_zero]
end Koala73.Polar.Pin71
end
end

/- PinCost71 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
theorem effective {ι : Type*} {S : Finset ι} (v : ι → ℕ) {k j W A d b m P «Z» : ℕ}
    (hl : ∀ x ∈ S, v x ≤ k)
    (hc : W + j*(d-2*b) + (∑ x ∈ S, (m-j-v x)) ≤ m*A + P)
    (hd : 2*b ≤ d) (he : j*(d-2*b) ≤ m*A)
    (hz : (∑ x ∈ S, v x ^ 2) + 2*k*P ≤ «Z» + 2*b*k*(k+1)) :
    k*(S.card+W)+k*W-k*k*d-«Z» ≤
      k*S.card + 2*b*k + 2*k*(m*A-j*(d-2*b)) - k*k*(d-2*b) - S.card*Quota71.loss k (m-j) := by
  have hv := sum_le_sum (s:=S) (fun x hx => ScaleBoard.site_floor (a:=m-j) (hl x hx))
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← Finset.mul_sum] at hv
  have hw : W + (∑ x ∈ S, (m-j-v x)) ≤ m*A-j*(d-2*b)+P := by omega
  have hh := Nat.mul_le_mul_left (2*k) hw
  rw [Nat.mul_add, Nat.mul_add (2*k) _ P] at hh
  have hcost : k*k*d = k*k*(d-2*b) + 2*b*k*k := by
    rw [show 2*b*k*k = k*k*(2*b) by ring, ← Nat.mul_add, Nat.sub_add_cancel hd]
  rw [Nat.mul_add _ k 1, Nat.mul_one] at hz
  rw [show k * (S.card + W) + k*W = k*S.card + 2*k*W by ring, Quota71.loss]
  omega
end Koala73.Polar.Pin71
end
end

/- PinQuotaTable71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
def Quota (M m n b A d₀ q : ℕ) : Prop :=
  ∀ k j : ℕ, 1 ≤ k → k+j ≤ M →
    k*(k*n + 2*b*k + 2*k*(m*A-j*d₀) - k*k*d₀ - n*Quota71.loss k (m-j)) ≤ q
structure Profile (p N L n b A d m M E H e q : ℕ) : Prop where
  available : fastSpace M E d H n m b M 1 b p
  adequate : E ≤ m*A+(M*b+M*b)
  live : 0 < E
  degree : M < p
  bound : 2*M*d ≤ n+2*E
  expression : M*(n+E)+M*E ≤ e+M*M*d
  char : e < p
  field : e*(2*M) < N
  sites : n+2*b+4*M*E+L*E < N
  quota : Quota M m n b A (d-2*b) q
  flat : M*e ≤ p*q
  tight : (4*q+(4*M+1)*(A-d))*H + M*(A-d) < L*(A-d)
  base : 2*b ≤ d
  low : M*(d-2*b) ≤ m*A
  room : (2*M+1)*H < L
def scan (u q : ℕ) : Bool :=
  (List.range 42).all fun k => (List.range (42-k)).all fun j =>
    decide (k*(k*262144 + 2*u*k + 2*k*(28*178469-j*(131071-u))
      - k*k*(131071-u) - 262144*Quota71.loss k (28-j)) ≤ q)
theorem of_scan {u q : ℕ} (h : scan u q = true) :
    Quota 41 28 262144 u 178469 (131071-u) q := by
  intro k j _ hkj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem first : Quota 41 28 262144 11306 178469 (131071-11306) 1375361469 :=
  of_scan (by decide +kernel)
theorem middle : Quota 41 28 262144 11317 178469 (131071-11317) 1375921732 :=
  of_scan (by decide +kernel)
theorem last : Quota 41 28 262144 11497 178469 (131071-11497) 1385089672 :=
  of_scan (by decide +kernel)
theorem below {u q b a : ℕ} (hu : b+a ≤ u)
    (hc : Quota 41 28 262144 u 178469 (131071-u) q) :
    Quota 41 28 262144 b 178469 (131071+b-a-2*b) q := by
  have hb : b ≤ u := by omega
  have hd : 131071-u ≤ 131071+b-a-2*b := by omega
  intro k j hk hkj
  refine le_trans ?_ (hc k j hk hkj)
  apply Nat.mul_le_mul_left
  have h₁ := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
  have h₂ := Nat.mul_le_mul_left (2*k)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (28*178469))
  have h₃ := Nat.mul_le_mul_left (k*k) hd
  omega
end Koala73.Polar.Pin71
end
end

/- PinPrime71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A k : ℕ} {s S t : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f g : F → F[X]} {c : F}
    {P Q : Post F} {w w' : ℕ}
variable {B : ℕ} {r : Polynomial (Polynomial (Polynomial F))}
variable [Fintype F] [CharP F p] [Fact p.Prime]
theorem fee_prime (h : Profile p (Fintype.card F) t.card S.card P.D.natDegree A d m M E H e B)
    (h₁ : Works P w S t g) (h₂ : Works Q w' S t g)
    (hcop : IsCoprime P.D Q.D) (hdeg : Q.D.natDegree = P.D.natDegree)
    (hg : ∀ z ∈ t, (g z).natDegree ≤ d)
    (hn : q*r ≠ 0) (hm : (q*r).natDegree ≤ M) (hw : Fit (q*r) E d) (hh : highZ (q*r) ≤ H)
    (ho : ScaleProfile.grade d q + r.natDegree*(d-2*P.D.natDegree) +
          (∑ x ∈ S, (m-r.natDegree-ScaleBoard.contact q x (U.eval x))) ≤
            m*A + ScaleProfile.mass P Q q)
    (hi : Irreducible q) (hy : 0 < q.natDegree) (hz : 0 < highZ q) :
    Fee A d (tollRate M B (A-d)) t.card S U q := by
  have hc : ScaleCap F p M S.card E e d :=
    ⟨h.degree,h.bound,h.expression,h.char,h.field⟩
  rw [natDegree_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hm
  rw [highZ_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hh
  have hk : q.natDegree ≤ M := by omega
  intro s f ht hr hL
  by_cases hflat : fleck q = 0
  · have hs : S.card+4*M*E+t.card*E < Fintype.card F := by have := h.sites; omega
    exact fee_fleck hc le_rfl hs h.flat hi.ne_zero hk (hw.factor hn (dvd_mul_right _ _))
      hz hflat ht hr hL
  let W := ScaleProfile.grade d q
  have hfit := grade_fit d q
  have hw' : W ≤ E := weight_iff.mp (hw.factor hn (dvd_mul_right _ _))
  have hd : q.natDegree*d ≤ W :=
    (Nat.le_add_left _ _).trans (hfit _ (mt leadingCoeff_eq_zero.mp hi.ne_zero))
  have hp := cap_factor hc hw' hk hd
  have hprim := hi.isPrimitive hy.ne'
  let v := fun x => ScaleBoard.contact q x (U.eval x)
  have hl (x : F) (_ : x ∈ S) : v x ≤ q.natDegree := by
    simpa only [v,ScaleBoard.contact,mul_one] using
      ScaleProfile.ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
  have he' : r.natDegree*(d-2*P.D.natDegree) ≤ m*A :=
    (Nat.mul_le_mul_right _ (show r.natDegree ≤ M by omega)).trans h.low
  have he := (Nat.mul_le_mul_left q.natDegree (effective v hl ho h.base he'
    (charge_mass h₁.nonzero h₂.nonzero hdeg))).trans
    (h.quota q.natDegree r.natDegree hy hm)
  have hcard : S.card+2*P.D.natDegree+4*q.natDegree*W+s.card*W < Fintype.card F := by
    apply lt_of_le_of_lt _ h.sites
    gcongr
  have hroom : (2*q.natDegree+1)*highZ q < t.card := by
    apply lt_of_le_of_lt _ h.room
    gcongr
    omega
  have hkt : q.natDegree < t.card := by
    apply lt_of_le_of_lt _ hroom
    exact (show q.natDegree ≤ 2*q.natDegree+1 by omega).trans (Nat.le_mul_of_pos_right _ hz)
  have hx := contact_flat h₁ h₂ hcop hdeg hg hroom hkt hp le_rfl ht hr rfl hy le_rfl
    hfit (highZ_le.mp le_rfl) (test_y hi hy hp.fac) (test_z hi hy hflat) hcard hprim
  exact hx.trans ((Nat.mul_le_mul_right _ (price_small hk he)).trans (Nat.le_add_right _ _))
end Koala73.Polar.Pin71
end
end

/- PinGenerateMass71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial Finset Koala73.Square ScaleProfile
open scoped Polynomial Classical
variable {F : Type*} [Field F]
variable {M E A d H m w w' : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {P Q : Post F} {q b r : Polynomial (Polynomial (Polynomial F))}
theorem companion_cost
    (sep : Separate S id (poles (P.D*Q.D)) id)
    (ha : ∀ j ∈ poles (P.D*Q.D), ¬ j.map C ∣ (side P Q j).α)
    (hπ : (P.D*Q.D).natDegree = 2*P.D.natDegree)
    (hn : q ≠ 0) (hb : 2*P.D.natDegree ≤ d)
    (hq : ScaleProfile.grade d q ≤ m*A + ScaleProfile.mass P Q q)
    (ho : ∀ x ∈ S, m ≤ ScaleBoard.contact q x (U.eval x))
    (hne : P.D*Q.D ≠ 0) (he : q = b*r) :
    ScaleProfile.grade d b + r.natDegree*(d-2*P.D.natDegree) +
      (∑ x ∈ S, (m-r.natDegree-ScaleBoard.contact b x (U.eval x))) ≤ m*A + ScaleProfile.mass P Q b := by
  subst q
  have hn₁ := left_ne_zero_of_mul hn
  have hn₂ := right_ne_zero_of_mul hn
  have hD : ∑ j ∈ poles (P.D*Q.D), (id j).natDegree * depth (P.D*Q.D) j
      = 2*P.D.natDegree := (depth_sum hne).trans hπ
  have hcost := sep.lift_cost (d:=d-2*P.D.natDegree) (r:=fun x => U.eval x)
    (α:=fun j => (side P Q j).α) (β:=fun j => (side P Q j).β) hD hn₂
  rw [Nat.sub_add_cancel hb] at hcost
  change ScaleProfile.mass P Q r + r.natDegree*(d-2*P.D.natDegree) +
    (∑ x ∈ S, (ScaleBoard.contact r x (U.eval x)-r.natDegree)) ≤ ScaleProfile.grade d r at hcost
  have hsum :
      (∑ x ∈ S, (m-r.natDegree-ScaleBoard.contact b x (U.eval x))) ≤
      ∑ x ∈ S, (ScaleBoard.contact r x (U.eval x)-r.natDegree) := by
    apply sum_le_sum
    intro x hx
    have hr : ScaleBoard.contact (b*r) x (U.eval x) =
        ScaleBoard.contact b x (U.eval x) + ScaleBoard.contact r x (U.eval x) :=
      ord_mul (prime_X_sub_C _) hn₁ hn₂
    have := ho x hx
    omega
  have hmass : ScaleProfile.mass P Q (b*r) = ScaleProfile.mass P Q b + ScaleProfile.mass P Q r :=
    contactMass_mul sep.prime ha hn₁ hn₂
  rw [grade_mul hn₁ hn₂,hmass] at hq
  omega
end Koala73.Polar.Pin71
end
end

/- PinGenerate71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial Finset Koala73.Square ScaleProfile
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {M E A d H m w w' : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {P Q : Post F}
theorem generate_contacts (ht : Instance S U g t A d) (hp : Works P w S t g)
    (hq : Works Q w' S t g) (hc : IsCoprime P.D Q.D)
    (hF : Fast P.D P.α P.β w) (hG : Fast Q.D Q.α Q.β w')
    (h : fastSpace M E d H S.card m P.D.natDegree M w Q.D.natDegree w')
    (he : E ≤ m*A+(M*P.D.natDegree+M*Q.D.natDegree)) (he' : 0 < E)
    (hT : t.Nonempty) (hh : Q.D.natDegree = P.D.natDegree)
    (hb : 2*P.D.natDegree ≤ d) :
    ∃ q : Aj, q ≠ 0 ∧ q.natDegree ≤ M ∧ Fit q E d ∧
      (∀ i, narrow (q.coeff i) H) ∧ Rooted q t g ∧
      ∀ b r : Aj, q = b*r →
        ScaleProfile.grade d b + r.natDegree*(d-2*P.D.natDegree) +
          (∑ x ∈ S, (m-r.natDegree-ScaleBoard.contact b x (U.eval x))) ≤
            m*A + ScaleProfile.mass P Q b := by
  obtain ⟨v,hv,h₁,h₂,h₃⟩ := kernel_fast h U
  obtain ⟨hM,hf,hz⟩ := relation_small (v:=v)
  have hrel := relation_ne hv
  refine ⟨relation v,hrel,hM,fun i hi => (hf i hi).trans (Nat.sub_le _ _),hz,?_,?_⟩
  · intro z hz'
    obtain ⟨T,hs,hA,hu⟩ := ht.rich z hz'
    have hd := forces_fast hp hq hc hF hG hz' hs hu h₁ h₂ h₃
    have hw : Fit (specialize (relation v) z) (E-1) d := hf.mapping (evalRingHom z)
    have hj := hw.eval_le (ht.deg z hz')
    by_contra hn
    have hk := (natDegree_le_of_dvd hd hn).trans hj
    rw [natDegree_mul (pow_ne_zero _ (nodes_ne T))
        (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
      natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
      natDegree_pow,nodes_deg,natDegree_pow,natDegree_pow] at hk
    have := Nat.mul_le_mul_left m hA
    omega
  obtain ⟨z,hz'⟩ := hT
  have hn := mul_ne_zero hp.nonzero hq.nonzero
  have sep := poles_sep hn (hp.free.mul_left hq.free)
  let J := poles (P.D*Q.D)
  let u := depth (P.D*Q.D)
  let α := fun p => (side P Q p).α
  let β := fun p => (side P Q p).β
  have hπ : (P.D*Q.D).natDegree = 2*P.D.natDegree := by
    rw [natDegree_mul hp.nonzero hq.nonzero,hh,two_mul]
  have hsides (j : F[X]) : ∃ w, Works (side P Q j) w S t g ∧
      Fast (side P Q j).D (α j) (β j) w ∧ (side P Q j).exam M E d H M w v = 0 := by
    have Hs : side P Q j = P ∨ side P Q j = Q := by unfold side; split <;> simp
    unfold α β
    rcases Hs with h|h
    · refine ⟨w,?_⟩
      rw [h]
      exact ⟨hp,hF,h₂⟩
    refine ⟨w',?_⟩
    rw [h]
    exact ⟨hq,hG,h₃⟩
  have hi (j : F[X]) (hj : j ∈ J) : IsCoprime (id j) ((α j).map (evalRingHom z)) := by
    obtain ⟨w,h,_,_⟩ := hsides j
    have hj' : j ∣ (side P Q j).D := by
      have hm : depth (P.D*Q.D) j ≠ 0 :=
        (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hj)).ne'
      exact (dvd_pow_self j hm).trans (side_dvd hp.nonzero hq.nonzero hc hj)
    exact (h.clean z hz').of_isCoprime_of_dvd_left hj'
  have ha := sep.clean hi
  have hpins (j : F[X]) (hj : j ∈ J) (i : ℕ) :
      (id j).map C ^ (M*u j-i*u j) ∣ (taylor (β j) (adjust (α j) (relation v))).coeff i := by
    obtain ⟨w,h,f,r⟩ := hsides j
    exact pin_of_marks (sep.prime j hj) (ha j hj) (side_dvd hp.nonzero hq.nonzero hc hj)
      (fun _ hi => read_latch h.nonzero h.first h.second f r hi) i
  have hm := contactMass_ge sep.prime hrel hpins
  change (∑ j ∈ poles (P.D*Q.D), j.natDegree * depth (P.D*Q.D) j) * M ≤
    ScaleProfile.mass P Q (relation v) at hm
  rw [depth_sum hn,hπ,two_mul,add_mul,mul_comm P.D.natDegree] at hm
  have hgrade : ScaleProfile.grade d (relation v) ≤ m*A + ScaleProfile.mass P Q (relation v) := by
    rw [hh] at he
    exact le_trans (weight_iff.mp hf) (by omega)
  have ho (x : F) (hx : x ∈ S) : m ≤ ScaleBoard.contact (relation v) x (U.eval x) := by
    apply le_ord (prime_X_sub_C _) hrel
    intro j
    rw [mul_one]
    exact slots_coeff hv h₁ x hx j
  exact fun _ _ heq => companion_cost sep ha hπ hrel hb hgrade ho hn heq
end Koala73.Polar.Pin71
end
end

/- PinQuota71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
theorem toll_c (n H : ℕ) : toll 41 H n 28 0 = 406*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 28, (28-i.val)) = 406 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 41*p ≤ H) :
    feeFast 41 H b 41 p = 861*b*(H+1)+12341*b*p :=
  fast_exact (t:=11480) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    42*E*(H+1) ≤ supply 41 E d H+861*d*(H+1) :=
  supply_floor (M:=41) (by decide +kernel) E d H
theorem room_enough (b a H : ℕ)
    (hh : 41*2130706433 ≤ H)
    (hc : 406*262144*(H+1)+(861*b*(H+1)+12341*b*1+
       (861*b*(H+1)+12341*b*2130706433))+861*(131071+b-a)*(H+1) <
        42*(28*178469+2*41*b)*(H+1)) :
    fastSpace 41 (28*178469+2*41*b) (131071+b-a) H 262144 28 b 41 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
theorem upper_of_sum {b a : ℕ} (hl : 11305 ≤ b+a) (hu : b+a ≤ 11497) :
    ∃ H q, Profile 2130706433 Box71.fieldSize73 Box71.listSize73 262144 b 178469
      (131071+b-a) 28 41 (28*178469+2*41*b) H 500000000 q := by
  by_cases hh : 11317 ≤ b+a
  · refine ⟨888400000000,1385089672,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hu last,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73,Box71.listSize73]) <;> omega
  by_cases hm : 11306 ≤ b+a
  · refine ⟨898800000000,1375921732,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) middle,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73,Box71.listSize73]) <;> omega
  refine ⟨899400000000,1375361469,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
    ?_,?_,by decide,?_,?_,below (by omega) first,by decide,?_,?_,?_,?_⟩ <;>
    (try simp only [Box71.fieldSize73,Box71.listSize73]) <;> omega
end Koala73.Polar.Pin71
end
end

/- PinChord71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial Finset
open scoped Polynomial Classical
def Denied (b a : ℕ) : Prop :=
  ∀ {H q : ℕ}, ¬ Profile 2130706433 Box71.fieldSize73 Box71.listSize73 262144 b 178469
    (131071+b-a) 28 41 (28*178469+2*41*b) H 500000000 q
theorem upper {b a : ℕ} (hu : b+a ≤ 11497) (hd : Denied b a) : b+a ≤ 11304 := by
  by_contra! hl
  obtain ⟨H,q,hq⟩ := upper_of_sum hl hu
  exact hd hq
def Impossible (F : Type*) [Field F] [Fintype F] (p : ℕ) : Prop :=
  ∀ {S t : Finset F} {U : F[X]} {g : F → F[X]} {P Q : Post F}
    {A d m M E H e B : ℕ},
    Instance S U g t A d → Works P 1 S t g → Works Q p S t g → IsCoprime P.D Q.D →
    Fast P.D P.α P.β 1 → Fast Q.D Q.α Q.β p → Q.D.natDegree = P.D.natDegree →
    0 < M → t.Nonempty →
    Profile p (Fintype.card F) t.card S.card P.D.natDegree A d m M E H e B → False
end Koala73.Polar.Pin71
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin Koala73.Polar
variable {g : Decoders} {t : Finset K} {a : ℕ}
variable {w : K} {B V : Polynomial K} {r : I → K} {F : Decoders}
namespace Chord
theorem pin_profile71 (h : Chord r g t B V F a w)
    (hmass : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hl : 137259514797812248 ≤ t.card)
    (hi : Pin71.Impossible K p) {m M E H e q : ℕ} (hM : 0 < M)
    (hc : Pin71.Profile 2130706433 Box71.fieldSize73 Box71.listSize73 262144
      B.natDegree 178469 (131071+B.natDegree-a) m M E H e q) : False := by
  obtain ⟨u,hu,he⟩ := Finset.exists_subset_card_eq (show 137259514797812246 ≤ t.card by omega)
  obtain ⟨U,ht⟩ := h.packets71 hmass hu
  have hv : Fintype.card K = Box71.fieldSize73 := Sol1.C64.native_field_card
  have hm : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hT : u.Nonempty := Finset.card_pos.mp (by omega)
  have hq : Pin71.Profile p (Fintype.card K) u.card arena.card
      (primary B V F w).D.natDegree 178469 (131071+B.natDegree-a) m M E H e q := by
    rw [size_arena,hv,he]
    exact hc
  exact hi ht (h.primary_works hu) (h.secondary_works hu) h.sep
    h.primary_fast h.secondary_fast hm hM hT hq
theorem pin_denied71 (h : Chord r g t B V F a w) (hl : 137259514797812248 ≤ t.card)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hi : Pin71.Impossible K p) :
    Pin71.Denied B.natDegree a := by
  intro H q hc
  exact h.pin_profile71 hm hl hi (by decide : 0 < 41) hc
theorem pin_upper71 (h : Chord r g t B V F a w) (hl : 137259514797812248 ≤ t.card)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hi : Pin71.Impossible K p) :
    B.natDegree + a ≤ 11304 :=
  Pin71.upper (h.fair_upper71 hl hm) (h.pin_denied71 hl hm hi)
end Chord
end Koala73.Slices.Orbit
end
end

/- PinImpossible71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A k : ℕ} {s S t : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f g : F → F[X]} {c : F}
    {P Q : Post F} {w w' : ℕ}
variable {B : ℕ} {r : Polynomial (Polynomial (Polynomial F))}
variable [Fintype F] [CharP F p] [Fact p.Prime]
theorem impossible : Pin71.Impossible F p := by
  intro S t U g P Q A d m M E H e B ht hp hq hc hF hG hh hM hT h
  obtain ⟨q,hn,hm,hf,hz,hr,ho⟩ := generate_contacts (m:=m) (M:=M) (E:=E) (H:=H)
    ht hp hq hc hF hG (by rw [hh]; exact h.available) (by rw [hh]; exact h.adequate)
    h.live hT hh h.base
  have hpay : Fee A d (tollRate M B (A-d)) t.card S U q := by
    apply fee_all _ hn
    · intro b he hi hy hZ
      obtain ⟨r,rfl⟩ := he
      intro t' g' h₁ h₂ h₃
      exact fee_prime h hp hq hc hh ht.deg hn hm hf (highZ_le.mpr hz) (ho b r rfl)
        hi hy hZ h₁ h₂ h₃
    unfold tollRate
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  exact h.tight.not_ge ((hpay ht hr le_rfl).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (highZ_le.mpr hz)) (Nat.mul_le_mul_right _ hm)))
end Koala73.Polar.Pin71
end
end

/- PinSum71 -/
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
variable {g : Decoders} {t : Finset K} {a : ℕ}
variable {w : K} {B V : Polynomial K} {r : I → K} {F : Decoders}
namespace Chord
theorem pin_sum71 (h : Chord r g t B V F a w) (hl : 137259514797812248 ≤ t.card)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) :
    B.natDegree + a ≤ 11304 :=
  h.pin_upper71 hl hm Pin71.impossible
end Chord
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
namespace Koala73.Slab71
open Filtration
def columnC (v : ℕ) := (((2*v+21)*v+66)*v+72)/72
def columnK (v : ℕ) :=
  ((((11*v+118)*v+384)*v+314+54*((v+1)%2)+32*((2*v+2)%3))*v+64)/864

theorem columnC_ok :
    allNat (fun v => U 3 (v+1) == U 3 v + columnC v) 3301 = true := by decide +kernel

theorem columnK_ok :
    allNat (fun v => V 1 v + V 2 (v-5) + V 3 (v-5) ==
      V 1 (v-3) + V 2 (v-2) + V 3 (v-6) + columnK v) 3301 = true := by decide +kernel

theorem top3 (B v : ℕ) (hv : v ≤ B+1) :
    tower U V 3 B 3 0 v =
      ↑((B+1)*U 3 v) - (V 1 (v-1) : ℤ) - V 1 (v-2) - V 1 (v-3) +
        V 2 (v-3) + V 2 (v-4) + V 2 (v-5) - V 3 (v-6) := by
  have cut (i n : ℕ) (hi : 0 < i) (hn : n ≤ B+1) :
      V i (n-(B+1)*i) = 0 := by
    rw [Nat.sub_eq_zero_of_le (hn.trans (Nat.le_mul_of_pos_right _ hi))]
    simp only [V,if_pos (Nat.zero_le 6000)]
    split <;> rfl
  simp (disch := omega) only [tower,cut]
  norm_num [Nat.sub_sub]
  ring

def scanWide (B W : ℕ) :=
  if W ≤ B then (B+1)*columnC W - columnK W else scan U V 3 B W

theorem scanWide_eq (B W : ℕ) (hw : W ≤ 3300) : scanWide B W = scan U V 3 B W := by
  unfold scanWide
  split
  · have hC := beq_iff_eq.mp (allNat_get columnC_ok W (by omega))
    have hK := beq_iff_eq.mp (allNat_get columnK_ok W (by omega))
    rw [scan,top3 B (W+1) (by omega),top3 B W (by omega)]
    rw [hC,Nat.mul_add,Nat.add_sub_cancel,
        show W+1-2 = W-1 by omega,show W+1-3 = W-2 by omega,
        show W+1-4 = W-3 by omega,show W+1-5 = W-4 by omega,
        show W+1-6 = W-5 by omega]
    omega
  · rfl

def layersWide (B w q M : ℕ) :=
  sumNat (fun j => if (j+1)*w ≤ 3300 ∧ (j+1)*q ≤ B
    then scanWide (B-(j+1)*q) (3300-(j+1)*w) else 0) M

theorem layersWide_eq (B w q M : ℕ) :
    layers U V 3 3300 B w q M = layersWide B w q M := by
  rw [layers,layersWide,sumNat_eq,sumNat_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [cells,scanWide_eq _ _ (by omega)]
end Koala73.Slab71
end

/- RestSum71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 37000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71
open Finset Filtration Geometry Slab71
def room (w q : ℕ) :=
  if w≤3300 ∧ q≤7649 then srcCost 3 (3300-w) (7649-q) 1 0 else 0
def width (t w k z j : ℕ) := (j+1-t)*w+(j+1-k)*z
def cost (t w q k z y j : ℕ) := room (width t w k z j) (width t q k y j)
def rows (t w q k z y M : ℕ) :=
  sumNat (fun j =>
    let a := width t w k z j
    let b := width t q k y j
    if a≤3300 ∧ b≤7649 then scanWide (7649-b) (3300-a) else 0) M
theorem rows_eq (t w q k z y M : ℕ) :
    rows t w q k z y M = ∑ j ∈ range M, cost t w q k z y j := by
  rw [rows,sumNat_eq]
  apply sum_congr rfl
  intro i _
  dsimp only [cost,room]
  rw [scanWide_eq _ _ (by omega),scan_correct valid passes (by omega)]
end Koala73.Rest71
end
end

/- RestDivision71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 38000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration Slab71
open Slices Slices.Orbit Filtration.Third71
open scoped Polynomial Classical
abbrev Points := Set (Fin (3+1) → Generic)
structure Cut (S T : Points) (t w q : ℕ) (h : Forms) : Prop where
  block : Block t S h
  wt : w ≤ weightedTotalDegree Fin.val h
  degree : q ≤ h.totalDegree
  sub : T ⊆ S
  avoids : ∀ x ∈ T, eval x h ≠ 0
variable {S T : Points} {t w q j k z y : ℕ} {h p v : Forms}
theorem remove_nonzero {m : ℕ} {f : Forms} {y : Fin (3+1) → Generic} (hv : eval y v≠0) (hf : v*f ∈ thick y m) :
    f ∈ thick y m := by
  induction m with
  | zero => exact in_thick.mpr (fun _ h => False.elim ((Nat.not_lt_zero _) h))
  | succ m ih =>
    have hg := ih (thick_anti y (Nat.le_succ _) hf)
    have he : C (eval y v) - v ∈ thick y 1 := by
      rw [thick_one,aeval_eq_eval,map_sub,eval_C,sub_self]
    have hh := thick_mul he hg
    rw [Nat.add_comm 1 m,sub_mul] at hh
    have hs : C (eval y v)*f ∈ thick y (m+1) :=
      by simpa only [sub_add_cancel] using Ideal.add_mem _ hh hf
    have hs' := Ideal.mul_mem_left (thick y (m+1)) (C (eval y v)⁻¹) hs
    rwa [← mul_assoc, ← map_mul,inv_mul_cancel₀ hv,map_one,one_mul] at hs'
theorem Cut.divide (hc : Cut S T t w q h) (hj : j < 2130706433)
    (hp : p ≠ 0) (hb : cap 3300 7649 p) (hv : ∀ x ∈ S, p ∈ thick x (j+1)) :
    ∃ f : Forms, f ≠ 0 ∧ p = h^(j+1-t)*f ∧
      cap (3300-(j+1-t)*w) (7649-(j+1-t)*q) f ∧
      ∀ x ∈ T, f ∈ thick x (j+1) := by
  obtain ⟨f,rfl⟩ := hc.block.2 j hj p ⟨hb.1.mono (by decide),hb.2⟩ hv
  have hf := right_ne_zero_of_mul hp
  refine ⟨f,hf,rfl,?_,?_⟩
  · obtain ⟨hd,hw⟩ := hb
    have hd' := Nat.mul_le_mul_left (j+1-t) (hc.degree.trans (degree_le (Loom.highest _ _)))
    have hw' := Nat.mul_le_mul_left (j+1-t) hc.wt
    rw [←Loom.cap_equiv,Loom.weight_mul _ (pow_ne_zero _ hc.block.1) hf,
      weight_pow _ hc.block.1] at hd hw
    exact ⟨Loom.cap_equiv.mp (by omega),Loom.cap_equiv.mp (by omega)⟩
  intro x hx
  exact remove_nonzero (y:=x) (v:=h^(j+1-t)) (by rw [map_pow];exact pow_ne_zero _ (hc.avoids x hx))
    (hv x (hc.sub hx))
theorem Cut.both (hc : Cut S T t w q h) (hj : j < 2130706433)
    (hh : Block k T v)
    (hb : cap 3300 7649 p) (hv : ∀ x ∈ S, p ∈ thick x (j+1)) :
    h^(j+1-t) * v^(j+1-k) ∣ p := by
  by_cases hp : p = 0
  · rw [hp]; exact dvd_zero _
  obtain ⟨f,_,he,hd,ho⟩ := hc.divide hj hp hb hv
  rw [he]
  exact mul_dvd_mul_left _ (hh.2 j hj f
    ⟨hd.1.mono (by omega),hd.2.mono (by omega)⟩ ho)
end Koala73.Rest71
end
end

/- RestRank71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration Slab71 Module
open Slices Slices.Orbit Filtration.Third71
open scoped Polynomial Classical
variable {S T : Points} {t w q j k z y : ℕ} {h p v : Forms}
theorem weight {u : Fin (3+1) → ℕ}
    (hh : h ≠ 0) (hv : v ≠ 0) (hw : w ≤ weightedTotalDegree u h)
    (hz : z ≤ weightedTotalDegree u v) :
    width t w k z j ≤ weightedTotalDegree u (h^(j+1-t)*v^(j+1-k)) := by
  rw [Loom.weight_mul _ (pow_ne_zero _ hh) (pow_ne_zero _ hv),weight_pow _ hh,weight_pow _ hv]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hw) (Nat.mul_le_mul_left _ hz)
attribute [local irreducible] srcCost
theorem Cut.rank (hc : Cut S T t w q h) (hj : j < 2130706433)
    (hh : Block k T v) (hz : z ≤ weightedTotalDegree Fin.val v) (hy : y ≤ v.totalDegree)
    {L : Submodule Generic Forms} (hl : ∀ p ∈ L, cap 3300 7649 p ∧ ∀ x ∈ S, p ∈ thick x (j+1)) :
    finrank Generic L ≤ cost t w q k z y j := by
  have hr := power_rank (U:=L) (r:=1)
    (mul_ne_zero (pow_ne_zero (j+1-t) hc.block.1) (pow_ne_zero (j+1-k) hh.1))
    (weight hc.block.1 hh.1 hc.wt hz)
    (weight hc.block.1 hh.1 (hc.degree.trans (degree_le (Loom.highest _ _)))
      (hy.trans (degree_le (Loom.highest _ _))))
    (W:=3300) (B:=7649) (fun p hp => ⟨(hl _ hp).1,by
      rw [pow_one]; exact hc.both hj hh (hl _ hp).1 (hl _ hp).2⟩)
  simpa only [Filtration.volume,one_mul,cost,room] using hr
theorem trivial_block (T : Points) : Block 0 T (1 : Forms) := by
  refine ⟨one_ne_zero,?_⟩
  intros
  rw [one_pow]
  exact one_dvd _
end Koala73.Rest71
end
end

/- DuneForce71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Dune71
namespace Weights
variable (W : Weights c j w P L)
def law_dune71 (hp : 0 < W.total) (ha : ∀ z ∈ c, 1000 * W.m z ≤ W.total) : Law c where
  wt z := W.m z / W.total
  nonneg z hz := div_nonneg (W.pos z hz) hp.le
  atom z hz := (div_le_iff₀ hp).mpr (by linarith [ha z hz])
  mass := by
    simp only [div_eq_mul_inv,←sum_mul]
    exact mul_inv_cancel₀ hp.ne'
theorem expect_cut_dune71 (hp : 0 < W.total) (ha : ∀ z ∈ c, 1000 * W.m z ≤ W.total)
    {g : R} {n : ℕ} (hg : g ∉ P) (hc : WeightCap w n g)
    (t : «Z» → ℕ) (ht : ∀ z ∈ c, t z ≤ L) (hv : ∀ z ∈ c, g ∈ thick (j z) (t z)) :
    (W.law_dune71 hp ha).expect (fun z => (t z : ℚ)) * W.total ≤ n+1 := by
  rw [Law.expect,sum_mul]
  refine le_trans (le_of_eq ?_) (W.cut hg hc t ht hv)
  apply sum_congr rfl
  intro z _
  change W.m z / W.total * (t z : ℚ) * W.total = _
  field_simp
theorem fit_dune71 {a m n q : ℕ} {u M : ℚ} (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (hq : q ≤ 262144) (ht : 234500*(a : ℚ) ≤ M) (hu : 0 ≤ u)
    (he : u*M ≤ ↑(q*m + Window.spanCost q*n)+1) :
    u/262144 ≤ 559/1000 * ((q : ℚ)/262144)^2 + 5/100000 := by
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hh : 4*(q*m + Window.spanCost q*n) ≤ 4*(262144*(10*a))+ q*q*(2*a) := by
    rw [mul_add,← mul_assoc 4 (Window.spanCost q),mul_comm 4 (Window.spanCost q)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
      (Nat.mul_le_mul (Window.span_le q) hn)
  have hh' : 4*((q : ℚ)*m + Window.spanCost q*(n : ℚ)) ≤
      4*(262144*(10*(a : ℚ)))+ (q : ℚ)*q*(2*a) := by exact_mod_cast hh
  push_cast at he
  apply (mul_le_mul_iff_right₀ (show 0 < (a : ℚ) by positivity)).mp
  linarith only [ha',hh',he,mul_le_mul_of_nonneg_left ht hu,
    mul_nonneg (Nat.cast_nonneg (α := ℚ) a) (sq_nonneg (q : ℚ))]
end Weights
end Koala73.Geometry
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Dune71 Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem Weights.contradiction_dune71 (W : Weights c j w P 262144) (h : Codes c S A)
    (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (htot : 234500*(a : ℚ) ≤ W.total) (ha' : ∀ z ∈ c, 1000 * W.m z ≤ W.total)
    (v r : ι → k) (hv : Function.Injective v) (hv' : ∀ i ∈ S, v i ≠ 0)
    (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests 131247 v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ 131247, WeightCap w (m+l*n) (G l)) : False := by
  have hp : 0 < W.total := lt_of_lt_of_le (by positivity) htot
  let D := W.law_dune71 hp ha'
  apply Dune71.force h D
  intro z hz T ht e hs he'
  obtain ⟨g,hg',hc',ho⟩ := test_weight v r hv hv' hb hon he hc hg ht hs hz he'
  have hq : e ≤ 262144 := by have := (card_le_card ht).trans_eq h.size; omega
  let t (y : «Z») := e - (T \ A y).card
  have hd : 0 ≤ D.expect (fun y => (t y : ℚ)) :=
    sum_nonneg fun i hi => mul_nonneg (D.nonneg i hi) (Nat.cast_nonneg _)
  exact fit_dune71 ha hm hn hq htot hd (W.expect_cut_dune71 hp ha' hg' hc' t
    (fun y _ => (Nat.sub_le _ _).trans hq) ho)
end Koala73.Geometry
end
end

/- SoundingsWronskian71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala73.Soundings71
open Polynomial Finset Differential
open scoped Differential Classical
variable {F ι : Type*} [Field F] [Differential F]
variable {v : ι → F} {T : Finset ι} {p : Polynomial F} {m n : ℕ}
variable {M : ℕ → ι → F}
def drop (p : Polynomial F) := mapCoeffs p - derivative p
theorem drop_eval {x : F} (hx : x′ = -1) (p : Polynomial F) :
    (eval x p)′ = eval x (drop p) := by
  have he := deriv_aeval_eq x p
  rw [hx,mul_neg_one] at he
  simpa [drop,sub_eq_add_neg,aeval_def,eval₂_at_apply] using he
theorem drop_smaller (hp : p.Monic) (hn : drop p ≠ 0) :
    (drop p).natDegree < p.natDegree := by
  by_contra! he
  apply leadingCoeff_ne_zero.mpr hn
  change (drop p).coeff (drop p).natDegree = 0
  generalize (drop p).natDegree = n at *
  rw [drop,coeff_sub,coeff_mapCoeffs,coeff_derivative,coeff_eq_zero_of_natDegree_lt (show p.natDegree < n+1 by omega)]
  rcases he.eq_or_lt with h|h
  · rw [←h,hp.coeff_natDegree];simp
  rw [coeff_eq_zero_of_natDegree_lt h]
  simp
def annihilates (T : Finset ι) (M : ℕ → ι → F) (v : ι → F) (p : Polynomial F) (m : ℕ) : Prop :=
  ∀ i < m, ∑ x ∈ T, M i x * eval (v x) p = 0
theorem normalize (h : annihilates T M v p m) :
    annihilates T M v (p * C p.leadingCoeff⁻¹) m := by
  intro i hi
  simp only [eval_mul,eval_C,← mul_assoc,← sum_mul,h i hi,zero_mul]
end Koala73.Soundings71
end
end

/- SoundingsKernel71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Soundings71
open Polynomial Finset Differential Matrix
open scoped Differential Classical
variable {F ι : Type*} [Field F]
variable {v : ι → F} {T : Finset ι} {p : Polynomial F} {m n : ℕ}
variable {M : ℕ → ι → F}
def rows (n : ℕ) (T : Finset ι) (M : ℕ → ι → F) (v : ι → F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => ∑ x ∈ T, M i x * v x ^ j.val
theorem singular (hn : 0 < n) (he : (rows n T M v).det = 0) :
    ∃ p : Polynomial F, p ≠ 0 ∧ p.natDegree < n ∧ annihilates T M v p n := by
  obtain ⟨a,ha,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let p := ∑ i : Fin n, monomial i.val (a i)
  have cf (j : ℕ) : p.coeff j = ∑ i : Fin n, if i.val = j then a i else 0 := by
    simp only [p,finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
  refine ⟨p,?_,?_,?_⟩
  · intro hz
    apply ha
    ext i
    have h := cf i.val
    rw [hz,coeff_zero] at h
    simpa [Fin.val_inj] using h.symm
  · have hh : p.natDegree ≤ n-1 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [cf]
      exact sum_eq_zero fun i _ => ite_eq_right (by omega)
    omega
  intro i hi
  have h := congrFun hk ⟨i,hi⟩
  rw [Matrix.mulVec,dotProduct] at h
  simp only [rows,of_apply,sum_mul,Pi.zero_apply] at h
  rw [sum_comm] at h
  rw [← h]
  apply sum_congr rfl
  intro x hx
  simp only [p,eval_finsetSum,eval_monomial,mul_sum]
  apply sum_congr rfl
  intro j _
  ring
variable [Differential F]
end Koala73.Soundings71
end
end

/- SoundingsFlat71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Soundings71
open Polynomial Finset Differential
open scoped Differential Classical
variable {F : Type*} [Field F] [Differential F]
variable {p q : Polynomial F} {m : ℕ} {x : F}
def flat (p : Polynomial F) := mapCoeffs p = 0
namespace flat
theorem mul (hp : flat p) (hq : flat q) : flat (p*q) := by
  unfold flat at *
  rw [Derivation.leibniz,hp,hq,smul_zero,smul_zero,add_zero]
theorem sub (hp : flat p) (hq : flat q) : flat (p-q) := by
  unfold flat at *
  rw [map_sub,hp,hq,sub_zero]
theorem diff (hp : flat p) : flat (derivative p) := by
  unfold flat at *
  ext i
  have he := congrArg (fun r : Polynomial F => r.coeff (i+1)) hp
  simp only [coeff_mapCoeffs,coeff_zero] at he
  rw [coeff_mapCoeffs,coeff_derivative,Derivation.leibniz,he]
  simp
theorem step (hp : flat p) (hx : x′ = 1) :
    (eval x p)′ = eval x (derivative p) := by
  have he := deriv_aeval_eq x p
  rw [show mapCoeffs p = 0 from hp,hx,map_zero,zero_add,mul_one] at he
  simpa [aeval_def,eval₂_at_apply] using he
theorem nilpotent (hp : flat p) (hx : x′ = 1) (hd : p.natDegree < m) :
    (Differential.deriv : F → F)^[m] (eval x p) = 0 := by
  induction m generalizing p with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply,hp.step hx]
    by_cases he : p.natDegree = 0
    · rw [derivative_of_natDegree_zero he,eval_zero]
      exact Function.iterate_fixed (map_zero Differential.deriv) m
    exact ih hp.diff (by have := natDegree_derivative_lt he;omega)
theorem inject (hp : flat p) (hx : x′ = 1) (hd : p.natDegree < m)
    (hc : ∀ i : ℕ, 0 < i → i < m → (i:F) ≠ 0) (hz : eval x p = 0) : p = 0 := by
  induction m generalizing p with
  | zero => omega
  | succ m ih =>
    by_cases he : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero he] at hz ⊢
      rw [eval_C] at hz
      rw [hz,map_zero]
    have ht := ih hp.diff (by have := natDegree_derivative_lt he;omega)
      (fun i hi h => hc i hi (by omega)) (by rw [←hp.step hx,hz,map_zero])
    have hh := congrArg (fun r : Polynomial F => r.coeff (p.natDegree-1)) ht
    simp only [coeff_derivative,coeff_zero] at hh
    have hm : p.natDegree-1+1 = p.natDegree := by omega
    rw [←Nat.cast_succ,Nat.succ_eq_add_one,hm] at hh
    by_contra hn
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hn) (hc _ (by omega) hd) hh
end flat
end Koala73.Soundings71
end
end

/- SoundingsSum71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Koala73.Soundings71
open Polynomial Finset Differential
open scoped Differential Classical
variable {F ι : Type*} [Field F] [DecidableEq ι]
variable {v u : ι → F} {x : F} {T : Finset ι}
def numerator (T : Finset ι) (v u : ι → F) (x : F) : Polynomial F :=
  ∑ i ∈ T, C (u i) * ∏ j ∈ T.erase i, (C (v j+x) - Polynomial.X)
theorem numerator_degree (h : 0 < T.card) : (numerator T v u x).natDegree < T.card := by
  suffices h' : (numerator T v u x).natDegree ≤ T.card-1 by omega
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply (natDegree_mul_le ..).trans
  rw [natDegree_C,zero_add]
  apply (natDegree_prod_le ..).trans
  apply le_trans (sum_le_sum (g:=fun _ => 1) ?_)
  · rw [sum_const,card_erase_of_mem hi,smul_eq_mul,mul_one]
  intro j _
  exact (natDegree_sub_le ..).trans (by simp)
theorem numerator_nonzero (x : F) (hv : Function.Injective v) (hu : ∃ i ∈ T, u i ≠ 0) :
    numerator T v u x ≠ 0 := by
  obtain ⟨i,hi,hn⟩ := hu
  intro hz
  have he := congrArg (eval (v i + x)) hz
  simp only [numerator,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X,eval_zero] at he
  rw [sum_eq_single_of_mem i hi] at he
  · exact mul_ne_zero hn (prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun hh => (mem_erase.mp hj).1 (hv (add_right_cancel hh))) he
  intro j hj hj'
  rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj',hi⟩) (by simp),mul_zero]
theorem numerator_read (x : F) (hv : ∀ i ∈ T, v i ≠ 0) :
    eval x (numerator T v u x) = (∏ i ∈ T, v i) * ∑ i ∈ T, u i * (v i)⁻¹ := by
  simp only [numerator,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X,add_sub_cancel_right,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [←mul_prod_erase T v hi]
  have h := hv i hi
  field_simp
variable [Differential F]
theorem numerator_flat (hx : x′ = 1) (hv : ∀ i ∈ T, (v i)′ = -1)
    (hu : ∀ i ∈ T, (u i)′ = 0) : flat (numerator T v u x) := by
  have hall (s : Finset ι) (hs : s ⊆ T) : flat (∏ j ∈ s, (C (v j+x) - Polynomial.X)) := by
    induction s using Finset.induction_on with
    | empty => simp [flat]
    | @insert j s hj ih =>
      rw [prod_insert hj]
      apply flat.mul _ (ih ((subset_insert _ _).trans hs))
      simp [flat,hv j (hs (mem_insert_self j s)),hx]
  unfold numerator flat
  rw [map_sum]
  exact sum_eq_zero fun i hi => flat.mul (by simp [flat,hu i hi]) (hall _ (erase_subset i T))
end Koala73.Soundings71
end
end

/- SoundingsQuotient71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Koala73.Soundings71
open Polynomial Finset Differential
open scoped Differential Classical
variable {F ι : Type*} [Field F] [Differential F] [DecidableEq ι]
variable {v u r : ι → F} {x g : F} {T : Finset ι} {n : ℕ}
structure Fraction (x g : F) (n : ℕ) where
  P : Polynomial F
  Q : Polynomial F
  lowP : P.natDegree < n
  lowQ : Q.natDegree < n
  flatP : flat P
  flatQ : flat Q
  denom : eval x Q ≠ 0
  eq : g * eval x Q = eval x P
theorem quotient (hx : x′ = 1) (hv : ∀ i ∈ T, (v i)′ = -1)
    (hi : Function.Injective v) (hn : ∀ i ∈ T, v i ≠ 0)
    (hchar : ∀ i : ℕ, 0 < i → i < T.card → (i:F) ≠ 0)
    (hu : ∀ i ∈ T, (u i)′ = 0) (hu' : ∃ i ∈ T, u i ≠ 0)
    (hr : ∀ i ∈ T, (r i)′ = 0)
    (he : ∑ i ∈ T, (v i)⁻¹ * (g-r i) * u i = 0) :
    Nonempty (Fraction x g T.card) := by
  have ht : 0 < T.card := by obtain ⟨i,hi,_⟩ := hu'; exact card_pos.mpr ⟨i,hi⟩
  have hf := numerator_flat hx hv hu
  let a := fun i => u i * r i
  have ha (i : ι) (h : i ∈ T) : (a i)′ = 0 := by
    unfold a
    rw [Derivation.leibniz,hu i h,hr i h,smul_zero,smul_zero,zero_add]
  refine ⟨⟨numerator T v a x,numerator T v u x,numerator_degree ht,numerator_degree ht,
    numerator_flat hx hv ha,hf,?_,?_⟩⟩
  · exact fun hz => numerator_nonzero x hi hu' (hf.inject hx (numerator_degree ht) hchar hz)
  rw [numerator_read x hn,numerator_read x hn,mul_left_comm]
  apply congrArg (_ * ·)
  apply sub_eq_zero.mp
  rw [mul_sum,←sum_sub_distrib,←he]
  apply sum_congr rfl
  intro i _
  unfold a
  ring
end Koala73.Soundings71
end
end

/- SoundingsSlope71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Koala73.Soundings71
open Polynomial Finset Differential
open scoped Differential Classical
variable {F : Type*} [Field F] [Differential F]
variable {x g : F} {n : ℕ}
namespace Fraction
variable (f : Fraction x g n)
def slope (hx : x′ = 1) (f : Fraction x g n) : Fraction x g′ (2*n) where
  P := derivative f.P * f.Q - f.P * derivative f.Q
  Q := f.Q * f.Q
  lowP := by
    apply lt_of_le_of_lt (natDegree_sub_le ..)
    apply max_lt
    · apply lt_of_le_of_lt (natDegree_mul_le ..)
      have := natDegree_derivative_le f.P
      have := f.lowQ
      have := f.lowP
      omega
    apply lt_of_le_of_lt (natDegree_mul_le ..)
    have := natDegree_derivative_le f.Q
    have := f.lowQ
    have := f.lowP
    omega
  lowQ := (natDegree_mul_le ..).trans_lt (by have := f.lowQ;omega)
  flatP := (f.flatP.diff.mul f.flatQ).sub (f.flatP.mul f.flatQ.diff)
  flatQ := f.flatQ.mul f.flatQ
  denom := by rw [eval_mul];exact mul_ne_zero f.denom f.denom
  eq := by
    have h := congrArg (fun z : F => z′) f.eq
    change Differential.deriv (_*_) = Differential.deriv _ at h
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,f.flatP.step hx,f.flatQ.step hx] at h
    rw [eval_mul,eval_sub,eval_mul,eval_mul,←f.eq,←h]
    ring
end Fraction
end Koala73.Soundings71
end
end

/- SoundingsPole71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Koala73.Soundings71
open Polynomial Finset Differential
open scoped Differential Classical
variable {F : Type*} [Field F] [Differential F]
structure Pole (F : Type*) [Field F] [Differential F] where
  res : F → F
  mul : ∀ {u v : F}, u ≠ 0 → v ≠ 0 → res (u*v) = res u + res v
  step : ∀ {u : F}, u ≠ 0 → res u ≠ 0 → u′ ≠ 0 ∧ res u′ = res u - 2
namespace Pole
variable (V : Pole F) {x g u : F} {n : ℕ}
theorem even (hn : (Differential.deriv : F → F)^[n] u = 0) (hu : u ≠ 0) :
    ∃ j : ℕ, j < n ∧ V.res u = 2*(j:F) := by
  induction n generalizing u with
  | zero => exact (hu hn).elim
  | succ n ih =>
    by_cases hz : V.res u = 0
    · exact ⟨0,by omega,by simp [hz]⟩
    have hs := V.step hu hz
    rw [Function.iterate_succ_apply] at hn
    obtain ⟨j,hj,he⟩ := ih hn hs.1
    refine ⟨j+1,by omega,?_⟩
    rw [hs.2] at he
    rw [Nat.cast_add,Nat.cast_one,←sub_add_cancel (V.res u) 2,he]
    ring
theorem excluded (hx : x′ = 1) (hchar : ∀ i : ℕ, 0 < i → i ≤ 2*n → (i:F) ≠ 0)
    (hg : g ≠ 0) (ho : V.res g = -1) (f : Fraction x g n) : False := by
  have hp : eval x f.P ≠ 0 := by rw [←f.eq];exact mul_ne_zero hg f.denom
  obtain ⟨i,hi,hi'⟩ := V.even (f.flatP.nilpotent hx f.lowP) hp
  obtain ⟨j,hj,hj'⟩ := V.even (f.flatQ.nilpotent hx f.lowQ) f.denom
  rw [←f.eq,V.mul hg f.denom,ho,hj'] at hi'
  by_cases hs : i < j
  · apply hchar (2*j-(2*i+1)) (by omega) (by omega)
    rw [Nat.cast_sub (by omega)]
    push_cast
    linear_combination hi'
  apply hchar (2*i+1-2*j) (by omega) (by omega)
  rw [Nat.cast_sub (by omega)]
  push_cast
  linear_combination -hi'
theorem third (hx : x′ = 1) (hchar : ∀ i : ℕ, 0 < i → i ≤ 16*n → (i:F) ≠ 0)
    (hg : ((g′)′)′ ≠ 0) (ho : V.res ((g′)′)′ = -1)
    (h : Nonempty (Fraction x g n)) : False := by
  obtain ⟨f⟩ := h
  exact V.excluded hx (fun i hi h' => hchar i hi (by omega)) hg ho
    (Fraction.slope hx (Fraction.slope hx (Fraction.slope hx f)))
end Pole
end Koala73.Soundings71
end
end

/- SoundingsChart71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala73.Soundings71
open Differential
open scoped Differential Classical
variable {F : Type*} [Field F] [Differential F]
structure Chart (F : Type*) [Field F] [Differential F] where
  A : F
  ne : A ≠ 0
  unit : F → Prop
  one : unit 1
  nonzero : ∀ {x}, unit x → x ≠ 0
  mul : ∀ {x y}, unit x → unit y → unit (x*y)
  inv : ∀ {x}, unit x → unit x⁻¹
  power : ∀ k : ℤ, unit (A^k) → k = 0
  cover : ∀ z : F, z ≠ 0 → ∃ k : ℤ, ∃ u, unit u ∧ z = A^k * u
  shift : ∀ k : ℤ, (k : F) ≠ 0 → ∀ u, unit u → unit ((k:F)*A*A′*u + A^2*u′)
namespace Chart
variable (V : Chart F) {x y : F}
theorem some_order (x : F) : ∃ k : ℤ, x ≠ 0 → ∃ u, V.unit u ∧ x = V.A^k * u := by
  by_cases hx : x = 0
  · exact ⟨0,fun h => (h hx).elim⟩
  obtain ⟨k,hk⟩ := V.cover x hx
  exact ⟨k,fun _ => hk⟩
def ord (x : F) := Classical.choose (V.some_order x)
theorem decomp (hx : x ≠ 0) : ∃ u, V.unit u ∧ x = V.A^(V.ord x)*u :=
  Classical.choose_spec (V.some_order x) hx
theorem exact_order (k : ℤ) (hu : V.unit y) (he : x = V.A^k*y) :
    V.ord x = k := by
  have hx : x ≠ 0 := he.symm ▸ mul_ne_zero (zpow_ne_zero k V.ne) (V.nonzero hu)
  obtain ⟨u,hu',hr⟩ := V.decomp hx
  apply sub_eq_zero.mp
  apply V.power
  have hh : V.A^(V.ord x-k) = y*u⁻¹ := by
    rw [zpow_sub₀ V.ne]
    have hm := V.nonzero hu'
    have hne := zpow_ne_zero k V.ne
    field_simp
    linear_combination he - hr
  rw [hh]
  exact V.mul hu (V.inv hu')
theorem add_order (hx : x ≠ 0) (hy : y ≠ 0) :
    V.ord (x*y) = V.ord x + V.ord y := by
  obtain ⟨u,hu,hu'⟩ := V.decomp hx
  obtain ⟨v,hv,hv'⟩ := V.decomp hy
  apply V.exact_order _ (V.mul hu hv)
  rw [zpow_add₀ V.ne]
  exact (congrArg₂ (·*·) hu' hv').trans (mul_mul_mul_comm ..)
theorem lower (hx : x ≠ 0) (hk : (V.ord x : F) ≠ 0) :
    x′ ≠ 0 ∧ V.ord x′ = V.ord x - 2 := by
  obtain ⟨u,hu,hu'⟩ := V.decomp hx
  have hs := V.shift _ hk u hu
  have he : x′ = V.A^(V.ord x-2)*((V.ord x : F)*V.A*(V.A)′*u + V.A^2*u′) := by
    conv => lhs; rw [hu']
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_zpow,zsmul_eq_mul,smul_eq_mul]
    rw [zpow_sub₀ V.ne,zpow_sub₀ V.ne,zpow_one,zpow_ofNat]
    have hn := V.ne
    field_simp
    ring
  exact ⟨he.symm ▸ mul_ne_zero (zpow_ne_zero _ V.ne) (V.nonzero hs),V.exact_order _ hs he⟩
def pole : Pole F where
  res x := (V.ord x : F)
  mul := fun hx hy => by rw [V.add_order hx hy,Int.cast_add]
  step := fun hx hk => by
    obtain ⟨hn,he⟩ := V.lower hx hk
    exact ⟨hn,by rw [he,Int.cast_sub,Int.cast_ofNat]⟩
theorem simple (h : V.unit (V.A*x)) : x ≠ 0 ∧ V.pole.res x = -1 := by
  have hn := right_ne_zero_of_mul (V.nonzero h)
  have he := V.exact_order (x:=x) (-1) h (by rw [zpow_neg_one,inv_mul_cancel_left₀ V.ne])
  exact ⟨hn,by change (V.ord x:F) = -1;rw [he];simp⟩
end Chart
end Koala73.Soundings71
end
end
