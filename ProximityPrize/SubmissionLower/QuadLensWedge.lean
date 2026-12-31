import ProximityPrize.SubmissionLower.QuadJetAltitude
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadLensFirm
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Nilpotent
import ProximityPrize.SubmissionLower.QuadFreezeBudget
import ProximityPrize.SubmissionLower.QuadLoomSmallCenter
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {A B P Q G D : K[X][X]}
  {a b : K} {r q z v : K[X]} {H m w s : ℕ}
  {I : Finset κ} {site val : κ → K} {μ : κ → ℕ} {Γ : Finset ι}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
section
theorem move_coeff (P : K[X][X]) (a b : K) (j : ℕ) :
    (moved a b P).coeff j=taylor a ((taylor (C b) P).coeff j) := by
  rw [moved_def]
  have h := map_taylor P (C b) (taylorAlgHom a).toRingHom
  have h' : (taylorAlgHom a).toRingHom (C b)=C b := taylor_C ..
  rw [h'] at h
  rw [←h,coeff_map];rfl

theorem move_eval (P : K[X][X]) (a b : K) (g : K[X]) :
    (moved a b P).eval (taylor a g-C b)=taylor a (P.eval g) := by
  rw [moved_def,taylor_eval_sub]
  exact eval_map_apply (taylorAlgHom a).toRingHom g

theorem shift_power {e : ℕ} (h : («X»-C a)^e ∣ z) : «X»^e ∣ taylor a z := by
  obtain ⟨f,hf⟩ := h
  exact ⟨taylor a f,by rw [hf,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]⟩

/-- Coefficientwise local order at a station. -/
def Order (F : K[X][X]) (e m : ℕ) : Prop :=
  ∀j:ℕ,«X»^(e+(m-j))∣ F.coeff j

theorem wedge_order {e : ℕ}
    (hz : («X»-C a)^e ∣ z) (hv : («X»-C a)^e ∣ v) (he : C z*Q=C v*P)
    (hA : 0<m → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b P) (m-1+2))
    (hG : 0<m → Koala29.Contact.Syl.ordinary (C «X»*moved a b G-«X»*moved a b Q) (m-1+2)) :
    Order (moved a b (wedge z v A G)) e m := by
  have hz' := shift_power hz
  have hv' := shift_power hv
  have basic (j : ℕ) : «X»^e ∣ (moved a b (wedge z v A G)).coeff j := by
    rw [wedge,map_sub,map_mul,map_mul,moved_cast,moved_cast,coeff_sub,coeff_C_mul,coeff_C_mul]
    exact dvd_sub (dvd_mul_of_dvd_left hz' _) (dvd_mul_of_dvd_left hv' _)
  have hs := congrArg (moved a b) he
  rw [map_mul,map_mul,moved_cast,moved_cast] at hs
  intro j
  by_cases h : m≤j
  · simpa only [Nat.sub_eq_zero_of_le h,add_zero] using basic j
  have eq : C «X»*moved a b (wedge z v A G) =
      C (taylor a z)*(C «X»*moved a b G-«X»*moved a b Q) -
      C (taylor a v)*(C «X»*moved a b A-«X»*moved a b P) := by
    rw [wedge,map_sub,map_mul,map_mul,moved_cast,moved_cast]
    linear_combination «X» * hs
  have h₁ := congrArg (fun f : K[X][X] => f.coeff j) eq
  simp only [coeff_C_mul,coeff_sub] at h₁
  apply (mul_dvd_mul_iff_left (X_ne_zero (R:=K))).mp
  rw [h₁,←pow_succ',show e+(m-j)+1=e+(m-1+2-j) by omega,pow_add]
  have hh (R S : K[X][X]) (hr : Koala29.Contact.Syl.ordinary (C «X»*R-«X»*S) (m-1+2)) :
      «X»^(m-1+2-j)∣«X»*R.coeff j-(«X»*S).coeff j := by
    simpa only [coeff_sub,coeff_C_mul] using hr j
  exact dvd_sub (mul_dvd_mul hz' (hh _ _ (hG (by omega))))
    (mul_dvd_mul hv' (hh _ _ (hA (by omega))))

theorem Order.read {e : ℕ} (h : Order D e m) (g : K[X]) {p : ℕ} (hp : p≤1)
    (hg : «X»^p∣g) : «X»^(e+p*m)∣D.eval g := by
  conv_rhs => rw [as_sum_range_C_mul_X_pow' D (Nat.lt_succ_self D.natDegree),eval_finsetSum]
  refine Finset.dvd_sum fun i _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X]
  apply dvd_trans _ (mul_dvd_mul (h i) (pow_dvd_pow_of_dvd hg i))
  rw [←pow_mul,←pow_add]
  apply pow_dvd_pow
  interval_cases p <;> simp <;> omega

theorem Order.eval₀ {e : ℕ} (h : Order D e m) (g : K[X]) : «X»^e∣D.eval g := by
  simpa using h.read g (show 0≤1 by decide) (by simp)

theorem Order.eval₁ {e : ℕ} (h : Order D e m) {g : K[X]} (hg : «X»∣g) :
    «X»^(e+m)∣D.eval g := by
  simpa using h.read g (show 1≤1 by decide) (by simpa only [pow_one] using hg)

theorem Roof.read (h : Roof H D) {g : K[X]} (hg : g.natDegree ≤ 132162) :
    (D.eval g).natDegree ≤ H := by
  rw [as_sum_range_C_mul_X_pow' D (show D.natDegree<5 by have := h.1;omega),eval_finsetSum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [eval_mul,eval_C,eval_pow,eval_X]
  exact natDegree_mul_le.trans ((Nat.add_le_add_left
    (show (g^i).natDegree ≤ i*132162 by rw [natDegree_pow];exact Nat.mul_le_mul_left _ hg)
    _).trans (h.2 i (Nat.le_of_lt_succ (mem_range.mp hi))))

end
section
def probe (D : K[X][X]) (r q : K[X]) :=
  ∑i∈range 5,D.coeff i * (-r)^i * q^(4-i)

theorem Roof.probe_bound (h : Roof H D) (hr : r.natDegree ≤ 132162+s) (hq : q.natDegree ≤ s) :
    (probe D r q).natDegree ≤ H+4*s := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i≤4 := Nat.le_of_lt_succ (mem_range.mp hi)
  have hd := h.2 i hi'
  refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans ?_)
  rw [natDegree_pow,natDegree_neg,natDegree_pow]
  have ha := Nat.mul_le_mul_left i hr
  have hb := Nat.mul_le_mul_left (4-i) hq
  rw [mul_add] at ha
  have hh : i*s+(4-i)*s = 4*s := by rw [←add_mul,Nat.add_sub_of_le hi']
  omega

private theorem probe_value {L : Type} [Field L] (φ : K[X] →+* L) (hd : D.natDegree≤4)
    (r : K[X]) (hq : φ q≠0) :
    φ (probe D r q) = eval₂ φ (-φ r/φ q) D * (φ q)^4 := by
  conv_rhs => rw [as_sum_range_C_mul_X_pow' D (show D.natDegree<5 by omega),
    eval₂_finsetSum,sum_mul]
  rw [probe,map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [map_mul,map_mul,map_pow,map_pow,map_neg,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,div_pow]
  rw [show (φ q)^4=(φ q)^i*(φ q)^(4-i) by rw [←pow_add,Nat.add_sub_of_le hi']]
  field_simp

theorem probe_shift (hd : D.natDegree≤4) (r : K[X]) (hq : q≠0) (p : K[X]) :
    probe (taylor p D) (r+q*p) q=probe D r q := by
  let φ := algebraMap K[X] (FractionRing K[X])
  have hi := IsFractionRing.injective K[X] (FractionRing K[X])
  have hc : φ q≠0 := (map_ne_zero_iff φ hi).mpr hq
  apply hi
  rw [probe_value φ ((natDegree_taylor ..).le.trans hd) _ hc,probe_value φ hd _ hc,
    taylor_apply,eval₂_comp,eval₂_add,eval₂_X,eval₂_C,map_add,map_mul]
  have he : -(φ r+φ q*φ p)/φ q+φ p = -φ r/φ q := by field_simp;ring
  rw [he]

theorem probe_move (hd : D.natDegree≤4) (r : K[X]) (hq : q≠0) (a b : K) :
    probe (moved a b D) (taylor a (r+q*C b)) (taylor a q) = taylor a (probe D r q) := by
  conv_rhs => rw [←probe_shift hd r hq (C b)]
  rw [probe,probe,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [move_coeff,taylor_mul,taylor_mul,taylor_pow,taylor_pow,map_neg]

theorem Order.probe₀ {e : ℕ} (h : Order D e m) (r q : K[X]) :
    «X»^e ∣ probe D r q := by
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    ((pow_dvd_pow _ (Nat.le_add_right ..)).trans (h i)) _) _

theorem Order.probe₁ {e : ℕ} (h : Order D e m) {r : K[X]} (hr : «X»∣r) (q : K[X]) :
    «X»^(e+m) ∣ probe D r q := by
  refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left ?_ _
  apply dvd_trans _ (mul_dvd_mul (h i) (pow_dvd_pow_of_dvd (dvd_neg.mpr hr) i))
  rw [←pow_add];exact pow_dvd_pow _ (by omega)

def bar (r q : K[X]) := C r + C q * «X»
theorem bar_coprime (hc : IsCoprime q r) : IsCoprime (bar r q) (C q) :=
  ((hc.map C).add_mul_left_right «X»).symm

theorem bar_probe (hd : D.natDegree ≤ 4) (r q : K[X]) :
    bar r q ∣ C q^4 * D - C (probe D r q) := by
  conv_rhs => lhs;rhs;rw [as_sum_range_C_mul_X_pow' D (show D.natDegree<5 by omega)]
  rw [probe,map_sum,Finset.mul_sum,←sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => ?_
  have hi' : i≤4 := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [map_mul,map_mul,map_pow,map_pow,map_neg]
  have hp : C q^4=(C q)^i*(C q)^(4-i) := by rw [←pow_add,Nat.add_sub_of_le hi']
  have hb : bar r q = C q * «X» - (-C r) := by rw [bar,sub_neg_eq_add,add_comm]
  rw [hp,hb]
  convert dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (C q*«X») (-C r) i)
    (C (D.coeff i)*(C q)^(4-i)) using 1
  ring

theorem bar_factor (hd : D.natDegree ≤ 4) (hc : IsCoprime q r)
    (hz : probe D r q=0) : bar r q ∣ D := by
  apply ((bar_coprime hc).pow_right (n:=4)).dvd_of_dvd_mul_left
  simpa only [hz,map_zero,sub_zero] using bar_probe hd r q

end
section
theorem bar_zero (r q : K[X]) (G : K[X][X]) :
    (bar r q * G).coeff 0 = r * G.coeff 0 := by
  rw [bar,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul_zero,mul_zero,add_zero]

theorem bar_next (r q : K[X]) (G : K[X][X]) (j : ℕ) :
    (bar r q * G).coeff (j+1) = r * G.coeff (j+1) + q * G.coeff j := by
  rw [bar,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul]

theorem bar_move (r q : K[X]) (a b : K) :
    moved a b (bar r q) = bar (taylor a (r+q*C b)) (taylor a q) := by
  have hx : moved a b «X» = «X»+C (C b) := by rw [moved_def,map_X,taylor_X]
  rw [bar,map_add,map_mul,moved_cast,moved_cast,hx,bar,map_add,taylor_mul,taylor_C,map_add,map_mul]
  ring

theorem bar_degree (h : q≠0) (r : K[X]) : (bar r q).natDegree = 1 := by
  apply le_antisymm
  · unfold bar; compute_degree
  · apply le_natDegree_of_ne_zero
    rw [bar,coeff_add,coeff_C,coeff_C_mul,coeff_X]
    simp [h]

theorem bar_deg_le (hD : (bar r q*G).natDegree ≤ 4)
    (hq : q≠0) : G.natDegree≤3 := by
  by_cases h : G=0
  · simp [h]
  have hb := bar_degree hq r
  have hn : bar r q ≠ 0 := by intro hh; simp [hh] at hb
  rw [natDegree_mul hn h,hb] at hD
  omega

theorem Order.drop₀ {e : ℕ} (h : Order (bar r q*G) e m) (hr : ¬«X» ∣ r) :
    Order G e m := by
  have hc : IsCoprime «X» r := (prime_X.coprime_iff_not_dvd).mpr hr
  intro j
  induction j with
  | zero =>
    have hh := h 0
    rw [bar_zero] at hh
    exact hc.pow_left.dvd_of_dvd_mul_left hh
  | succ j ih =>
    have hh := h (j+1)
    rw [bar_next] at hh
    apply hc.pow_left.dvd_of_dvd_mul_left
    exact (dvd_add_left (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by omega : e+(m-(j+1))≤e+(m-j))).trans ih) q)).mp hh

theorem Order.drop₁ {e : ℕ} (h : Order (bar r q*G) e m) (hr : «X» ∣ r) (hq : ¬«X» ∣ q) :
    Order G e (m-1) := by
  have hc : IsCoprime «X» q := (prime_X.coprime_iff_not_dvd).mpr hq
  suffices ∀d j:ℕ,G.natDegree<j+d → «X»^(e+(m-1-j)) ∣ G.coeff j by
    exact fun j => this (G.natDegree+1) j (by omega)
  intro d
  induction d with
  | zero =>
    intro j hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree<j)]
    exact dvd_zero _
  | succ d ih =>
    intro j hj
    have hh := h (j+1)
    rw [bar_next,show m-(j+1)=m-1-j by omega] at hh
    have hv := mul_dvd_mul hr (ih (j+1) (by omega))
    rw [←pow_succ'] at hv
    exact hc.pow_left.dvd_of_dvd_mul_left
      ((dvd_add_right ((pow_dvd_pow _ (by omega : e+(m-1-j)≤e+(m-1-(j+1))+1)).trans hv)).mp hh)

theorem Order.quotient {e : ℕ} (h : Order (moved a b (bar r q*G)) e m)
    (hc : IsCoprime q r) (t : Bool) (ht : t=true ↔ (r+q*C b).eval a=0) :
    Order (moved a b G) e (m-t.toNat) := by
  rw [map_mul,bar_move] at h
  cases t
  · refine h.drop₀ (fun hx => ?_)
    have hq : (r+q*C b).eval a=0 := by rwa [X_dvd_iff,taylor_coeff_zero] at hx
    exact Bool.false_ne_true (ht.mpr hq)
  · have he := ht.mp rfl
    apply h.drop₁ (by rw [X_dvd_iff,taylor_coeff_zero,he])
    intro hx
    rw [X_dvd_iff,taylor_coeff_zero] at hx
    rw [eval_add,eval_mul,hx,zero_mul,add_zero] at he
    exact (prime_X_sub_C a).not_unit
      (hc.isUnit_of_dvd' (dvd_iff_isRoot.mpr hx) (dvd_iff_isRoot.mpr he))

end
section
private theorem level_q (h : Roof H (bar r q*G)) (hq : q≠0) (hg : G.natDegree≤3)
    (hr : r.natDegree≤132162+q.natDegree) (hH : 4*132162 + q.natDegree≤H)
    (j : ℕ) (hj : j≤3) : (G.coeff j).natDegree+((j+1)*132162+q.natDegree)≤H := by
  suffices ∀d j:ℕ, j≤3 → 3<j+d →
      (G.coeff j).natDegree+((j+1)*132162+q.natDegree)≤H by
    exact this 4 j hj (by omega)
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    intro i hi hd
    by_cases hg' : G.coeff i=0
    · rw [hg',natDegree_zero];omega
    have hx := h.2 (i+1) (by omega)
    have he : q*G.coeff i = (bar r q*G).coeff (i+1)-r*G.coeff (i+1) := by
      rw [bar_next,add_sub_cancel_left]
    have hp := natDegree_sub_le ((bar r q*G).coeff (i+1)) (r*G.coeff (i+1))
    rw [←he,natDegree_mul hq hg'] at hp
    by_cases hy : G.coeff (i+1)=0
    · rw [hy,mul_zero,natDegree_zero] at hp
      omega
    have hj' : i+1≤3 := (le_natDegree_of_ne_zero hy).trans hg
    have hv := ih (i+1) hj' (by omega)
    have hm := natDegree_mul_le (p:=r) (q:=G.coeff (i+1))
    omega

private theorem level_r (h : Roof H (bar r q*G)) (hr : r≠0)
    (hq : 132162+q.natDegree≤r.natDegree) (hH : 3*132162+r.natDegree≤H)
    (j : ℕ) (hj : j≤3) : (G.coeff j).natDegree+(j*132162+r.natDegree)≤H := by
  induction j with
  | zero =>
    by_cases hg : G.coeff 0=0
    · rw [hg,natDegree_zero];omega
    have hh := h.2 0 Dp
    rw [bar_zero,natDegree_mul hr hg] at hh
    omega
  | succ j ih =>
    by_cases hg : G.coeff (j+1)=0
    · rw [hg,natDegree_zero];omega
    have hx := h.2 (j+1) (by omega)
    have he : r*G.coeff (j+1) = (bar r q*G).coeff (j+1)-q*G.coeff j := by
      rw [bar_next,add_sub_cancel_right]
    have hp := natDegree_sub_le ((bar r q*G).coeff (j+1)) (q*G.coeff j)
    rw [←he,natDegree_mul hr hg] at hp
    have hv := ih (by omega)
    have hm := natDegree_mul_le (p:=q) (q:=G.coeff j)
    omega

theorem Roof.cap_quotient (h : Roof H (bar r q*G)) (hq : q≠0)
    (hH : 4*132162+center_width r q≤H)
    (j : ℕ) (hj : j≤3) :
    (G.coeff j).natDegree+((j+1)*132162+center_width r q)≤H := by
  have hd := bar_deg_le h.1 hq
  unfold center_width at hH ⊢
  by_cases hr : r.natDegree≤132162+q.natDegree
  · have hh := level_q h hq hd hr (by omega) j hj
    omega
  have hr' : r≠0 := by intro hz; simp [hz] at hr
  have hh := level_r h hr' (by omega) (by omega) j hj
  rw [max_eq_right (by omega),Nat.add_mul,one_mul,add_assoc (j*132162),Nat.add_sub_of_le (by omega)]
  exact hh

theorem Roof.read_quotient (h : Roof H (bar r q*G)) (hq : q≠0)
    (hH : 4*132162+center_width r q≤H)
    {g : K[X]} (hg : g.natDegree≤132162) :
    (G.eval g).natDegree + 132162 + center_width r q ≤ H := by
  have hd := bar_deg_le h.1 hq
  have ht := h.cap_quotient hq hH
  rw [as_sum_range_C_mul_X_pow' G (show G.natDegree<4 by omega),eval_finsetSum]
  rw [add_assoc]
  apply Nat.add_le_of_le_sub (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [eval_mul,eval_C,eval_pow,eval_X]
  have hh := ht i (Nat.le_of_lt_succ (mem_range.mp hi))
  have hpow : (g^i).natDegree ≤ i*132162 := by rw [natDegree_pow];exact Nat.mul_le_mul_left _ hg
  exact natDegree_mul_le.trans (by omega)

end
section
theorem move_le (D : K[X][X]) (a b : K) : (moved a b D).natDegree ≤ D.natDegree := by
  rw [moved_def,natDegree_taylor]
  exact natDegree_map_le ..

theorem Order.uniform {d e p : ℕ} (h : Order D e m) (hd : D.natDegree ≤ d) (hp : p+d≤e+m) :
    Order D p 0 := by
  intro j
  simp only [Nat.zero_sub,add_zero]
  by_cases hh : j≤d
  · exact (pow_dvd_pow _ (by omega : p≤e+(m-j))).trans (h j)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree<j)]
  exact dvd_zero _

theorem Order.boost {d e p : ℕ} (h : Order D e m) (hd : D.natDegree ≤ d)
    (hp : p+d≤e+m+1) {ρ : K} (hρ : ρ≠0)
    (he : «X»^p ∣ D.eval (C ρ)) : Order D p 0 := by
  have lo (j) (hj : j<d) : «X»^p ∣ D.coeff j :=
    (pow_dvd_pow _ (by omega : p≤e+(m-j))).trans (h j)
  intro j
  simp only [Nat.zero_sub,add_zero]
  rcases lt_trichotomy j d with hlt | rfl | hgt
  · exact lo _ hlt
  · rw [as_sum_range_C_mul_X_pow' D (Nat.lt_succ_of_le hd),eval_finsetSum,sum_range_succ] at he
    simp only [eval_mul,eval_C,eval_pow,eval_X] at he
    have hsum : «X»^p ∣ ∑ i∈range j,D.coeff i*C ρ^i :=
      Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left (lo i (mem_range.mp hi)) _
    have hu : IsUnit (C ρ^j) := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hρ)).pow _
    exact ((isCoprime_zero_left.mpr hu).of_isCoprime_of_dvd_left (dvd_zero («X»^p))).dvd_of_dvd_mul_right ((dvd_add_right hsum).mp he)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree<j)]
  exact dvd_zero _

theorem Order.at_value {e : ℕ} (h : Order D e 0) {ρ : K}
    (he : «X»^(e+1) ∣ D.eval (C ρ)) (g : K[X]) (hg : g.coeff 0=ρ) :
    «X»^(e+1) ∣ D.eval g := by
  obtain ⟨E,rfl⟩ := (C_dvd_iff_dvd_coeff («X»^e) D).mpr
    (fun j => by simpa using h j)
  have hh : («X»:K[X])^e≠0 := pow_ne_zero e X_ne_zero
  rw [eval_mul,eval_C,pow_succ,mul_dvd_mul_iff_left hh,X_dvd_iff,coeff_zero_eq_eval_zero] at he ⊢
  rw [coeff_zero_eq_eval_zero] at hg
  have hu (z:K[X]) : ((E.eval z).eval 0)=(E.map (evalRingHom 0)).eval (z.eval 0) :=
    (eval_map_apply (evalRingHom 0) z).symm
  rwa [hu,eval_C,←hg,←hu] at he

theorem Order.bar {e : ℕ} (h : Order D e 0) (r q : K[X]) : Order (bar r q*D) e 0 := by
  intro j
  cases j with
  | zero => rw [bar_zero]; exact dvd_mul_of_dvd_right (h _) _
  | succ j =>
    rw [bar_next]
    exact dvd_add (dvd_mul_of_dvd_right (h _) _)
      (dvd_mul_of_dvd_right (by simpa using h j) _)

theorem boost_drop {ρ : K} (h : Order (bar r q*G) 1 4)
    (hd : G.natDegree ≤ 3) (hr : ¬«X» ∣ r) (hρ : ρ≠0)
    (hc : ¬«X»∣r+q*C ρ) (he : «X»^3 ∣ (bar r q*G).eval (C ρ)) : Order G 3 0 := by
  have hx : IsCoprime «X» (r+q*C ρ) := (prime_X.coprime_iff_not_dvd).mpr hc
  rw [eval_mul,bar,eval_add,eval_mul,eval_X,eval_C,eval_C] at he
  exact (h.drop₀ hr).boost hd Dp hρ (hx.pow_left.dvd_of_dvd_mul_left he)

end
end Aster71.Plane.Cramer.Directions
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
open Polynomial Cramer Cramer.Directions Euler.Simple Koala29.Contact.Syl
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B : Form k} {ξ r ρ : k} {J : ℕ}
open Finset
variable {u q z v : (Frozen k)[X]} {σ : Frozen k →+* Frozen k}
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem salt_C (x : k) : (algebraMap (Salt k) (Frozen k)) (mc x)=incl k x := rfl

theorem value_coeff (hd : degreeOf 1 A ≤ 4) (ξ r ρ : k) (i : ℕ) :
    (((moved (incl k ξ) (incl k r) (polar k A)).eval (C (incl k ρ))).coeff i)=
      algebraMap (Salt k) (Frozen k) (∑j∈range 5,mc (ρ^j)*Euler.Simple.pick (drift ξ r A) i j) := by
  have hm := (move_le (polar k A) (incl k ξ) (incl k r)).trans (polar_cap hd)
  rw [as_sum_range_C_mul_X_pow' _ (lt_of_le_of_lt hm (show 4<5 by decide)),
    eval_finsetSum,finsetSum_coeff,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,←map_pow,mul_comm,coeff_C_mul,drift_pick,
    map_mul,salt_C,map_pow]

theorem Strong.value (hs : Strong A B ξ r J ρ)
    (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B)) (hd : degreeOf 1 A≤4)
    (p : ℕ) (hp : p=1 ∨ (p=2 ∧ J=1)) :
    «X»^p ∣ (moved (incl k ξ) (incl k r) (polar k A)).eval (C (incl k ρ)) := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [value_coeff hd]
  suffices (∑j∈range 5,mc (ρ^j)*Euler.Simple.pick (drift ξ r A) i j)=0 by rw [this,map_zero]
  by_cases he : i=0
  · subst i
    have h := (origin_coeffs ht).1
    simp only [sum_range_succ,sum_range_zero,h 0 Dp,h 1 Dp,
      h 2 Dp,mul_zero,zero_add,←map_pow]
    have hh := hs.root
    rw [map_pow,map_pow]
    linear_combination (mc ρ)^3 * hh
  rw [show i=1 by omega]
  exact hs.tangent (by omega)

theorem Strong.wedge_value (hs : Strong A B ξ r J ρ)
    (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B)) (hd : degreeOf 1 A≤4)
    (hσ : ∀x,σ (incl k x)=incl k x)
    (hz : («X»-C (incl k ξ))^1 ∣ z) (hv : («X»-C (incl k ξ))^1 ∣ v)
    (p : ℕ) (hp : p=1 ∨ (p=2 ∧ J=1)) :
    «X»^(1+p) ∣ (moved (incl k ξ) (incl k r)
      (wedge z v (polar k A) ((polar k A).map (mapRingHom σ)))).eval (C (incl k ρ)) := by
  rw [wedge,map_sub,map_mul,map_mul,moved_cast,moved_cast,
    moved_map σ (hσ ξ) (hσ r),eval_sub,eval_mul,eval_mul,eval_C,eval_C,pow_add]
  have ha := hs.value ht hd p hp
  refine dvd_sub (mul_dvd_mul (shift_power hz) ?_) (mul_dvd_mul (shift_power hv) ha)
  have hg := map_dvd (mapRingHom σ) ha
  rw [map_pow] at hg
  have he := eval_map_apply (p:=moved (incl k ξ) (incl k r) (polar k A)) (mapRingHom σ) (C (incl k ρ))
  have hq : mapRingHom σ (C (incl k ρ))=C (incl k ρ) := by simp [hσ]
  rw [hq] at he
  rw [he]
  simpa using hg

end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
theorem Resonant.apart [CharP k 2130706433] (hs : Resonant A B ξ r J ρ) :
    Euler.Simple.pick (drift ξ r A) 0 3+3*mc ρ*Euler.Simple.pick (drift ξ r B) 1 3 ≠ 0 := by
  intro he
  have hz : (2*mc (J:k)+3 : PairPoly k)≠0 := by
    have hJ := hs.le
    have hh := (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin 2) k)).mpr
      (small_cast (k:=k) (i:=2*J+3) (by omega) (by omega))
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,map_add,map_mul,map_ofNat] using hh
  apply mul_ne_zero hz hs.live
  have hr := hs.resonance
  rw [map_add,map_one] at hr
  linear_combination 3*(mc (J:k)+1)*hs.root - 3*mc ρ*hr - mc (J:k)*he

private theorem center_forms {K : Type} [Field K] {u q z : K[X]} {a b : K}
    {P : K[X][X]} (hc : Center P u q z) (hd : P.natDegree≤3)
    (hz : («X»-C a)^1 ∣ z) :
    ((moved a b P).coeff 2).coeff 1=3*(taylor a (u+q*C b)).coeff 0*(taylor a z).coeff 1 ∧
    ((moved a b P).coeff 3).coeff 1=(taylor a q).coeff 0*(taylor a z).coeff 1 := by
  have hz' := shift_power hz
  rw [pow_one,X_dvd_iff] at hz'
  rw [moved_mid _ _ hd,moved_top _ _ hd,hc.mid,hc.top]
  have hm : taylor a (3*u*z)+3*taylor a (q*z)*C b =
      (3*taylor a (u+q*C b))*taylor a z := by
    have h₃ : taylor a (3 : K[X])=3 := map_ofNat (taylorAlgHom a) 3
    simp only [map_add,taylor_mul,taylor_C,h₃]
    ring
  rw [hm,taylor_mul,prod₁ (3*_) _,prod₁ (taylor _ q) _,hz',mul_zero,mul_zero,add_zero,add_zero,
    ←C_ofNat (R:=K) 3,coeff_C_mul]
  exact ⟨rfl,rfl⟩

theorem placed (hc : Center (polar k B) u q z)
    (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B)) (hd : degreeOf 1 B≤3)
    (hz : («X»-C (incl k ξ))^1 ∣ z) :
    let a := incl k ξ
    let b := incl k r
    let l := (taylor a z).coeff 1
    let R := taylor a (u+q*C b)
    saltMap k (Euler.Simple.pick (drift ξ r A) 0 3) = 3*R.coeff 0*l ∧
    saltMap k (Euler.Simple.pick (drift ξ r B) 1 3) = (taylor a q).coeff 0*l := by
  have hh := (origin_coeffs ht).2.2 2 Dp
  dsimp only
  unfold saltMap
  rw [←hh,←drift_pick,←drift_pick]
  exact center_forms hc (polar_cap hd) hz

theorem salt_ne {P : PairPoly k} (h : P≠0) : saltMap k P≠0 :=
  fun he => h (IsFractionRing.injective (Salt k) (Frozen k) (he.trans (map_zero _).symm))

theorem Strong.places [CharP k 2130706433] (hs : Strong A B ξ r J ρ)
    (hc : Center (polar k B) u q z)
    (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B)) (hd : degreeOf 1 B≤3)
    (hz : («X»-C (incl k ξ))^1 ∣ z) :
    let a := incl k ξ
    let b := incl k r
    let R := taylor a (u+q*C b)
    (¬«X»∣R) ∧ (¬«X»∣taylor a q) ∧ (¬«X»∣R+taylor a q*C (incl k ρ)) := by
  obtain ⟨ha,hb⟩ := placed hc ht hd hz
  have hn := salt_ne hs.live
  have hq := salt_ne hs.axis
  rw [ha] at hn
  rw [hb] at hq
  dsimp only
  refine ⟨fun he => hn ?_,fun he => hq ?_,fun he => ?_⟩
  · rw [X_dvd_iff.mp he,mul_zero,zero_mul]
  · rw [X_dvd_iff.mp he,zero_mul]
  have hh := salt_ne hs.toResonant.apart
  have h₃ : saltMap k 3=3 := map_ofNat (saltMap k) 3
  rw [map_add,map_mul,map_mul,ha,hb,h₃,show saltMap k (mc ρ)=incl k ρ by rfl] at hh
  rw [X_dvd_iff,coeff_add,coeff_mul_C] at he
  apply hh
  linear_combination 3*(taylor (incl k ξ) z).coeff 1 * he

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
end
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {A B P Q G D : K[X][X]}
  {a b : K} {r q z v : K[X]} {H m w s : ℕ}
  {I : Finset κ} {site val : κ → K} {μ : κ → ℕ} {Γ : Finset ι}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
section
def extra (J : ℕ) : ℕ := if J=0 then 0 else 1
def extra₁ (J : ℕ) : ℕ := if J=1 then 2 else extra J
def due (d m : ℕ) (t : Bool) (J : ℕ) := max (m-t.toNat-d) (extra₁ J)

structure Spot (a b : K) (r q : K[X]) (D : K[X][X]) (m : ℕ) (t : Bool) (J : ℕ) (ρ : K) : Prop where
  mark : t=true ↔ (r+q*C b).eval a=0
  ord : Order (moved a b D) (center_base m t) m
  high : J≠0 → m=4 ∧ t=false ∧ ρ≠0 ∧
    (¬«X»∣taylor a (r+q*C b)+taylor a q*C ρ) ∧ «X»^2∣(moved a b D).eval (C ρ)
  tangent : J=1 → «X»^3∣(moved a b D).eval (C ρ)

variable {t : Bool} {J : ℕ} {ρ : K}
theorem Spot.charge (h : Spot a b r q D m t J ρ) (hd : D.natDegree≤4) :
    Order (moved a b D) (center_base m t+extra J) 0 := by
  by_cases he : J=0
  · simpa only [extra,if_pos he,add_zero,Nat.zero_sub] using
      (show Order (moved a b D) (center_base m t) 0 from
        fun j => (pow_dvd_pow _ (by omega)).trans (h.ord j))
  obtain ⟨hm,ht,hρ,_,hv⟩ := h.high he
  subst m t
  rw [extra,if_neg he]
  exact h.ord.boost ((move_le ..).trans hd) Dp hρ hv

theorem Spot.probe_fee (h : Spot a b r q D m t J ρ) (hd : D.natDegree≤4) (hq : q≠0) :
    («X»-C a)^(center_base m t+(t.toNat*m+extra J)) ∣ probe D r q := by
  apply shift_dvd
  rw [←probe_move hd r hq a b]
  cases t
  · simpa only [Bool.toNat_false,zero_mul,zero_add] using
      (h.charge hd).probe₀ (taylor a (r+q*C b)) (taylor a q)
  have he : J=0 := by
    by_contra hn
    exact Bool.false_ne_true (h.high hn).2.1.symm
  have hx : «X»∣taylor a (r+q*C b) := by rw [X_dvd_iff,taylor_coeff_zero,h.mark.mp rfl]
  simpa only [Bool.toNat_true,one_mul,extra,if_pos he,add_zero] using h.ord.probe₁ hx (taylor a q)

theorem Spot.graph_fee (h : Spot a b r q D m t J ρ) (hd : D.natDegree≤4) (g : K[X]) :
    («X»-C a)^(center_base m t+(if g.eval a=b then m else extra J)) ∣ D.eval g := by
  apply shift_dvd
  rw [←move_eval D a b]
  split
  · rename_i he
    exact h.ord.eval₁ (by rw [X_dvd_iff,coeff_sub,taylor_coeff_zero,coeff_C_zero,he,sub_self])
  exact (h.charge hd).eval₀ _

theorem Spot.quotient_charge (h : Spot a b r q (bar r q * G) m t J ρ)
    (hc : IsCoprime q r) (hd : G.natDegree≤3) :
    Order (moved a b G) (center_base m t+due G.natDegree m t J) 0 := by
  have hq := h.ord.quotient hc t h.mark
  have hn := move_le G a b
  rw [due]
  by_cases he : extra₁ J ≤ m-t.toNat-G.natDegree
  · rw [max_eq_left he]
    have hv := hq.uniform hn (p:=center_base m t+(m-t.toNat-G.natDegree))
    by_cases hh : G.natDegree≤m-t.toNat
    · exact hv (by omega)
    intro j
    exact (pow_dvd_pow _ (by omega)).trans (hq j)
  rw [max_eq_right (le_of_not_ge he)]
  have hj : J≠0 := by
    rintro rfl
    simp [extra₁,extra] at he
  obtain ⟨hm,ht,hρ,hc',_⟩ := h.high hj
  subst m t
  by_cases hj' : J=1
  · have hr : ¬«X»∣taylor a (r+q*C b) := by
      rw [X_dvd_iff,taylor_coeff_zero,←h.mark];decide
    have ho := h.ord
    have hv := h.tangent hj'
    rw [map_mul,bar_move] at ho hv
    rw [extra₁,if_pos hj']
    exact boost_drop ho (hn.trans hd) hr hρ hc' hv
  rw [extra₁,if_neg hj',extra,if_neg hj]
  exact hq.uniform (hn.trans hd) Dp

theorem Spot.quotient_fee (h : Spot a b r q (bar r q * G) m t J ρ)
    (hc : IsCoprime q r) (hd : G.natDegree≤3) (g : K[X]) :
    («X»-C a)^(center_base m t+(if g.eval a=b then m-t.toNat else due G.natDegree m t J)) ∣ G.eval g := by
  apply shift_dvd
  rw [←move_eval G a b]
  split
  · rename_i he
    exact (h.ord.quotient hc t h.mark).eval₁
      (by rw [X_dvd_iff,coeff_sub,taylor_coeff_zero,coeff_C_zero,he,sub_self])
  exact (h.quotient_charge hc hd).eval₀ _

theorem Spot.top_fee (h : Spot a b r q (bar r q * G) m t J ρ)
    (hc : IsCoprime q r) (hd : G.natDegree≤3) :
    («X»-C a)^(center_base m t+due G.natDegree m t J) ∣ G.coeff G.natDegree := by
  apply shift_dvd
  have hh := h.quotient_charge hc hd G.natDegree
  rwa [Nat.zero_sub,add_zero,move_coeff,coeff_taylor_natDegree,←coeff_natDegree] at hh

end
section
structure Exposed (I : Finset κ) (Δ : Finset ι) (hit : ι → Finset κ)
    (μ : κ → ℕ) (t : κ → Bool) (J : κ → ℕ) (H w s : ℕ) : Prop where
  center : (∑i∈I, ((t i).toNat*μ i+extra (J i))) ≤ H+w+4*s
  graph : ∀x∈Δ, (∑i∈I, if i∈hit x then μ i else extra (J i)) ≤ H+w

structure Embedded (I : Finset κ) (Δ : Finset ι) (hit : ι → Finset κ)
    (μ : κ → ℕ) (t : κ → Bool) (J : κ → ℕ) (H w s d : ℕ) : Prop where
  deg : d≤3
  top : (d+1)*132162+s+(∑i∈I, due d (μ i) (t i) (J i)) ≤ H+w
  graph : ∀x∈Δ, 132162+s+(∑i∈I, if i∈hit x then μ i-(t i).toNat
    else due d (μ i) (t i) (J i)) ≤ H+w

structure Envelope (I : Finset κ) (site val : κ → K) (μ : κ → ℕ)
    (t : κ → Bool) (J : κ → ℕ) (ρ : κ → K) (r q : K[X]) (D : K[X][X]) (H w : ℕ) : Prop where
  nz : D≠0
  live : q≠0
  cop : IsCoprime q r
  bound : 4*132162+center_width r q+w+(∑i∈I, center_base (μ i) (t i))=H
  roof : Roof (H+w+(∑i∈I, center_base (μ i) (t i))) D
  localize : ∀i∈I, Spot (site i) (val i) r q D (μ i) (t i) (J i) (ρ i)

variable {t : κ → Bool} {J : κ → ℕ} {ρ : κ → K} {hit : ι → Finset κ}
  {g : ι → K[X]} {Δ : Finset ι}

theorem Envelope.exposed (e : Envelope I site val μ t J ρ r q D H w)
    (hs : Set.InjOn site ↑I) (hne : probe D r q≠0)
    (ha : ∀x∈Δ,∀i∈I, i∈hit x ↔ (g x).eval (site i)=val i)
    (hg : ∀x∈Δ, (g x).natDegree≤132162) (hd : ∀x∈Δ, D.eval (g x)≠0) :
    Exposed I Δ hit μ t J H w (center_width r q) := by
  constructor
  · have hr : r.natDegree≤132162+center_width r q := by unfold center_width;omega
    have hb := (Sieve.product_bound hs hne (fun i hi =>
      (e.localize i hi).probe_fee e.roof.1 e.live)).trans (e.roof.probe_bound hr (le_max_left ..))
    rw [sum_add_distrib] at hb
    omega
  intro x hx
  have hb := (Sieve.product_bound hs (hd x hx) (fun i hi =>
    (e.localize i hi).graph_fee e.roof.1 (g x))).trans (e.roof.read (hg x hx))
  rw [sum_add_distrib] at hb
  rw [sum_congr (s₁:=I) rfl (fun i hi => if_congr (ha x hx i hi) rfl rfl)]
  omega

private theorem embedded_top {a b c d e : ℕ} (h₁ : a+b≤c) (h₂ : c+d≤e+a) : d+b≤e := by omega

theorem Envelope.embedded (e : Envelope I site val μ t J ρ r q (bar r q*G) H w)
    (hs : Set.InjOn site ↑I)
    (ha : ∀x∈Δ,∀i∈I, i∈hit x ↔ (g x).eval (site i)=val i)
    (hg : ∀x∈Δ, (g x).natDegree≤132162) (hd : ∀x∈Δ, (bar r q*G).eval (g x)≠0) :
    Embedded I Δ hit μ t J H w (center_width r q) G.natDegree := by
  have hdeg := bar_deg_le e.roof.1 e.live
  have hh := e.bound
  have hH : 4*132162+center_width r q≤H+w+(∑i∈I,center_base (μ i) (t i)) := by omega
  refine ⟨hdeg,?_,fun x hx => ?_⟩
  · have hn : G.coeff G.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul e.nz)
    have hb := Sieve.product_bound hs hn (fun i hi => (e.localize i hi).top_fee e.cop hdeg)
    have hc := e.roof.cap_quotient e.live hH _ hdeg
    rw [sum_add_distrib] at hb
    exact embedded_top hb hc
  have hn := hd x hx
  rw [eval_mul] at hn
  have hb := Sieve.product_bound hs (right_ne_zero_of_mul hn)
    (fun i hi => (e.localize i hi).quotient_fee e.cop hdeg (g x))
  have hc := e.roof.read_quotient e.live hH (hg x hx)
  rw [sum_add_distrib] at hb
  rw [sum_congr (s₁:=I) rfl (fun i hi => if_congr (ha x hx i hi) rfl rfl)]
  omega

theorem Envelope.ledger (e : Envelope I site val μ t J ρ r q D H w)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (ha : ∀x∈Γ,∀i∈I, i∈hit x ↔ (g x).eval (site i)=val i)
    (hg : ∀x∈Γ, (g x).natDegree≤132162) :
    ∃ Δ⊆Γ, Γ.card≤Δ.card+4 ∧
      (Exposed I Δ hit μ t J H w (center_width r q) ∨
      ∃d, Embedded I Δ hit μ t J H w (center_width r q) d) := by
  let Δ := Γ.filter fun x => D.eval (g x)≠0
  have hd : ∀x∈Δ, D.eval (g x)≠0 := fun _ hx => (mem_filter.mp hx).2
  have hΔ : Δ⊆Γ := filter_subset ..
  have hv : Γ.card≤Δ.card+4 := (good_card g hi e.nz).trans (Nat.add_le_add_left e.roof.1 _)
  refine ⟨Δ,hΔ,hv,?_⟩
  by_cases h : probe D r q=0
  · obtain ⟨L,rfl⟩ := bar_factor e.roof.1 e.cop h
    exact Or.inr ⟨_,e.embedded hs (fun _ hx => ha _ (hΔ hx)) (fun _ hx => hg _ (hΔ hx)) hd⟩
  exact Or.inl (e.exposed hs h (fun _ hx => ha _ (hΔ hx)) (fun _ hx => hg _ (hΔ hx)) hd)

end
end Aster71.Plane.Cramer.Directions
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
open Polynomial Cramer Cramer.Directions Euler.Simple Koala29.Contact.Syl
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B : Form k} {ξ r ρ : k} {J : ℕ}
open Finset
variable {u q z v : (Frozen k)[X]} {σ : Frozen k →+* Frozen k}
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem places_three (k : Type) [Field k] [CharP k 2130706433] :
    IsUnit (3 : (Frozen k)[X]) := by
  have h3 : (3 : k) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using small_cast (k:=k) (i:=3) Dp Dp
  rw [←C_ofNat (R:=Frozen k) 3,isUnit_C,isUnit_iff_ne_zero]
  simpa only [map_ofNat] using (map_ne_zero_iff (incl k) (incl k).injective).mpr h3

theorem make_spot [CharP k 2130706433] {m : ℕ}
    (ha : degreeOf 1 A≤4) (hb : degreeOf 1 B≤3)
    (hc : Center (polar k B) u q z)
    (hσ : ∀x,σ (incl k x)=incl k x)
    (he : C z*((polar k B).map (mapRingHom σ))=C v*polar k B)
    (ht : mc («X»-C ξ)^m ∣ tube ξ r (law A B))
    (hs : J≠0 → m=4 ∧ Strong A B ξ r J ρ)
    {t : Bool} (hmark : t=true ↔ (u+q*C (incl k r)).eval (incl k ξ)=0)
    (hz : («X»-C (incl k ξ))^(center_base m (t)) ∣ z)
    (hv : («X»-C (incl k ξ))^(center_base m (t)) ∣ v) :
    Spot (incl k ξ) (incl k r) u q
      (wedge z v (polar k A) ((polar k A).map (mapRingHom σ)))
      m (t) J (incl k ρ) := by
  have ho := (center_contact_pow ht).2.2
  have hm := wedge_order hz hv he ho (fun hp => crossed_map σ (hσ ξ) (hσ r) (ho hp))
  refine ⟨hmark,hm,?_,?_⟩
  · intro hj
    obtain ⟨rfl,hs'⟩ := hs hj
    have hb' : center_base 4 (t)=1 := by cases t <;> decide
    rw [hb'] at hz hv
    obtain ⟨hx,_,hy⟩ := hs'.places hc ht hb hz
    rw [X_dvd_iff,taylor_coeff_zero] at hx
    exact ⟨rfl,Bool.eq_false_iff.mpr (fun h => hx (hmark.mp h)),(map_ne_zero_iff _ (incl k).injective).mpr hs'.toResonant.ne,
      hy,hs'.wedge_value ht ha hσ hz hv 1 (Or.inl rfl)⟩
  · intro hj
    obtain ⟨rfl,hs'⟩ := hs (by omega)
    have hb' : center_base 4 (t)=1 := by cases t <;> decide
    rw [hb'] at hz hv
    exact hs'.wedge_value ht ha hσ hz hv 2 (Or.inr ⟨rfl,hj⟩)

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
end
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {A B P Q G D : K[X][X]}
  {a b : K} {r q z v : K[X]} {H m w s : ℕ}
  {I : Finset κ} {site val : κ → K} {μ : κ → ℕ} {Γ : Finset ι}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
theorem mark_of_center (site val : κ → K) (r q : K[X]) (i : κ) :
    center_mark site val r q i=true ↔ (r+q*C (val i)).eval (site i)=0 := decide_eq_true_iff

theorem Center.combine (hc : Center P r q z) (hp : P.coeff 3≠0)
    (hb : Beam I site val μ H P) (ha : Roof H A)
    (hu : IsUnit (3 : K[X])) (hsite : Set.InjOn site ↑I)
    {σ : K →+* K} (hs : ∀i, σ (site i)=site i) (ht : ∀i, σ (val i)=val i)
    (he : C (P.coeff 3)*(P.map (mapRingHom σ))=C ((P.map (mapRingHom σ)).coeff 3)*P)
    (hn : A.map (mapRingHom σ)*P≠P.map (mapRingHom σ)*A) :
    let t := center_mark site val r q
    let b := ∑i∈I,center_base (μ i) (t i)
    ∃ v w,
      C z*P.map (mapRingHom σ)=C v*P ∧
      (∀ i∈I,(«X»-C (site i))^(center_base (μ i) (t i)) ∣ v) ∧
      4*132162+center_width r q+w+b=H ∧
      wedge z v A (A.map (mapRingHom σ)) ≠ 0 ∧
      Roof (H+w+b) (wedge z v A (A.map (mapRingHom σ))) := by
  let Q := P.map (mapRingHom σ)
  obtain ⟨v,hv,hv'⟩ := hc.share hp hu he
  have hq : Q.coeff 3≠0 := by
    unfold Q
    rw [coeff_map]
    exact fun hh => hp ((Polynomial.map_eq_zero σ).mp hh)
  have hb' := hb.transfer σ hs ht
  have hz : z≠0 := right_ne_zero_of_mul (hc.top ▸ hp)
  let s := center_width r q
  let t := center_mark site val r q
  let b := ∑i∈I,center_base (μ i) (t i)
  have hf : b≤z.natDegree := Sieve.product_bound hsite hz (fun _ hi => hc.site_fee hu hb hi)
  have h₁ : 4*132162+z.natDegree+s≤H := hc.width hu hp hb
  have h₂ : 4*132162+v.natDegree+s≤H := hv.width hu hq hb'
  let w := H-(4*132162+s+b)
  have hw : 4*132162+s+w+b=H := by unfold w;omega
  have hz' : z.natDegree≤w+b := by omega
  have hv'' : v.natDegree≤w+b := by omega
  have ha' := ha.wedge (ha.mapped σ) hz' hv''
  rw [←add_assoc] at ha'
  exact ⟨v,w,hv',fun _ hi => hv.site_fee hu hb' hi,hw,wedge_ne hz hv' hn,ha'⟩

end Aster71.Plane.Cramer.Directions
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433] {A B : Form k}
    {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
open Cramer.Directions
variable {μ J : α → ℕ} {ρ : α → k} {u q z : (Frozen k)[X]} {H : ℕ}
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
theorem Firm.tensor_envelope (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) (hr : Rows B)
    (hμ : ∀i∈I,mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B))
    (hs : ∀i∈I,J i≠0 → μ i=4 ∧ Strong A B (site i) (value i) (J i) (ρ i))
    (hc : Center (polar k B) u q z) (hp : (polar k B).coeff 3≠0)
    (hb : Beam I (fun i => incl k (site i)) (fun i => incl k (value i)) μ H (polar k B))
    (ha : Roof H (polar k A)) :
    ∃ w D, Envelope I (fun i => incl k (site i)) (fun i => incl k (value i)) μ
      (center_mark (fun i => incl k (site i)) (fun i => incl k (value i)) u q) J (fun i => incl k (ρ i)) u q D H w := by
  have hu := places_three k
  obtain ⟨σ,hσ,hn⟩ := mobile h
  have hsite : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hi _ hj h' => h.sites hi hj ((incl k).injective h')
  obtain ⟨v,w,he,hv,hw,hD,ha'⟩ := hc.combine hp hb ha hu hsite
    (fun _ => hσ _) (fun _ => hσ _) (hr σ hσ) hn
  refine ⟨w,_,hD,hc.nz,hc.cop,hw,ha',?_⟩
  intro i hi
  exact make_spot (by omega) (by omega) hc hσ he (hμ i hi) (hs i hi) (mark_of_center _ _ _ _ _)
    (hc.site_fee hu hb hi) (hv i hi)


end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {A B P Q G D : K[X][X]}
  {a b : K} {r q z v : K[X]} {H m w s : ℕ}
  {I : Finset κ} {site val : κ → K} {μ : κ → ℕ} {Γ : Finset ι}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
section
def path (A P : K[X][X]) (r q z : K[X]) :=
  probe A r q-plug P r q z*(r*q.derivative-q*r.derivative)

theorem Center.path_bound (hc : Center P r q z) (h₃ : IsUnit (3:K[X])) (hp : P.coeff 3≠0)
    (hb : Beam I site val μ H P) (ha : Roof H A) :
    (path A P r q z).natDegree ≤ H+4*center_width r q := by
  have hq : q.natDegree ≤ center_width r q := le_max_left ..
  have hr : r.natDegree ≤ 132162+center_width r q := by unfold center_width;omega
  refine (natDegree_sub_le ..).trans (max_le (ha.probe_bound hr hq) ?_)
  have hl := hc.level h₃ hp hb
  apply natDegree_mul_le.trans
  have h := (natDegree_sub_le (r*q.derivative) (q*r.derivative)).trans
    (max_le_max natDegree_mul_le natDegree_mul_le)
  have hx := natDegree_derivative_le r
  have hy := natDegree_derivative_le q
  omega

def contact_form (A P : K[X][X]) (a b : K) :=
  C («X»-C a)*A - («X»-C (C b))*P

theorem contact_move (A P : K[X][X]) (a b : K) :
    moved a b (contact_form A P a b) = C «X»*moved a b A-«X»*moved a b P := by
  have hx : moved a b «X»=«X»+C (C b) := by rw [moved_def,map_X,taylor_X]
  rw [contact_form,map_sub,map_mul,map_mul,map_sub (moved a b),hx,moved_cast,moved_cast,taylor_C,
    map_sub,taylor_X,taylor_C,add_sub_cancel_right,add_sub_cancel_right]

theorem contact_deg (ha : A.natDegree≤4) (hb : P.natDegree≤3) (a b : K) :
    (contact_form A P a b).natDegree ≤ 4 := by
  unfold contact_form
  exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans ha)
    (natDegree_mul_le.trans (by rw [natDegree_X_sub_C];omega)))

theorem probe_expansion (A : K[X][X]) (r q : K[X]) :
    probe A r q = A.coeff 0*q^4 + A.coeff 1*(-r)*q^3 + A.coeff 2*(-r)^2*q^2 +
      A.coeff 3*(-r)^3*q + A.coeff 4*(-r)^4 := by
  simp only [probe,sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one,Nat.reduceAdd,
    Nat.reduceSub]

theorem Center.contact_probe (hc : Center P r q z) (hb : P.natDegree≤3) (A : K[X][X]) (a b : K) :
    probe (contact_form A P a b) r q =
      («X»-C a)*probe A r q+(r+q*C b)*q*plug P r q z := by
  have h4 : P.coeff 4=0 := coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<4)
  rw [probe_expansion,probe_expansion,contact_form,sub_mul,plug]
  simp only [coeff_sub,coeff_C_mul,coeff_X_mul_zero,coeff_X_mul,hc.mid,hc.top,h4]
  ring

theorem square_path (a b : K) (h : (r+q*C b).eval a=0) :
    («X»-C a)^2 ∣ (r+q*C b)*q+(«X»-C a)*(r*q.derivative-q*r.derivative) := by
  obtain ⟨w,hw⟩ := dvd_iff_isRoot.mpr h
  have he : r=(«X»-C a)*w-q*C b := eq_sub_of_add_eq hw
  refine ⟨w*q.derivative-q*w.derivative,?_⟩
  rw [he,derivative_sub,derivative_mul,derivative_mul,derivative_sub,
    derivative_X,derivative_C,derivative_C]
  ring

end
section
theorem Center.path_fee (hc : Center P r q z) (hb : P.natDegree≤3) (ha : A.natDegree≤4)
    (ho : 0<m → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b P) (m-1+2))
    (ht : (r+q*C b).eval a=0)
    (hp : («X»-C a)^(first_fee 0 m) ∣ plug P r q z) :
    («X»-C a)^m ∣ path A P r q z := by
  by_cases hm : m=0
  · simp [hm]
  have hu : Order (moved a b (contact_form A P a b)) 0 (m+1) := by
    rw [contact_move,show m+1=m-1+2 by omega]
    intro j
    rw [zero_add]
    exact ho (by omega) j
  have hv : («X»-C a)^(m+1) ∣ probe (contact_form A P a b) r q := by
    apply shift_dvd
    rw [←probe_move (contact_deg ha hb a b) r hc.nz a b]
    simpa only [zero_add] using hu.probe₁ (r:=taylor a (r+q*C b)) (by rw [X_dvd_iff,taylor_coeff_zero,ht]) (taylor a q)
  have hw := mul_dvd_mul (square_path a b ht) hp
  rw [←pow_add] at hw
  have hx : m+1≤2+first_fee 0 m := by unfold first_fee;split_ifs <;> omega
  apply (mul_dvd_mul_iff_left (X_sub_C_ne_zero a)).mp
  rw [←pow_succ']
  convert dvd_sub hv ((pow_dvd_pow _ hx).trans hw) using 1
  rw [path,hc.contact_probe hb]
  ring

theorem Center.path_total (hc : Center P r q z) (h₃ : IsUnit (3:K[X])) (hp : P.coeff 3≠0)
    (hb : Beam I site val μ H P) (ha : Roof H A)
    (ho : ∀i∈I,0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (val i) A-«X»*moved (site i) (val i) P)
      (μ i-1+2)) (hs : Set.InjOn site ↑I) (hn : path A P r q z≠0) :
    (∑i∈I, (center_mark site val r q i).toNat*μ i) ≤ H+4*center_width r q := by
  refine (Sieve.product_bound hs hn ?_).trans (hc.path_bound h₃ hp hb ha)
  intro i hi
  by_cases ht : center_mark site val r q i=true
  · have hh := hc.plug_fee h₃ hb hi
    rw [ht,center_low,if_pos rfl] at hh
    rw [ht,Bool.toNat_true,one_mul]
    exact hc.path_fee hb.deg ha.1 (ho i hi) ((mark_of_center ..).mp ht) hh
  simp [Bool.eq_false_iff.mpr ht]

theorem probe_survives {R Q : K[X]} {ρ : K}
    (ha : ∀j,j<3 → (A.coeff j).coeff 0=0)
    (h₄ : (A.coeff 4).coeff 0≠0)
    (he : (A.coeff 3).coeff 0+ρ*(A.coeff 4).coeff 0=0)
    (hr : ¬«X»∣R) (hq : ¬«X»∣R+Q*C ρ) : ¬«X»∣probe A R Q := by
  rw [X_dvd_iff,coeff_zero_eq_eval_zero] at hr hq ⊢
  rw [eval_add,eval_mul,eval_C] at hq
  rw [probe_expansion]
  simp only [eval_add,eval_pow,eval_neg,eval_mul,←coeff_zero_eq_eval_zero,ha 0 Dp,
    ha 1 Dp,ha 2 Dp,zero_mul,zero_add]
  simp only [←coeff_zero_eq_eval_zero] at hr hq
  have hn := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hr) hq) h₄
  intro hz
  apply hn
  linear_combination hz + (R.coeff 0)^3*Q.coeff 0*he

end
end Aster71.Plane.Cramer.Directions
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
open Polynomial Cramer Cramer.Directions Euler.Simple Koala29.Contact.Syl
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B : Form k} {ξ r ρ : k} {J : ℕ}
open Finset
variable {u q z v : (Frozen k)[X]} {σ : Frozen k →+* Frozen k}
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem Strong.path_live [CharP k 2130706433] (hs : Strong A B ξ r J ρ)
    (hc : Center (polar k B) u q z)
    (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B))
    (ha : (polar k A).natDegree≤4) (hb : degreeOf 1 B≤3)
    (hz : («X»-C (incl k ξ))^1 ∣ z)
    (hp : («X»-C (incl k ξ))^1 ∣ plug (polar k B) u q z) :
    Aster71.Plane.Cramer.Directions.path (polar k A) (polar k B) u q z≠0 := by
  intro he
  have hd := sub_eq_zero.mp (show Aster71.Plane.Cramer.Directions.probe (polar k A) u q -
    plug (polar k B) u q z*(u*q.derivative-q*u.derivative)=0 from he)
  have hx : («X»-C (incl k ξ))^1 ∣ Aster71.Plane.Cramer.Directions.probe (polar k A) u q := by
    rw [hd]
    exact dvd_mul_of_dvd_left hp _
  have hv := shift_power hx
  rw [pow_one,←probe_move ha u hc.nz _ (incl k r)] at hv
  obtain ⟨hr,_,hq⟩ := hs.places hc ht hb hz
  apply probe_survives _ _ _ hr hq hv
  · intro j hj
    rw [drift_pick,(origin_coeffs ht).1 j (by omega),map_zero]
  · rw [drift_pick]
    exact salt_ne hs.high
  rw [drift_pick,drift_pick,←salt_C,←map_mul,←map_add,hs.root,map_zero]

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433] {A B : Form k}
    {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
open Cramer.Directions
variable {μ J : α → ℕ} {ρ : α → k} {u q z : (Frozen k)[X]} {H : ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem Firm.tensor_center (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hμ : ∀i∈I,mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B))
    (hs : ∃i∈I, μ i=4 ∧ ∃j y, Strong A B (site i) (value i) j y)
    (hc : Center (polar k B) u q z) (hp : (polar k B).coeff 3≠0)
    (hb : Beam I (fun i => incl k (site i)) (fun i => incl k (value i)) μ H (polar k B))
    (ha : Roof H (polar k A)) :
    let t := center_mark (fun i => incl k (site i)) (fun i => incl k (value i)) u q
    (∑ i∈I, (t i).toNat*μ i) ≤ H+4*center_width u q := by
  have h₃ := places_three k
  have hsite : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hi _ hj h' => h.sites hi hj ((incl k).injective h')
  refine hc.path_total h₃ hp hb ha (fun i hi => (center_contact_pow (hμ i hi)).2.2) hsite ?_
  obtain ⟨i,hi,hm,j,y,hy⟩ := hs
  have hz := hc.site_fee h₃ hb hi
  have hl := hc.plug_fee h₃ hb hi
  have hh := hμ i hi
  rw [hm] at hz hl hh
  have ht : ∀ t, center_base 4 t=1 := by intro t;cases t <;> decide
  have ht' : ∀ t, 1≤center_low 4 t := by intro t;cases t <;> decide
  rw [ht] at hz
  exact hy.path_live hc hh ha.1 (by omega) hz ((pow_dvd_pow _ (ht' _)).trans hl)

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {A B P Q G D : K[X][X]}
  {a b : K} {r q z v : K[X]} {H m w s : ℕ}
  {I : Finset κ} {site val : κ → K} {μ : κ → ℕ} {Γ : Finset ι}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
section
def trace₂ (G : K[X][X]) (r q : K[X]) :=
  G.coeff 0*q^2-G.coeff 1*r*q+G.coeff 2*r^2

theorem trace₂_factor (G : K[X][X]) (r q : K[X]) (hg : G.natDegree≤2) :
    probe G r q=trace₂ G r q*q^2 := by
  rw [probe_expansion,coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree<4),
    coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree<3),trace₂]
  ring

theorem trace₂_move (hg : G.natDegree≤2) (r : K[X]) (hq : q≠0) (a b : K) :
    trace₂ (moved a b G) (taylor a (r+q*C b)) (taylor a q)=taylor a (trace₂ G r q) := by
  have hq' : taylor a q≠0 := by
    intro h
    have he := congrArg (taylor (-a)) h
    simp only [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
    exact hq he
  have he := probe_move (hg.trans Dp) r hq a b
  rw [trace₂_factor _ _ _ ((move_le ..).trans hg),trace₂_factor _ _ _ hg,taylor_mul,taylor_pow] at he
  exact mul_right_cancel₀ (pow_ne_zero 2 hq') he

theorem Order.trace₂_fee {e : ℕ} (h : Order G e m)
    (r q : K[X]) (t : Bool) (ht : t=true → «X» ∣ r) :
    «X»^(e+(if t then m else m-2)) ∣ trace₂ G r q := by
  have hx : «X»^t.toNat ∣ r := by
    cases t
    · simp
    · simpa using (ht rfl)
  unfold trace₂
  refine dvd_add (dvd_sub (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left ?_ _)) ?_
  · exact (pow_dvd_pow _ (by split <;> omega)).trans (h 0)
  · apply dvd_trans _ (mul_dvd_mul (h 1) hx)
    rw [←pow_add]
    apply pow_dvd_pow
    cases t <;> simp <;> omega
  · apply dvd_trans _ (mul_dvd_mul (h 2) (pow_dvd_pow_of_dvd hx 2))
    rw [←pow_mul,←pow_add]
    apply pow_dvd_pow
    cases t <;> simp <;> omega

theorem Spot.trace₂_fee {t : Bool} {J : ℕ} {ρ : K}
    (h : Spot a b r q (bar r q * G) m t J ρ)
    (hc : IsCoprime q r) (hq : q≠0) (hg : G.natDegree≤2) :
    («X»-C a)^(center_base m t+(if t then m-1 else m-2)) ∣ trace₂ G r q := by
  apply shift_dvd
  rw [←trace₂_move hg r hq a b]
  have hh := h.ord.quotient hc t h.mark
  have ht : t=true → «X»∣taylor a (r+q*C b) := by
    intro he
    rw [X_dvd_iff,taylor_coeff_zero,h.mark.mp he]
  have hl := hh.trace₂_fee _ (taylor a q) t ht
  cases t <;> exact hl

theorem Roof.trace₂_bound (h : Roof H (bar r q*G)) (hq : q≠0)
    (hH : 4*132162+center_width r q≤H) :
    (trace₂ G r q).natDegree+132162≤H+center_width r q := by
  have hr : r.natDegree ≤ 132162 + center_width r q := by unfold center_width;omega
  have hq' : q.natDegree ≤ center_width r q := le_max_left ..
  have h₀ := h.cap_quotient hq hH 0 Dp
  have h₁ := h.cap_quotient hq hH 1 Dp
  have h₂ := h.cap_quotient hq hH 2 Dp
  have he := (natDegree_add_le (G.coeff 0*q^2-G.coeff 1*r*q) (G.coeff 2*r^2)).trans
    (max_le_max ((natDegree_sub_le ..).trans (max_le_max natDegree_mul_le
      (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)))) natDegree_mul_le)
  rw [natDegree_pow,natDegree_pow] at he
  unfold trace₂
  omega

end
section
theorem inner_degree (h : (bar r q * G).natDegree=m+1) (hq : q≠0) : G.natDegree=m := by
  have hb := bar_degree hq r
  have hn : bar r q≠0 := by intro he;simp [he] at hb
  have hg : G≠0 := by intro he;rw [he,mul_zero,natDegree_zero] at h;omega
  rw [natDegree_mul hn hg,hb] at h
  omega

private theorem second_q (h : Roof H (bar r q*(bar r q*G))) (hq : q≠0)
    (hH : 4*132162+center_width r q≤H) (hg : G.natDegree≤2)
    (hr : r.natDegree≤132162+q.natDegree) (j : ℕ) (hj : j≤2) (hn : G.coeff j≠0) :
    (G.coeff j).natDegree+((j+2)*132162+2*center_width r q)≤H := by
  have hs : center_width r q=q.natDegree := max_eq_left (by omega)
  suffices ∀d i:ℕ, i≤2 → 2 < i + d → G.coeff i≠0 →
      (G.coeff i).natDegree+((i+2)*132162+2*center_width r q)≤H by
    exact this 3 j hj (by omega) hn
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    intro i hi hd hx
    have ht := h.cap_quotient hq hH (i+1) (by omega)
    have he : q*G.coeff i = (bar r q*G).coeff (i+1)-r*G.coeff (i+1) := by
      rw [bar_next,add_sub_cancel_left]
    have hp := natDegree_sub_le ((bar r q*G).coeff (i+1)) (r*G.coeff (i+1))
    rw [←he,natDegree_mul hq hx] at hp
    by_cases hy : G.coeff (i+1)=0
    · rw [hy,mul_zero,natDegree_zero] at hp
      omega
    have hj' : i+1≤2 := (le_natDegree_of_ne_zero hy).trans hg
    have hv := ih (i+1) hj' (by omega) hy
    have hm := natDegree_mul_le (p:=r) (q:=G.coeff (i+1))
    omega

private theorem second_r (h : Roof H (bar r q*(bar r q*G))) (hq : q≠0)
    (hH : 4*132162+center_width r q≤H)
    (hr : 132162+q.natDegree<r.natDegree) (j : ℕ) (hj : j≤2) (hn : G.coeff j≠0) :
    (G.coeff j).natDegree+((j+2)*132162+2*center_width r q)≤H := by
  have hs : center_width r q=r.natDegree-132162 := max_eq_right (by omega)
  have hn' : r≠0 := by intro he;rw [he,natDegree_zero] at hr;omega
  induction j with
  | zero =>
    have ht := h.cap_quotient hq hH 0 Dp
    rw [bar_zero,natDegree_mul hn' hn] at ht
    omega
  | succ j ih =>
    have ht := h.cap_quotient hq hH (j+1) (by omega)
    have he : r*G.coeff (j+1) = (bar r q*G).coeff (j+1)-q*G.coeff j := by
      rw [bar_next,add_sub_cancel_right]
    have hp := natDegree_sub_le ((bar r q*G).coeff (j+1)) (q*G.coeff j)
    rw [←he,natDegree_mul hn' hn] at hp
    by_cases hy : G.coeff j=0
    · rw [hy,mul_zero,natDegree_zero] at hp
      omega
    have hv := ih (by omega) hy
    have hm := natDegree_mul_le (p:=q) (q:=G.coeff j)
    omega

theorem Roof.cap_second (h : Roof H (bar r q*(bar r q*G))) (hq : q≠0)
    (hH : 4*132162+center_width r q≤H) (hg : G.natDegree≤2)
    (j : ℕ) (hj : j≤2) (hn : G.coeff j≠0) :
    (G.coeff j).natDegree+((j+2)*132162+2*center_width r q)≤H := by
  rcases le_or_gt r.natDegree (132162+q.natDegree) with hr|hr
  · exact second_q h hq hH hg hr j hj hn
  exact second_r h hq hH hr j hj hn

theorem Roof.read_second (h : Roof H (bar r q*(bar r q*G))) (hq : q≠0)
    (hH : 4*132162+center_width r q≤H) (hg : G.natDegree≤2) (hn : G≠0)
    {g : K[X]} (hx : g.natDegree≤132162) :
    (G.eval g).natDegree+2*132162+2*center_width r q≤H := by
  have ht := h.cap_second hq hH hg _ hg (show G.coeff G.natDegree≠0 from leadingCoeff_ne_zero.mpr hn)
  rw [add_assoc]
  apply Nat.add_le_of_le_sub (by omega)
  rw [as_sum_range_C_mul_X_pow' G (show G.natDegree<3 by omega),eval_finsetSum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [eval_mul,eval_C,eval_pow,eval_X]
  by_cases hy : G.coeff i=0
  · rw [hy,zero_mul,natDegree_zero]
    omega
  have hh := h.cap_second hq hH hg i (Nat.le_of_lt_succ (mem_range.mp hi)) hy
  have hpow : (g^i).natDegree ≤ i*132162 := by rw [natDegree_pow];exact Nat.mul_le_mul_left _ hx
  exact natDegree_mul_le.trans (by omega)

end
section
theorem Order.content {e d : ℕ} (h : Order G e m) (hd : G.natDegree≤d) :
    Order G (e+(m-d)) 0 := by
  by_cases ht : d≤m
  · exact h.uniform hd (by omega)
  intro j
  exact (pow_dvd_pow _ (by omega)).trans (h j)

variable {t : Bool} {J : ℕ} {ρ : K}

theorem Spot.second_order (h : Spot a b r q (bar r q*(bar r q*G)) m t J ρ)
    (hc : IsCoprime q r) :
    Order (moved a b G) (center_base m t) (m-2*t.toNat) := by
  rw [two_mul,←Nat.sub_sub]
  exact (h.ord.quotient hc t h.mark).quotient hc t h.mark

theorem Spot.second_top (h : Spot a b r q (bar r q*(bar r q*G)) m t J ρ)
    (hc : IsCoprime q r) :
    («X»-C a)^(center_base m t+(m-2*t.toNat-G.natDegree)) ∣ G.coeff G.natDegree := by
  apply shift_dvd
  have hh := (h.second_order hc).content (move_le G a b) G.natDegree
  rwa [Nat.zero_sub,add_zero,move_coeff,coeff_taylor_natDegree,←coeff_natDegree] at hh

theorem Spot.second_graph (h : Spot a b r q (bar r q*(bar r q*G)) m t J ρ)
    (hc : IsCoprime q r) (g : K[X]) :
    («X»-C a)^(center_base m t+(if g.eval a=b then m-2*t.toNat
      else m-2*t.toNat-G.natDegree)) ∣ G.eval g := by
  apply shift_dvd
  rw [←move_eval G a b]
  split
  · rename_i he
    exact (h.second_order hc).eval₁
      (by rw [X_dvd_iff,coeff_sub,taylor_coeff_zero,coeff_C_zero,he,sub_self])
  exact ((h.second_order hc).content (move_le G a b)).eval₀ _

structure Twice (I : Finset κ) (Δ : Finset ι) (hit : ι → Finset κ)
    (μ : κ → ℕ) (t : κ → Bool) (H w s d : ℕ) : Prop where
  top : (d+2)*132162+2*s+(∑i∈I, (μ i-2*(t i).toNat-d)) ≤ H+w
  graph : ∀x∈Δ, 2*132162+2*s+(∑i∈I, if i∈hit x then μ i-2*(t i).toNat
    else μ i-2*(t i).toNat-d) ≤ H+w

end
section
def Second (I : Finset κ) (Δ : Finset ι) (hit : ι → Finset κ)
    (μ : κ → ℕ) (t : κ → Bool) (H w s : ℕ) : Prop :=
  (132162+(∑i∈I, if t i then μ i-1 else μ i-2) ≤ H+w+s) ∨
  (∀x∈Δ, 2*132162+2*s+(∑i∈I, if i∈hit x then μ i-2*(t i).toNat
    else μ i-2*(t i).toNat-1) ≤ H+w)

variable {t : κ → Bool} {J : κ → ℕ} {ρ : κ → K} {hit : ι → Finset κ}
  {g : ι → K[X]} {Δ : Finset ι}

private theorem top_add {a b c d e : ℕ} (h₁ : a+b≤c) (h₂ : c+d≤e+a) : d+b≤e := by omega

theorem Envelope.twice (e : Envelope I site val μ t J ρ r q (bar r q*(bar r q*G)) H w)
    (hs : Set.InjOn site ↑I)
    (ha : ∀x∈Δ,∀i∈I, i∈hit x ↔ (g x).eval (site i)=val i)
    (hg : ∀x∈Δ, (g x).natDegree≤132162)
    (hd : ∀x∈Δ, (bar r q*(bar r q*G)).eval (g x)≠0)
    (he : G.natDegree≤2) :
    Twice I Δ hit μ t H w (center_width r q) G.natDegree := by
  have hh := e.bound
  have hH : 4*132162+center_width r q≤H+w+(∑i∈I,center_base (μ i) (t i)) := by omega
  have hne : G≠0 := right_ne_zero_of_mul (right_ne_zero_of_mul e.nz)
  constructor
  · have hn : G.coeff G.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hne
    have hb := Sieve.product_bound hs hn (fun i hi => (e.localize i hi).second_top e.cop)
    have hc := e.roof.cap_second e.live hH he _ he hn
    rw [sum_add_distrib] at hb
    exact top_add hb hc
  intro x hx
  have hn := hd x hx
  rw [eval_mul,eval_mul] at hn
  have hb := Sieve.product_bound hs (right_ne_zero_of_mul (right_ne_zero_of_mul hn))
    (fun i hi => (e.localize i hi).second_graph e.cop (g x))
  have hc := e.roof.read_second e.live hH he hne (hg x hx)
  rw [sum_add_distrib] at hb
  rw [sum_congr (s₁:=I) rfl (fun i hi => if_congr (ha x hx i hi) rfl rfl)]
  omega

theorem Envelope.second (e : Envelope I site val μ t J ρ r q (bar r q*G) H w)
    (hs : Set.InjOn site ↑I)
    (ha : ∀x∈Δ,∀i∈I, i∈hit x ↔ (g x).eval (site i)=val i)
    (hg : ∀x∈Δ, (g x).natDegree≤132162)
    (hd : ∀x∈Δ, (bar r q*G).eval (g x)≠0)
    (he : G.natDegree=2) :
    Second I Δ hit μ t H w (center_width r q) := by
  by_cases hz : trace₂ G r q=0
  · have hx : probe G r q=0 := by rw [trace₂_factor _ _ _ he.le,hz,zero_mul]
    obtain ⟨L,rfl⟩ := bar_factor (he.le.trans Dp) e.cop hx
    have hh := inner_degree (m:=1) he e.live
    have ht := e.twice hs ha hg hd (by omega)
    rw [hh] at ht
    exact Or.inr ht.graph
  have hh := e.bound
  have hH : 4*132162+center_width r q≤H+w+(∑i∈I,center_base (μ i) (t i)) := by omega
  have hb := Sieve.product_bound hs hz
    (fun i hi => (e.localize i hi).trace₂_fee e.cop e.live he.le)
  have hc := e.roof.trace₂_bound e.live hH
  rw [sum_add_distrib] at hb
  left
  omega

theorem Envelope.ledger_second (e : Envelope I site val μ t J ρ r q D H w)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (ha : ∀x∈Γ,∀i∈I, i∈hit x ↔ (g x).eval (site i)=val i)
    (hg : ∀x∈Γ, (g x).natDegree≤132162) :
    ∃ Δ⊆Γ, Γ.card≤Δ.card+4 ∧
      (Exposed I Δ hit μ t J H w (center_width r q) ∨
      ∃d, Embedded I Δ hit μ t J H w (center_width r q) d ∧
        (d=2 → Second I Δ hit μ t H w (center_width r q))) := by
  let Δ := Γ.filter fun x => D.eval (g x)≠0
  have hd : ∀x∈Δ, D.eval (g x)≠0 := fun _ hx => (mem_filter.mp hx).2
  have hΔ : Δ⊆Γ := filter_subset ..
  have hv : Γ.card≤Δ.card+4 := (good_card g hi e.nz).trans (Nat.add_le_add_left e.roof.1 _)
  refine ⟨Δ,hΔ,hv,?_⟩
  by_cases h : probe D r q=0
  · obtain ⟨L,rfl⟩ := bar_factor e.roof.1 e.cop h
    exact Or.inr ⟨_,e.embedded hs (fun _ hx => ha _ (hΔ hx)) (fun _ hx => hg _ (hΔ hx)) hd,
      e.second hs (fun _ hx => ha _ (hΔ hx)) (fun _ hx => hg _ (hΔ hx)) hd⟩
  exact Or.inl (e.exposed hs h (fun _ hx => ha _ (hΔ hx)) (fun _ hx => hg _ (hΔ hx)) hd)

end
end Aster71.Plane.Cramer.Directions
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433] {A B : Form k}
    {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
open Cramer.Directions
variable {μ J : α → ℕ} {ρ : α → k} {u q z : (Frozen k)[X]} {H : ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
theorem Firm.tensor_second (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) (hr : Rows B)
    (hμ : ∀i∈I,mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B))
    (hs : ∀i∈I,J i≠0 → μ i=4 ∧ Strong A B (site i) (value i) (J i) (ρ i))
    (hc : Center (polar k B) u q z) (hp : (polar k B).coeff 3≠0)
    (hb : Beam I (fun i => incl k (site i)) (fun i => incl k (value i)) μ H (polar k B))
    (ha : Roof H (polar k A)) :
    let s := center_width u q
    let t := center_mark (fun i => incl k (site i)) (fun i => incl k (value i)) u q
    let hit := fun x => I.filter (fun i => (g x).eval (site i)=value i)
    ∃ w, ∃ Δ⊆Γ, Γ.card≤Δ.card+4 ∧
      4*132162+s+w+(∑i∈I,center_base (μ i) (t i))=H ∧
      (∀i∈I,J i≠0 → t i=false) ∧
      (Directions.Exposed I Δ hit μ t J H w s ∨ ∃d, Embedded I Δ hit μ t J H w s d ∧
       (d=2 → Directions.Second I Δ hit μ t H w s)) := by
  obtain ⟨w,D,e⟩ := h.tensor_envelope hδ hr hμ hs hc hp hb ha
  let G := fun x => (g x).map (incl k)
  let hit := fun x => I.filter (fun i => (g x).eval (site i)=value i)
  have hi : Set.InjOn G ↑Γ := fun _ hx _ hy he =>
    h.inj hx hy (Polynomial.map_injective _ (incl k).injective he)
  have hsite : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hi _ hj h' => h.sites hi hj ((incl k).injective h')
  have hh : ∀x∈Γ,∀i∈I,i∈hit x ↔ (G x).eval (incl k (site i))=incl k (value i) := by
    intro x _ i hi
    simp only [hit,mem_filter,hi,true_and,G,eval_map_apply,(incl k).injective.eq_iff]
  obtain ⟨Δ,hΔ,hv,hb⟩ := e.ledger_second hsite hi hh
    (fun x hx => le_trans (natDegree_map_le ..) (h.degrees x hx))
  exact ⟨w,Δ,hΔ,hv,e.bound,fun i hi hj => ((e.localize i hi).high hj).2.1,hb⟩

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {A B P Q G D : K[X][X]}
  {a b : K} {r q z v : K[X]} {H m w s : ℕ}
  {I : Finset κ} {site val : κ → K} {μ : κ → ℕ} {Γ : Finset ι}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
theorem Spot.graph_plus {t : Bool} {J : ℕ} {ρ : K}
    (h : Spot a b r q D m t J ρ) (hd : D.natDegree≤4) (g : K[X])
    (P Q : Prop) [Decidable P] [Decidable Q]
    (hp : P ↔ g.eval a=b) (hq : Q → g.eval a-b=ρ) :
    («X»-C a)^(center_base m t+(if P then m else if J=1 ∧ Q then 2 else extra J)) ∣ D.eval g := by
  rw [if_congr hp rfl rfl]
  by_cases hh : g.eval a=b
  · rw [if_pos hh]
    simpa only [if_pos hh] using (h.graph_fee hd g)
  rw [if_neg hh]
  by_cases he : J=1 ∧ Q
  · obtain ⟨hm,ht,_⟩ := h.high (by omega)
    rw [if_pos he]
    subst m t
    apply shift_dvd
    rw [←move_eval D a b]
    have ho := h.charge hd
    rw [extra,if_neg (by omega : J≠0)] at ho
    exact ho.at_value (h.tangent he.1) _ (by rw [coeff_sub,taylor_coeff_zero,coeff_C_zero,hq he.2])
  rw [if_neg he]
  simpa only [if_neg hh] using (h.graph_fee hd g)

def Rebate (I : Finset κ) (Δ : Finset ι) (hit : ι → Finset κ)
    (μ J : κ → ℕ) (special : ι → κ → Prop) (H w : ℕ) : Prop :=
  ∀ x∈Δ, (∑i∈I, if i∈hit x then μ i else if J i=1 ∧ special x i then 2 else extra (J i)) ≤ H+w

variable {t : κ → Bool} {J : κ → ℕ} {ρ : κ → K} {hit : ι → Finset κ}
  {g : ι → K[X]} {Δ : Finset ι} {special : ι → κ → Prop}

theorem Envelope.rebate (e : Envelope I site val μ t J ρ r q D H w)
    (hs : Set.InjOn site ↑I)
    (ha : ∀x∈Δ,∀i∈I, i∈hit x ↔ (g x).eval (site i)=val i)
    (hv : ∀x∈Δ,∀i∈I,special x i → (g x).eval (site i)-val i=ρ i)
    (hg : ∀x∈Δ,(g x).natDegree≤132162) (hd : ∀x∈Δ,D.eval (g x)≠0) :
    Rebate I Δ hit μ J special H w := by
  intro x hx
  have hb := (Sieve.product_bound hs (hd x hx) (fun i hi =>
    (e.localize i hi).graph_plus e.roof.1 (g x) _ _ (ha x hx i hi) (hv x hx i hi))).trans
      (e.roof.read (hg x hx))
  rw [sum_add_distrib] at hb
  omega

theorem Envelope.ledger_rich (e : Envelope I site val μ t J ρ r q D H w)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (ha : ∀x∈Γ,∀i∈I, i∈hit x ↔ (g x).eval (site i)=val i)
    (hb : ∀x∈Γ,∀i∈I,special x i → (g x).eval (site i)-val i=ρ i)
    (hg : ∀x∈Γ, (g x).natDegree≤132162) :
    ∃ Δ⊆Γ, Γ.card≤Δ.card+4 ∧
      ((Exposed I Δ hit μ t J H w (center_width r q) ∧ Rebate I Δ hit μ J special H w) ∨
      ∃d, Embedded I Δ hit μ t J H w (center_width r q) d ∧
        (d=2 → Second I Δ hit μ t H w (center_width r q))) := by
  let Δ := Γ.filter fun x => D.eval (g x)≠0
  have hd : ∀x∈Δ, D.eval (g x)≠0 := fun _ hx => (mem_filter.mp hx).2
  have hΔ : Δ⊆Γ := filter_subset ..
  have hv : Γ.card≤Δ.card+4 := (good_card g hi e.nz).trans (Nat.add_le_add_left e.roof.1 _)
  refine ⟨Δ,hΔ,hv,?_⟩
  by_cases h : probe D r q=0
  · obtain ⟨L,rfl⟩ := bar_factor e.roof.1 e.cop h
    exact Or.inr ⟨_,e.embedded hs (fun _ hx => ha _ (hΔ hx)) (fun _ hx => hg _ (hΔ hx)) hd,
      e.second hs (fun _ hx => ha _ (hΔ hx)) (fun _ hx => hg _ (hΔ hx)) hd⟩
  exact Or.inl ⟨e.exposed hs h (fun _ hx => ha _ (hΔ hx)) (fun _ hx => hg _ (hΔ hx)) hd,
    e.rebate hs (fun _ hx => ha _ (hΔ hx)) (fun _ hx => hb _ (hΔ hx)) (fun _ hx => hg _ (hΔ hx)) hd⟩

end Aster71.Plane.Cramer.Directions
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433] {A B : Form k}
    {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
open Cramer.Directions
variable {μ J : α → ℕ} {ρ : α → k} {u q z : (Frozen k)[X]} {H : ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
section
theorem Firm.tensor_rich (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) (hr : Rows B)
    (hμ : ∀i∈I,mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B))
    (hs : ∀i∈I,J i≠0 → μ i=4 ∧ Strong A B (site i) (value i) (J i) (ρ i))
    (hc : Center (polar k B) u q z) (hp : (polar k B).coeff 3≠0)
    (hb : Beam I (fun i => incl k (site i)) (fun i => incl k (value i)) μ H (polar k B))
    (ha : Roof H (polar k A)) :
    let s := center_width u q
    let t := center_mark (fun i => incl k (site i)) (fun i => incl k (value i)) u q
    let hit := fun x => I.filter (fun i => (g x).eval (site i)=value i)
    ∃ w, ∃ Δ⊆Γ, Γ.card≤Δ.card+4 ∧
      4*132162+s+w+(∑i∈I,center_base (μ i) (t i))=H ∧
      (∀i∈I,J i≠0 → t i=false) ∧
      ((Directions.Exposed I Δ hit μ t J H w s ∧
        Rebate I Δ hit μ J (fun x i => (g x).eval (site i)-value i=ρ i) H w) ∨ ∃d, Embedded I Δ hit μ t J H w s d ∧
       (d=2 → Directions.Second I Δ hit μ t H w s)) := by
  obtain ⟨w,D,e⟩ := h.tensor_envelope hδ hr hμ hs hc hp hb ha
  let G := fun x => (g x).map (incl k)
  let hit := fun x => I.filter (fun i => (g x).eval (site i)=value i)
  have hi : Set.InjOn G ↑Γ := fun _ hx _ hy he =>
    h.inj hx hy (Polynomial.map_injective _ (incl k).injective he)
  have hsite : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hi _ hj h' => h.sites hi hj ((incl k).injective h')
  have hh : ∀x∈Γ,∀i∈I,i∈hit x ↔ (G x).eval (incl k (site i))=incl k (value i) := by
    intro x _ i hi
    simp only [hit,mem_filter,hi,true_and,G,eval_map_apply,(incl k).injective.eq_iff]
  let special := fun x i => (g x).eval (site i)-value i=ρ i
  have hr' : ∀x∈Γ,∀i∈I,special x i → (G x).eval (incl k (site i))-incl k (value i)=incl k (ρ i) := by
    intro x _ i _ he
    rw [show G x=(g x).map (incl k) from rfl,eval_map_apply,←map_sub,he]
  obtain ⟨Δ,hΔ,hv,hb⟩ := e.ledger_rich hsite hi hh hr'
    (fun x hx => le_trans (natDegree_map_le ..) (h.degrees x hx))
  exact ⟨w,Δ,hΔ,hv,e.bound,fun i hi hj => ((e.localize i hi).high hj).2.1,hb⟩

end
section
structure Survey (Γ : Finset k) (g : k → k[X]) (I : Finset α)
    (site value : α → k) (A B : Form k) (μ J : α → ℕ) (ρ : α → k) : Prop where
  strong : ∀i∈I,J i≠0 → μ i=4 ∧ Strong A B (site i) (value i) (J i) (ρ i)
  rare : ∀i∈I,4≤μ i → J i=0 →
    (Γ.filter fun x => (g x).eval (site i)≠value i).card ≤ 2*(2*194310)^2*568
  other : ∀i∈I,J i≠0 →
    (Γ.filter fun x => (g x).eval (site i)≠value i ∧
      (g x).eval (site i)-value i≠ρ i).card ≤ 2*(2*194310)^2*8

theorem Firm.tensor_survey (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) (hr : Rows B)
    (hμ : ∀i∈I,mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    ∃ J ρ, Survey Γ g I site value A B μ J ρ := by
  have hall : ∀i:α, ∃j y, i∈I →
      (j≠0 → μ i=4 ∧ Strong A B (site i) (value i) j y) ∧
      (4≤μ i → j=0 → (Γ.filter fun x => (g x).eval (site i)≠value i).card≤2*(2*194310)^2*568) := by
    intro i
    by_cases hi : i∈I
    · by_cases hm : 4≤μ i
      · by_cases hs : 5≤μ i
        · have hh := h.tensor_miss5 hδ (site i) (value i) ((pow_dvd_pow _ hs).trans (hμ i hi))
          exact ⟨0,0,fun _ => ⟨fun hn => False.elim (hn rfl), fun _ _ => hh.trans Dp⟩⟩
        rcases h.tensor_case hδ hr (site i) (value i) ((pow_dvd_pow _ hm).trans (hμ i hi))
          with hh|⟨j,y,hj⟩
        · exact ⟨0,0,fun _ => ⟨fun hn => False.elim (hn rfl),fun _ _ => hh⟩⟩
        exact ⟨j,y,fun _ => ⟨fun _ => ⟨by omega,hj⟩,fun _ hz => False.elim
          (by have := hj.pos;omega)⟩⟩
      exact ⟨0,0,fun _ => ⟨fun hn => False.elim (hn rfl),fun hg _ => False.elim (hm hg)⟩⟩
    exact ⟨0,0,fun h' => False.elim (hi h')⟩
  choose J ρ hJ using hall
  refine ⟨J,ρ,fun i hi => (hJ i hi).1,fun i hi => (hJ i hi).2,?_⟩
  intro i hi hj
  obtain ⟨hm,hs⟩ := (hJ i hi).1 hj
  have ht := hμ i hi
  rw [hm] at ht
  exact h.tensor_exception hδ ht hs

theorem Survey.center (p : Survey Γ g I site value A B μ J ρ)
    (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hμ : ∀i∈I,mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B))
    (hc : Center (polar k B) u q z) (hp : (polar k B).coeff 3≠0)
    (hb : Beam I (fun i => incl k (site i)) (fun i => incl k (value i)) μ H (polar k B))
    (ha : Roof H (polar k A)) :
    let t := center_mark (fun i => incl k (site i)) (fun i => incl k (value i)) u q
    (∀i∈I,J i=0) ∨ (∑ i∈I, (t i).toNat*μ i) ≤ H+4*center_width u q := by
  by_cases hnone : ∀i∈I,J i=0
  · exact Or.inl hnone
  push Not at hnone
  obtain ⟨i,hi,hj⟩ := hnone
  obtain ⟨hm,hs⟩ := p.strong i hi hj
  exact Or.inr (h.tensor_center hδ hμ ⟨i,hi,hm,_,_,hs⟩ hc hp hb ha)

end
section
theorem Firm.tensor_caps (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=3)
    (hμ : ∀i∈I,mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let H := altitude 132162 (law A B)
    (polar k B).coeff 3≠0 ∧
    Beam I (fun i => incl k (site i)) (fun i => incl k (value i)) μ H (polar k B) ∧
    Roof H (polar k A) := by
  have hh := leading_altitude A h.live 132162
  rw [hB] at hh
  refine ⟨?_,⟨hB.le,?_,?_⟩,polar_cap (by omega),?_⟩
  · rw [←hB,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun he => by rw [he,natDegree_zero] at hB;omega)
  · intro j hj
    by_cases hz : (polar k B).coeff j=0
    · rw [hz,natDegree_zero];omega
    have he : (velocity k (law A B)).coeff 1=B := by simp [law]
    have hv := polar_height (law A B) 132162 1 j (by rwa [he])
    rwa [he] at hv
  · intro i hi
    obtain ⟨_,hp,hx⟩ := center_contact_pow (hμ i hi)
    exact beam_moved _ _ _ hp hx
  intro j hj
  by_cases hz : (polar k A).coeff j=0
  · rw [hz,natDegree_zero];omega
  have he : (velocity k (law A B)).coeff 0= -A := by simp [law]
  have hv := polar_height (law A B) 132162 0 j (by rwa [he,map_neg,coeff_neg,neg_ne_zero])
  rwa [he,map_neg,coeff_neg,natDegree_neg,Nat.add_zero] at hv

theorem Firm.tensor_physical (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=3)
    (hr : Rows B)
    (hμ : ∀i∈I,mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let H := altitude 132162 (law A B)
    let hit := fun x => I.filter (fun i => (g x).eval (site i)=value i)
    ∃ J ρ, Survey Γ g I site value A B μ J ρ ∧
    ∃ s t w, ∃ Δ⊆Γ, Γ.card≤Δ.card+4 ∧
      4*132162+s+w+(∑i∈I,center_base (μ i) (t i))=H ∧
      (∀i∈I,J i≠0 → t i=false) ∧
      ((∀i∈I,J i=0) ∨ (∑ i∈I, (t i).toNat*μ i) ≤ H+4*s) ∧
      ((Directions.Exposed I Δ hit μ t J H w s ∧
        Rebate I Δ hit μ J (fun x i => (g x).eval (site i)-value i=ρ i) H w) ∨
       ∃d, Embedded I Δ hit μ t J H w s d ∧
       (d=2 → Directions.Second I Δ hit μ t H w s)) := by
  obtain ⟨hp,hb,ha⟩ := h.tensor_caps hδ hB hμ
  obtain ⟨u,q,z,hc⟩ := center_exists hp (places_three k)
  obtain ⟨J,ρ,p⟩ := h.tensor_survey hδ hr hμ
  obtain ⟨w,Δ,hΔ,hv,hw,ht,he⟩ := h.tensor_rich hδ hr hμ p.strong hc hp hb ha
  exact ⟨J,ρ,p,center_width u q,center_mark (fun i => incl k (site i))
    (fun i => incl k (value i)) u q,w,Δ,hΔ,hv,hw,ht,p.center h hδ hμ hc hp hb ha,he⟩

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Extra
open MvPolynomial Finset Module
open scoped Classical
variable {k : Type} [Field k] {ι κ : Type} {D B L n p q a s : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
def Cost (k : Type) [Field k] {V : Type} [AddCommGroup V] [Module k V]
    (P : V → Prop) (c : ℕ) : Prop :=
  ∀U:Submodule k V,Module.Finite k U → ∃E:Submodule k V,E≤U ∧
    finrank k U ≤ finrank k E+c ∧ ∀ v∈E,P v

theorem Cost.free {P : V → Prop} (h : ∀v,P v) : Cost k P 0 :=
  fun U _ => ⟨U,le_rfl,by omega,fun v _ => h v⟩

theorem Cost.weaken {P Q : V → Prop} (h : Cost k P n) (h₀ : n≤p)
    (h₁ : ∀v, P v → Q v) : Cost k Q p := by
  intro U hu
  obtain ⟨E,he,hf,hg⟩ := h U hu
  exact ⟨E,he,by omega,fun v hv => h₁ v (hg v hv)⟩

theorem Cost.test (f : V →ₗ[k] W) («Y» : Submodule k W) [Module.Finite k «Y»]
    (hy : ∀v, f v ∈ «Y») (hn : finrank k «Y»≤n) :
    Cost k (fun v => f v=0) n := by
  intro U hu
  letI : Module.Finite k U := hu
  let g := f.comp U.subtype
  let E := LinearMap.ker g
  refine ⟨E.map U.subtype,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rw [Submodule.finrank_map_subtype_eq]
    have hl : LinearMap.range g ≤ «Y» := by
      rintro _ ⟨v,rfl⟩
      exact hy v.val
    have hr := (Submodule.finrank_mono hl).trans hn
    have he := LinearMap.finrank_range_add_finrank_ker g
    unfold E
    omega
  · rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mp hx

theorem Cost.all (I : Finset ι) (P : ι → V → Prop) (c : ι → ℕ)
    (h : ∀i∈I,Cost k (P i) (c i)) : Cost k (fun v => ∀ i∈I,P i v) (∑i∈I,c i) := by
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty];exact Cost.free (by simp)
  | @insert i I hi ih =>
    intro U hu
    obtain ⟨E,he,hf,hg⟩ := h i (mem_insert_self ..) U hu
    letI : Module.Finite k U := hu
    obtain ⟨F,hj,hk,hl⟩ := ih (fun x hx => h x (mem_insert_of_mem hx)) E
      (Module.Finite.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he))
    refine ⟨F,hj.trans he,?_,?_⟩
    · rw [sum_insert hi]
      omega
    intro v hv x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hg v (hj hv)
    · exact hl v hv x hx

def Pay (k : Type) [Field k] (g : ι→Polynomial k) (S T : ι→k)
    (D B L : ℕ) (Γ : Finset ι) (ξ : k) (bonus : ι → ℕ) (e : ℕ) :=
  Cost k (fun f : Aster71.Plane.Cramer.Col D B L → Polynomial k =>
    ∀z∈Γ, (px-pc ξ)^(bonus z) ∣ read (g z) (S z) (T z) f) e

theorem free (g : ι→Polynomial k) (S T : ι→k)
    (D B L : ℕ) (Γ : Finset ι) (ξ : k) :
    Pay k g S T D B L Γ ξ (fun _ => 0) 0 :=
  Cost.free (by simp)

end Aster71.Plane.Cramer.Extra
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler.Tensor.Fine
open Finset MvPolynomial Simple
open Aster71.Plane.Cubic.Grid.Arc (Wide Rect sizes room cap)
open scoped Classical
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {k ι κ : Type} [Field k] {p m n q r s j b u v : ℕ}
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000
structure Frame (ι k : Type) [Field k] where
  labels : Finset ι
  x : ι → Fin 2 → k
  base : PairPoly k
  deg : ∀i,degreeOf i base≤1
  var : ι → k

def Frame.tag (t : Frame ι k) (z : ι) := eval (t.x z) t.base

def Frame.State (t : Frame ι k) (p m r : ℕ) (f : ι → k) : Prop :=
  ∃P : Wide k, sizes P ≤ ![p+m,p+m,0,r] ∧ ∀ z∈t.labels,
    eval (Res.point (t.x z) (t.var z)) P = t.tag z ^ p * f z

variable {t : Frame ι k} {f g : ι → k} {«Y» «Z» W : ι → Polynomial k}

theorem Frame.State.like (hf : t.State p m r f) (he : ∀z∈t.labels,g z=f z) :
    t.State p m r g := by
  obtain ⟨P,hp,hh⟩ := hf
  exact ⟨P,hp,fun z hz => by rw [hh z hz,he z hz]⟩

theorem Frame.State.mul (hf : t.State p m r f) (hg : t.State q n s g) :
    t.State (p+q) (m+n) (r+s) (fun z => f z*g z) := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨Q,hQ,hq⟩ := hg
  refine ⟨P*Q,fun i => (degreeOf_mul_le ..).trans ((Nat.add_le_add (hP i) (hQ i)).trans ?_),
    fun z hz => ?_⟩
  · fin_cases i <;>simp <;>omega
  rw [map_mul,hp z hz,hq z hz,pow_add]
  ring

theorem Frame.State.add (hf : t.State p m r f) (hg : t.State p m r g) :
    t.State p m r (fun z => f z+g z) := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨Q,hQ,hq⟩ := hg
  refine ⟨P+Q,fun i => (degreeOf_add_le ..).trans (max_le (hP i) (hQ i)),fun z hz => ?_⟩
  rw [map_add,hp z hz,hq z hz,mul_add]

theorem Frame.State.sub (hf : t.State p m r f) (hg : t.State p m r g) :
    t.State p m r (fun z => f z-g z) := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨Q,hQ,hq⟩ := hg
  refine ⟨P-Q,fun i => (degreeOf_sub_le ..).trans (max_le (hP i) (hQ i)),fun z hz => ?_⟩
  rw [map_sub,hp z hz,hq z hz,mul_sub]

theorem Frame.State.scale (hf : t.State p m r f) (a : k) :
    t.State p m r (fun z => f z*a) := by
  obtain ⟨P,hP,hp⟩ := hf
  refine ⟨C a*P,fun i => (degreeOf_C_mul_le ..).trans (hP i),fun z hz => ?_⟩
  rw [map_mul,eval_C,hp z hz];ring

theorem Frame.State.extend (hf : t.State p m r f) (hp : p≤q) (hm : m≤n) (hr : r≤s) :
    t.State q n s f := by
  obtain ⟨P,hP,hf⟩ := hf
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hp
  have hw := Res.embed_size (F:=t.base^l) (m:=l) (fun i => (degreeOf_pow_le ..).trans
    (by simpa using Nat.mul_le_mul_left l (t.deg i)))
  refine ⟨P*Res.embed (t.base^l),
    fun i => (degreeOf_mul_le ..).trans ((Nat.add_le_add (hP i) (hw i)).trans ?_),fun z hz => ?_⟩
  · fin_cases i <;>simp <;>omega
  rw [map_mul,hf z hz,Res.embed_read,map_pow,pow_add]
  unfold Frame.tag
  ring

theorem Frame.coef (t : Frame ι k) (F : PairPoly k) (hF : ∀i,degreeOf i F≤m) :
    t.State 0 m 0 (fun z => eval (t.x z) F) := by
  refine ⟨Res.embed F,by rw [zero_add];exact Res.embed_size hF,fun z _ => ?_⟩
  rw [Res.embed_read,pow_zero,one_mul]

theorem Frame.const (t : Frame ι k) (p m r : ℕ) (a : k) : t.State p m r (fun _ => a) := by
  have h := t.coef (C a) (m:=0) (by simp)
  exact (h.extend (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).like fun _ _ => by rw [eval_C]

theorem Frame.sum {S : Finset κ} {F : κ → ι → k}
    (hF : ∀i∈S,t.State p m r (F i)) : t.State p m r (fun z => ∑i∈S,F i z) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using t.const p m r 0
  | @insert x S hx ih =>
    simp only [sum_insert hx]
    exact (hF x (mem_insert_self ..)).add (ih fun i hi => hF i (mem_insert_of_mem hi))

theorem Frame.free (t : Frame ι k) (h : 1≤r) (he : ∀z∈t.labels,t.var z=t.tag z^p*f z) :
    t.State p 0 r f := by
  refine ⟨MvPolynomial.X 3,?_,fun z hz => ?_⟩
  · intro i;fin_cases i <;>simp [sizes,degreeOf_X] <;>omega
  rw [eval_X,←he z hz]
  rfl

end
section
variable {t : Frame ι k} {f g : ι → k} {«Y» «Z» W : ι → Polynomial k}
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000
section
def Admit (t : Frame ι k) (n : ℕ) («Y» : ι → Polynomial k) :=
  ∀i<n,t.State i 0 (i/2) (fun z => («Y» z).coeff i)

theorem Admit.mul (hy : Admit t n «Y») (hz : Admit t n «Z») :
    Admit t n (fun z => «Y» z * «Z» z) := by
  intro i hi
  simp only [Polynomial.coeff_mul]
  refine Frame.sum (F:=fun (u : ℕ×ℕ) z => («Y» z).coeff u.1*(«Z» z).coeff u.2) ?_
  intro u hu
  have he := Finset.mem_antidiagonal.mp hu
  exact ((hy u.1 (by omega)).mul (hz u.2 (by omega))).extend (by omega) le_rfl (by omega)

theorem Admit.sub (hy : Admit t n «Y») (hz : Admit t n «Z») :
    Admit t n (fun z => «Y» z - «Z» z) := by
  intro i hi
  simpa only [Polynomial.coeff_sub] using (hy i hi).sub (hz i hi)

theorem Admit.const (P : Polynomial k) : Admit t n (fun _ => P) :=
  fun i _ => t.const _ _ _ (P.coeff i)

theorem Admit.pow (hy : Admit t n «Y») (j : ℕ) : Admit t n (fun z => «Y» z ^ j) := by
  induction j with
  | zero => simpa only [pow_zero] using (Admit.const (t:=t) (n:=n) 1)
  | succ j ih => simpa only [pow_succ] using ih.mul hy

theorem Admit.theta (hy : Admit t n «Y») : Admit t n (fun z => Euler.theta («Y» z)) := by
  intro i hi
  simpa only [theta_coeff] using (hy i hi).scale (i:k)

theorem Admit.quadratic (hf : Admit t n «Y») (hg : Admit t n «Z»)
    (hF : ∀z∈t.labels,(«Y» z).coeff 0 = 0) (hG : ∀z∈t.labels,(«Z» z).coeff 0=0) :
    t.State n 0 (n/2) (fun z => («Y» z * «Z» z).coeff n) := by
  simp only [Polynomial.coeff_mul]
  refine Frame.sum (F:=fun (u : ℕ×ℕ) z => («Y» z).coeff u.1*(«Z» z).coeff u.2) ?_
  intro u hu
  have he := Finset.mem_antidiagonal.mp hu
  by_cases hl : u.1=0
  · exact (t.const _ _ _ 0).like fun z hz => by rw [hl,hF _ hz,zero_mul]
  by_cases hr : u.2=0
  · exact (t.const _ _ _ 0).like fun z hz => by rw [hr,hG _ hz,mul_zero]
  exact ((hf u.1 (by omega)).mul (hg u.2 (by omega))).extend (by omega) le_rfl (by omega)

theorem Admit.part (hZ : Admit t n «Z») (hW : Admit t n W)
    (h₁ : ∀z∈t.labels,(«Z» z).coeff 0 = 1) (h₀ : ∀z∈t.labels,(W z).coeff 0=0) (j : ℕ) :
    t.State n 0 (n/2) (fun z => Tensor.part n j («Z» z) (W z)) := by
  refine ((hZ.pow j).sub (Admit.const 1)).quadratic hW ?_ h₀
  intro z hz
  change Polynomial.constantCoeff («Z» z^j-1)=0
  simp only [map_sub,map_pow,map_one,show Polynomial.constantCoeff («Z» z)=1 from h₁ z hz,one_pow,sub_self]

theorem Frame.State.down (hf : t.State p 1 r f) (hp : n=p+1)
    (he : ∀z∈t.labels,t.tag z*g z=f z) :
    t.State n 0 r g := by
  obtain ⟨P,hP,hh⟩ := hf
  refine ⟨P,by rw [add_zero,hp];exact hP,fun z hz => ?_⟩
  rw [hp,pow_succ,hh z hz,←he z hz,mul_assoc]

theorem Admit.shift (hy : Admit t n «Y») {i : ℕ} (hi : 0 < i)
    (P : PairPoly k) (hP : ∀j,degreeOf j P≤1) (c : k) :
    t.State (n-1) 1 (n/2) (fun z =>
      eval (t.x z) P * (c * (px^i * «Y» z).coeff n)) := by
  by_cases hn : i≤n
  · have h := ((t.coef P hP).mul ((hy (n-i) (by omega)).scale c)).extend
      (by omega : 0+(n-i)≤n-1) (by decide : 1+0≤1) (by omega : 0+(n-i)/2≤n/2)
    exact h.like fun z _ => by rw [Polynomial.coeff_X_pow_mul',if_pos hn,mul_comm c]
  exact (t.const _ _ _ 0).like fun z _ => by rw [Polynomial.coeff_X_pow_mul',if_neg hn,mul_zero,mul_zero]

theorem Admit.upper (hZ : Admit t n «Z») (hW : Admit t n W)
    {P : Four k} (hP : Aster71.Plane.QuadTaylor.Euler.Simple.narrow P) (m : ℕ) (τ : k) :
    t.State (n-1) 1 (n/2) (fun z =>
      (Tensor.upper P m (t.x z 0) (t.x z 1) τ («Z» z) * W z).coeff n) := by
  simp only [Tensor.upper,Finset.sum_mul,Polynomial.finsetSum_coeff]
  refine Frame.sum (F:= fun (u : ℕ×ℕ) z =>
    (pc (eval ![t.x z 0,t.x z 1] (Aster71.Plane.QuadTaylor.Euler.Simple.pick P u.1 u.2)) *
      (pc (τ^(m-u.2)) * (px^u.1 * («Z» z)^u.2)) * W z).coeff n) ?_
  intro u hu
  apply (((hZ.pow u.2).mul hW).shift (high_pos hu) _ (pick_bound hP u.1 u.2) (τ^(m-u.2))).like
  intro z _
  have hx : ![t.x z 0,t.x z 1] = t.x z := by funext i; fin_cases i <;> rfl
  rw [hx,mul_assoc,mul_assoc,mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]

end
section
theorem Admit.move (hz : Admit t n «Z») (h₁ : ∀z∈t.labels,(«Z» z).coeff 0=1)
    (hp : 0 < n) (ht : ∀z∈t.labels,t.tag z≠0)
    {D N : Four k} (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N) (τ c a : k) (ha : a≠0)
    (he : ∀z∈t.labels,
      t.tag z*(a*(«Z» z).coeff n) =
        (Tensor.upper D 3 (t.x z 0) (t.x z 1) τ («Z» z) * Euler.theta («Z» z)).coeff n -
        (Tensor.upper N 4 (t.x z 0) (t.x z 1) τ («Z» z) * 1).coeff n +
        (t.tag z*c) * Tensor.part n 3 («Z» z) (Euler.theta («Z» z)) -
        t.tag z * Tensor.part n 2 («Z» z) (Euler.theta («Z» z)) -
        t.tag z * Tensor.part n 3 («Z» z) («Z» z-1)) :
    t.State n 0 (n/2) (fun z => («Z» z).coeff n) := by
  have hu := (hz.upper hz.theta hd 3 τ).sub (hz.upper (Admit.const 1) hn 4 τ)
  have hθ (z : ι) (_ : z∈t.labels) : (Euler.theta («Z» z)).coeff 0=0 := by simp [theta_coeff]
  have hq (z : ι) (hx : z∈t.labels) : («Z» z-1).coeff 0=0 := by simp [h₁ z hx]
  have hx := (((hz.part hz.theta h₁ hθ 3).scale c).sub (hz.part hz.theta h₁ hθ 2)).sub
    (hz.part (hz.sub (Admit.const 1)) h₁ hq 3)
  have hy := hu.down (n:=n) (g:=fun z => a*(«Z» z).coeff n -
    (Tensor.part n 3 («Z» z) (Euler.theta («Z» z))*c-Tensor.part n 2 («Z» z) (Euler.theta («Z» z))-Tensor.part n 3 («Z» z) («Z» z-1)))
    (by omega) (by
      intro z h
      rw [mul_sub,he z h]
      ring)
  apply ((hy.add hx).scale a⁻¹).like
  intro z _
  rw [sub_add_cancel,mul_comm a,mul_assoc,mul_inv_cancel₀ ha,mul_one]

private theorem coerce_ne [CharP k 2130706433] {i j : ℕ} (h : i < j) (hj : j≤132162) :
    (i:k) ≠ (j:k) := by
  intro he
  have hz : ((j-i:ℕ):k) = 0 := by rw [Nat.cast_sub h.le,he,sub_self]
  have hh := Nat.le_of_dvd (by omega : 0 < j-i)
    ((CharP.cast_eq_zero_iff k 2130706433 _).mp hz)
  omega

theorem Admit.all [CharP k 2130706433] {D N : Four k}
    (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D < 4) (hN : degreeOf 1 N ≤ 4)
    {a c : PairPoly k}
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=2 then a else 0)+(if j=3 then c else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=3 then a else 0)+(if j=4 then t.base else 0))
    (hp : ∀z∈t.labels,t.tag z≠0)
    (he : ∀z∈t.labels,applyTo («Y» z) (t.x z 0) (t.x z 1) N =
      applyTo («Y» z) (t.x z 0) (t.x z 1) D * Euler.theta («Y» z))
    {J : ℕ} (hj : 2≤J) (hj' : J≤132162)
    (hc : ∀z∈t.labels, ((J:k)+1)*t.tag z = (J:k)*eval (t.x z) c)
    (τ : k) (hτ : ∀z∈t.labels, τ*eval (t.x z) a = -t.tag z)
    (hZ : ∀z,«Z» z=pc τ * «Y» z)
    (h₁ : ∀z∈t.labels,(«Z» z).coeff 0 = 1)
    (hv : ∀z∈t.labels,t.var z=t.tag z^J*(«Z» z).coeff J) :
    Admit t 132163 «Z» := by
  have hjk : (J:k)≠0 := Singular.Fine.Arrow.Origin.small_cast (by omega) (by omega)
  intro n hl
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn₀ : n=0
    · subst n
      exact (t.const _ _ _ 1).like h₁
    by_cases hnJ : n=J
    · subst n
      exact t.free (by omega) hv
    let w : k := ((J:k)+1)/(J:k)
    have hw : w*(J:k)=(J:k)+1 := div_mul_cancel₀ _ hjk
    have hu : ((n:k)+1)-(n:k)*w≠0 := by
      intro eq
      have hx : (n:k)=(J:k) := by
        linear_combination -(J:k)*eq-(n:k)*hw
      rcases lt_or_gt_of_ne hnJ with h|h
      · exact coerce_ne h hj' hx
      · exact coerce_ne h (by omega) hx.symm
    have hi : Admit t n «Z» := fun i h => ih i h (by omega)
    have hpos := Nat.pos_of_ne_zero hn₀
    apply hi.move h₁ hpos hp hd hn τ w _ hu
    intro z hz
    have hx : ![t.x z 0,t.x z 1] = t.x z := by funext i; fin_cases i <;> rfl
    have ht : τ * eval ![t.x z 0,t.x z 1] a = -eval ![t.x z 0,t.x z 1] t.base := by
      rw [hx]
      exact hτ z hz
    have hc' : eval (t.x z) c=t.tag z*w := by
      apply mul_right_cancel₀ hjk
      rw [mul_assoc,hw,mul_comm _ (J:k),←hc z hz,mul_comm]
    have hnorm := normalize (by decide : 2≤4) hD hN hD0 hN0 ht (hZ z)
    rw [he z hz,sub_self,mul_zero] at hnorm
    have hr := read_step hpos (d:=4) (congrArg (fun P : Polynomial k => P.coeff n) hnorm.symm |>.trans
      (Polynomial.coeff_zero _))
    rw [hx,hc'] at hr
    unfold Frame.tag at hr ⊢
    linear_combination hr

end
section
def Layer (t : Frame ι k) (n p : ℕ) («Y» : ι→ Polynomial k) :=
  ∀i<n, t.State (p+i) 0 i (fun z => («Y» z).coeff i)

theorem Layer.mul (hy : Layer t n p «Y») (hz : Layer t n q «Z») :
    Layer t n (p+q) (fun z => «Y» z * «Z» z) := by
  intro i hi
  simp only [Polynomial.coeff_mul]
  refine Frame.sum (F:=fun (u : ℕ×ℕ) z => («Y» z).coeff u.1*(«Z» z).coeff u.2) ?_
  intro u hu
  have he := Finset.mem_antidiagonal.mp hu
  exact ((hy u.1 (by omega)).mul (hz u.2 (by omega))).extend (by omega) le_rfl (by omega)

theorem Layer.const (P : Polynomial k) : Layer t n 0 (fun _ => P) :=
  fun i _ => t.const _ _ _ (P.coeff i)

theorem Layer.pow (hy : Layer t n p «Y») (j : ℕ) : Layer t n (p*j) (fun z => «Y» z ^ j) := by
  induction j with
  | zero => simpa only [pow_zero,mul_zero] using (Layer.const (t:=t) (n:=n) 1)
  | succ j ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul hy

theorem Admit.layer (h : Admit t n «Y») : Layer t n 0 «Y» :=
  fun i hi => (h i hi).extend (by omega) le_rfl (by omega)

theorem Admit.derive (h : Admit t n «Y») : Layer t (n-1) 1 (fun z => («Y» z).derivative) := by
  intro i hi
  apply (((h (i+1) (by omega)).scale (↑(i+1) : k)).extend
    (by omega : i+1≤1+i) le_rfl (by omega : (i+1)/2 ≤ i)).like
  intro z _
  rw [Polynomial.coeff_derivative,Nat.cast_succ]

theorem Admit.restore (h : Admit t n «Z») (a d : k) (he : ∀z, «Y» z = pc a * «Z» z + pc d) :
    Admit t n «Y» := by
  have hd : Admit t n (fun _ => -pc d) := Admit.const _
  have ha := ((Admit.const (t:=t) (pc a)).mul h).sub hd
  intro i hi
  exact (ha i hi).like fun z _ => by simp only [he,sub_neg_eq_add]

theorem Frame.labels_pow (t : Frame ι k) (hu : u≤m) (hv : v≤m) :
    t.State 0 m 0 (fun z => (t.x z 0)^u * (t.x z 1)^v) := by
  have h : ∀i,degreeOf i (MvPolynomial.X 0^u * MvPolynomial.X 1^v : PairPoly k)≤m := by
    intro i
    refine (degreeOf_mul_le ..).trans
      ((Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)).trans ?_)
    fin_cases i <;> simp [degreeOf_X] <;> omega
  exact (t.coef _ h).like fun _ _ => by rw [map_mul,map_pow,map_pow,eval_X,eval_X]

open Cramer
variable {D B L : ℕ}

theorem Admit.read_terms (h : Admit t n «Y») (P : Polynomial k)
    (e : Aster71.Plane.Cramer.Col D B L) (hi : j<n-1) :
    t.State (B+j) L j (fun z =>
       (P * («Y» z ^ e.val.1.1 * («Y» z).derivative ^ e.val.1.2)).coeff j *
          ((t.x z 0)^e.val.2.1 * (t.x z 1)^e.val.2.2)) := by
  obtain ⟨_,hb,ha,hb'⟩ := Aster71.Plane.Cramer.mem_box.mp e.property
  have h₀ : Admit t (n-1) «Y» := fun i h₀ => h i (by omega)
  have hr := (Layer.const P).mul ((h₀.layer.pow e.val.1.1).mul (h.derive.pow e.val.1.2))
  exact ((hr j hi).mul (t.labels_pow ha hb')).extend (by simp;omega) (by omega) (by omega)

theorem Admit.read_state (h : Admit t n «Y») (ξ : k) (G : ι→Polynomial k)
    (hY : ∀z, «Y» z=Polynomial.taylor ξ (G z)) (f : Aster71.Plane.Cramer.Col D B L→Polynomial k) (hi : j<n-1) :
    t.State (B+j) L j (fun z =>
      (Polynomial.taylor ξ (Cramer.read (G z) (t.x z 0) (t.x z 1) f)).coeff j) := by
  have ha := Frame.sum (S:=univ) (fun e _ => h.read_terms (Polynomial.taylor ξ (f e)) e hi)
  apply ha.like
  intro z _
  simp only [Cramer.read,Cramer.pack,map_sum,Cramer.mon,map_mul,map_pow,eval_C,eval_X,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Polynomial.taylor_mul,
    Polynomial.taylor_pow,Polynomial.taylor_C,Polynomial.finsetSum_coeff,hY,Polynomial.taylor_derivative]
  refine sum_congr rfl fun e _ => ?_
  change (Polynomial.taylor ξ (f e) *
    (Polynomial.taylor ξ (G z)^e.val.1.1 * (Polynomial.taylor ξ (G z)).derivative^e.val.1.2 *
    Polynomial.taylor ξ (pc (t.x z 0))^e.val.2.1 * Polynomial.taylor ξ (pc (t.x z 1))^e.val.2.2)).coeff j = _
  rw [Polynomial.taylor_C,Polynomial.taylor_C]
  rw [←map_pow pc,←map_pow pc,mul_assoc _ (pc _) (pc _),←map_mul pc]
  rw [←mul_assoc,Polynomial.coeff_mul_C]

end
end
section
open Cramer Cramer.Extra
open Aster71.Plane.Cubic.Grid.Arc (room_size mem_room)
variable {D B L : ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000
def Frame.at_sites (t : Frame ι k) (c : Rect) :
    room k c →ₗ[k] (↥t.labels→k) where
  toFun P z := eval (Res.point (t.x z.val) (t.var z.val)) P.val
  map_add' P Q := by funext z; simp
  map_smul' a P := by
    funext z
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply,Pi.smul_apply,
      Algebra.smul_def,algebraMap_eq,map_mul,eval_C]
    rfl

def Frame.row (t : Frame ι k) (D B L : ℕ) (ξ : k) (G : ι→Polynomial k) (j : ℕ) :
    (Aster71.Plane.Cramer.Col D B L→Polynomial k) →ₗ[k] (↥t.labels→k) where
  toFun f z := t.tag z.val^(B+j) *
      (Polynomial.taylor ξ (Cramer.read (G z.val) (t.x z.val 0) (t.x z.val 1) f)).coeff j
  map_add' f g := by
    funext z
    simp only [Cramer.read_add,map_add,Polynomial.coeff_add,mul_add,Pi.add_apply]
  map_smul' a f := by
    funext z
    simp only [Cramer.read_smul,map_smul,Polynomial.coeff_smul,RingHom.id_apply,Pi.smul_apply,
      smul_eq_mul]
    ring

theorem Admit.row (h : Admit t n «Y») (ξ : k) (G : ι→Polynomial k)
    (hY : ∀z, «Y» z=Polynomial.taylor ξ (G z)) (hi : j<n-1) (hj : j≤q) :
    Aster71.Plane.Cramer.Extra.Cost k (fun f => t.row D B L ξ G j f=0) ((L+B+q+1)^2*(j+1)) := by
  let c : Rect := ![B+q+L,B+q+L,0,j]
  refine Aster71.Plane.Cramer.Extra.Cost.test (t.row D B L ξ G j) (LinearMap.range (t.at_sites c)) ?_ ?_
  · intro f
    obtain ⟨P,hP,he⟩ := h.read_state ξ G hY f hi
    have hm : P∈room k c := by
      apply mem_room.mpr
      intro i
      exact (hP i).trans (by fin_cases i <;> simp [c] <;> omega)
    exact ⟨⟨P,hm⟩,by funext z; exact he z.val z.property⟩
  · apply (LinearMap.finrank_range_le _).trans
    rw [room_size]
    simp [c,cap,Fin.prod_univ_four]
    exact le_of_eq (by ring)

def cost (B L q : ℕ) := (L+B+q+1)^2*tri q

theorem Admit.pay (h : Admit t n «Y») (ξ : k) (G : ι→Polynomial k)
    (hY : ∀z,«Y» z=Polynomial.taylor ξ (G z)) (ht : ∀z∈t.labels,t.tag z≠0)
    (D B L : ℕ) (Γ : Finset ι) (hq : q≤n-1) :
    Pay k G (fun z => t.x z 0) (fun z => t.x z 1) D B L Γ ξ
      (fun z => if z∈t.labels then q else 0) (cost B L q) := by
  have hc := Aster71.Plane.Cramer.Extra.Cost.all (range q) (fun j f => t.row D B L ξ G j f=0)
    (fun j => (L+B+q+1)^2*(j+1)) (fun j hj =>
      h.row ξ G hY ((mem_range.mp hj).trans_le hq) (mem_range.mp hj).le)
  refine hc.weaken ?_ ?_
  · rw [←mul_sum,cost,←sum_tri,Finset.sum_range_succ']
    simp
  intro f hf z _
  dsimp only
  split
  · rename_i hz
    apply shift_dvd
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    have he := congrFun (hf i (mem_range.mpr hi)) ⟨z,hz⟩
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (ht z hz))
  · simp

end
end
end Aster71.Plane.QuadTaylor.Euler.Tensor.Fine
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
section
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}
open Origin
open Euler.Tensor.Fine (Frame Admit cost)
local notation "mc" => MvPolynomial.C
local notation "ev" => MvPolynomial.eval
variable {r ρ : k} {J : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
def stable_tag (A : Form k) (ξ r s t : k) : Prop :=
  ev ![s,t] (Euler.Simple.pick (drift ξ r A) 0 4)≠0

theorem Firm.bad_tag [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hs : Strong A B ξ r J ρ) :
    (Γ.filter fun z => ¬stable_tag A ξ r (S z) (T z)).card≤2*(2*194310)^2*8 := by
  exact label_bound h hδ (filter_subset ..) hs.high
    (Euler.Simple.pick_bound (narrow_drift ξ r h.num.2) 0 4)
    (fun z hz => not_not.mp (mem_filter.mp hz).2)

theorem Firm.regular_value (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1))
    (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B))
    (hs : Strong A B ξ r J ρ)
    (z : k) (hz : z∈Γ) (hm : (g z).eval ξ≠r) (hb : stable_tag A ξ r (S z) (T z)) :
    (g z).eval ξ-r=ρ := by
  obtain ⟨_,hN,D,hD,_⟩ := Origin.face h hδ ht
  exact hs.miss_value (on_face h hD hN z hz hm) hb

theorem Firm.branch_pay [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B) (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1))
    (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B))
    (hs : Strong A B ξ r J ρ) (hj : 2≤J)
    (D b L q : ℕ) (hq : q≤132162) (Δ : Finset k) :
    let «Z» := Γ.filter fun z => (g z).eval ξ≠r ∧ stable_tag A ξ r (S z) (T z)
    Extra.Pay k g S T D b L Δ ξ (fun z => if z∈«Z» then q else 0) (cost b L q) := by
  intro «Z»
  obtain ⟨_,hN,P,hP,hd,hD,h₀⟩ := Origin.face h hδ ht
  let «Y» (z : k) := taylor ξ (g z)-C r
  let W (z : k) := C (ρ⁻¹)*«Y» z
  let U := Euler.Simple.pick (drift ξ r A) 0 4
  let V := Euler.Simple.pick (drift ξ r A) 0 3
  let T₀ := Euler.Simple.pick (drift ξ r B) 1 3
  let t : Frame k k := ⟨«Z»,fun z => ![S z,T z],U,
    Euler.Simple.pick_bound (narrow_drift ξ r h.num.2) 0 4,
    fun z => (ev ![S z,T z] U)^J*(W z).coeff J⟩
  have hb (z : k) (hz : z∈t.labels) : t.tag z≠0 := (mem_filter.mp hz).2.2
  have ha : Admit t 132163 W := by
    refine Euler.Tensor.Fine.Admit.all hd (narrow_drift ξ r h.num.2) hD
      ((drift_degree ..).trans (by omega : degreeOf 1 A≤4)) h₀ hN hb («Y»:=«Y») ?_
        hj hs.le ?_ ρ⁻¹ ?_ (fun z => rfl) ?_ (fun z _ => rfl)
    · intro z hz
      exact drift_flow h hP z (mem_filter.mp hz).1
    · intro z hz
      have he := congrArg (ev (t.x z)) hs.resonance
      rw [map_mul,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_C] at he
      exact he
    · intro z hz
      have he := congrArg (ev (t.x z)) hs.root
      rw [map_add,map_mul,MvPolynomial.eval_C,map_zero] at he
      change ev (t.x z) V+ρ*ev (t.x z) U=0 at he
      rw [eq_neg_of_add_eq_zero_left he,mul_neg,inv_mul_cancel_left₀ hs.ne]
      rfl
    · intro z hz
      obtain ⟨hz,hm,hu⟩ := mem_filter.mp hz
      have he := h.regular_value hδ ht hs z hz hm hu
      rw [show W z=C (ρ⁻¹)*(taylor ξ (g z)-C r) from rfl,coeff_C_mul,coeff_sub,
        taylor_coeff_zero,coeff_C_zero,he,inv_mul_cancel₀ hs.ne]
  have hr := ha.restore («Y»:=fun z => taylor ξ (g z)) ρ r (fun z => by
    dsimp only [W,«Y»]
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hs.ne,map_one,one_mul,sub_add_cancel])
  exact hr.pay ξ g (fun z => rfl) hb D b L Δ hq

end
section
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
section
namespace Pent
open MvPolynomial
variable {a b c e:PairPoly k}

def Along (a b:PairPoly k) := ∃x:k,b=mc x*a

theorem const_of_quiet (a:PairPoly k) (h:∀i,degreeOf i a =0) :
    ∃x:k,a=mc x := by
  refine ⟨a.coeff 0,vars_eq_empty_iff_eq_C.mp ?_⟩
  exact Finset.eq_empty_of_forall_notMem (fun i hi=>mem_vars_iff_degreeOf_ne_zero.mp hi (h i))

theorem bilinear_square (ha:a≠0) (hd:∀i,degreeOf i a ≤ 1) :
    Squarefree a := by
  rintro P ⟨Q,hQ⟩
  have h : P*P*Q≠0 := hQ ▸ ha
  have hp' := left_ne_zero_of_mul h
  have hp := left_ne_zero_of_mul hp'
  obtain ⟨x,rfl⟩ := const_of_quiet P (fun i=>by
    have hn := hd i
    rw [hQ,degreeOf_mul_eq hp' (right_ne_zero_of_mul h),degreeOf_mul_eq hp hp] at hn
    omega)
  exact (isUnit_iff_ne_zero.mpr (show x≠0 by intro e;rw [e,map_zero] at hp;exact hp rfl)).map mc

theorem quiet_factor (ha:a≠0) (hd:∀i,degreeOf i a ≤ 1)
    (F:PairPoly k) (hF:∀i,degreeOf i F ≤ 1) (h:b^2=a*F) : Along a b := by
  by_cases hb:b=0
  · exact ⟨0,by simp [hb]⟩
  obtain ⟨Q,hq⟩ := (bilinear_square ha hd).isRadical 2 b ⟨F,h⟩
  have hn : a*Q≠0 := hq ▸ hb
  have ht : b*Q=F := by
    apply mul_left_cancel₀ ha
    rw [←h,hq]
    ring
  obtain ⟨x,hx⟩ := const_of_quiet Q (fun i=>by
    have hi := hF i
    have hh := right_ne_zero_of_mul hn
    rw [← ht,degreeOf_mul_eq hb hh,hq,degreeOf_mul_eq ha hh] at hi
    omega)
  exact ⟨x,by rw [hq,hx,mul_comm]⟩

theorem scale_linear {f g r : PairPoly k} (x y z:k)
    (hf:∀i,degreeOf i f ≤ 1) (hg:∀i,degreeOf i g ≤ 1) (hr:∀i,degreeOf i r ≤ 1) :
    ∀i,degreeOf i (mc x*f+mc y*g+mc z*r) ≤ 1 := by
  intro i
  refine (degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le ?_ ?_)) ?_)
  · exact (degreeOf_C_mul_le ..).trans (hf i)
  · exact (degreeOf_C_mul_le ..).trans (hg i)
  · exact (degreeOf_C_mul_le ..).trans (hr i)

theorem drop_scalar {u:k} (hu:u≠0) {P F:PairPoly k} (h:mc u*P=F) :
    P=mc u⁻¹*F := by
  rw [←h,←mul_assoc,←map_mul,inv_mul_cancel₀ hu,map_one,one_mul]

theorem res_along [CharP k 2130706433] (ha:a≠0) (he:Along a e)
    (hd:∀i,degreeOf i a ≤ 1) (hb:∀i,degreeOf i b ≤ 1) (hc:∀i,degreeOf i c ≤ 1)
    {j:ℕ} (hj:j ≤ 132162) (hz:quadRes a b c e j=0) : Along a b ∧ Along a c := by
  obtain ⟨s,rfl⟩ := he
  let x := (j:k)*s
  let r := (j:k)+2
  have h1 : (j:k)+1≠0 := by simpa using Cubic.Grid.EulerFive.plus_live (k:=k) hj (u:=1) Dp Dp
  have h2 : r≠0 := by simpa [r] using Cubic.Grid.EulerFive.plus_live (k:=k) hj (u:=2) Dp Dp
  let P := mc (x^2)*a+mc ((2-r)*x)*b+mc (r^2)*c
  have h : mc ((j:k)+1)*b^2 = a*P := by
    unfold P x r
    unfold quadRes at hz
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] at hz ⊢
    linear_combination -hz
  have hQ : b^2 = a*(mc ((j:k)+1)⁻¹ * P) := by
    rw [drop_scalar h1 h,mul_left_comm]
  have hu := quiet_factor ha hd _ (fun i=>(degreeOf_C_mul_le ..).trans
    (scale_linear (x^2) ((2-r)*x) (r^2) hd hb hc i)) hQ
  refine ⟨hu,?_⟩
  obtain ⟨y,rfl⟩ := hu
  let w := ((j:k)+1)*y^2-x^2-(2-r)*x*y
  have hv : mc (r^2)*c = mc w*a := by
    apply mul_left_cancel₀ ha
    unfold w
    unfold P at h
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] at h ⊢
    linear_combination -h
  exact ⟨(r^2)⁻¹*w,by rw [drop_scalar (pow_ne_zero _ h2) hv,map_mul,mul_assoc]⟩
end Pent

end
section
namespace Pent

abbrev ice (k:Type) [Field k] := algebraMap (Salt k) (Frozen k)
def mirror (k:Type) [Field k] : Frozen k →+* Frozen k :=
  IsFractionRing.lift (g:=(ice k).comp (MvPolynomial.expand 2).toRingHom)
    ((IsFractionRing.injective (Salt k) (Frozen k)).comp
      (MvPolynomial.expand_injective (by decide:0<2)))

theorem mirror_ice (a:PairPoly k) :
    mirror k (ice k a)=ice k (MvPolynomial.expand 2 a) :=
  IsFractionRing.lift_algebraMap _ _

theorem mirror_incl (a:k) : mirror k (incl k a)=incl k a := by
  change mirror k (ice k (mc a)) = ice k (mc a)
  rw [mirror_ice]
  simp

open MvPolynomial
variable {a b:PairPoly k} {u v:Fin 2→₀ℕ}

theorem separate (ha:∀i,degreeOf i a ≤ 1) (b:PairPoly k) (hu:∀i,u i ≤ 1) :
    (a*MvPolynomial.expand 2 b).coeff (u+2•v)=a.coeff u*b.coeff v := by
  have hsum : a*MvPolynomial.expand 2 b =
      ∑x∈a.support, ∑y∈b.support, MvPolynomial.monomial (x+2•y) (a.coeff x*b.coeff y) := by
    conv => lhs; rw [a.as_sum,b.as_sum]
    simp only [map_sum,MvPolynomial.expand_monomial,sum_mul,mul_sum,MvPolynomial.monomial_mul_monomial]
    exact sum_comm
  rw [hsum,MvPolynomial.coeff_sum]
  rw [sum_eq_single u]
  · rw [MvPolynomial.coeff_sum,sum_eq_single v]
    · simp
    · intro y hy h
      have hv : u+2•y ≠ u+2•v := by
        intro he
        apply h
        ext i
        have eq := DFunLike.congr_fun he i
        simp only [Finsupp.add_apply,two_smul] at eq
        omega
      simp [MvPolynomial.coeff_monomial,hv,Ne.symm hv]
    · intro h
      simp [MvPolynomial.notMem_support_iff.mp h]
  · intro x hx h
    rw [MvPolynomial.coeff_sum]
    apply sum_eq_zero
    intro y _
    have hv : x+2•y ≠ u+2•v := by
      intro he
      apply h
      ext i
      have eq := DFunLike.congr_fun he i
      simp only [Finsupp.add_apply,two_smul] at eq
      have := (monomial_le_degreeOf i hx).trans (ha i)
      have := hu i
      omega
    simp [MvPolynomial.coeff_monomial,hv,Ne.symm hv]
  · intro h
    simp [MvPolynomial.notMem_support_iff.mp h]

theorem parallel (ha:∀i,degreeOf i a ≤ 1) (hb:∀i,degreeOf i b ≤ 1) (hn:a≠0)
    (he:ice k a * mirror k (ice k b)=ice k b * mirror k (ice k a)) : Along a b := by
  rw [mirror_ice,mirror_ice,←map_mul,←map_mul] at he
  have he' := IsFractionRing.injective (Salt k) (Frozen k) he
  obtain ⟨v,hv⟩ := MvPolynomial.support_nonempty.mpr hn
  have hv' := MvPolynomial.mem_support_iff.mp hv
  refine ⟨b.coeff v/a.coeff v,?_⟩
  ext u
  rw [MvPolynomial.coeff_C_mul]
  by_cases hu:∀i,u i ≤ 1
  · have eq := congrArg (fun P:PairPoly k => P.coeff (u+2•v)) he'
    rw [separate ha _ hu,separate hb _ hu] at eq
    rw [div_mul_eq_mul_div,eq_div_iff hv',←eq,mul_comm]
  have hp (P:PairPoly k) (h:∀i,degreeOf i P ≤ 1) : P.coeff u=0 := by
    by_contra hn'
    exact hu (fun i=>(monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hn')).trans (h i))
  rw [hp b hb,hp a ha,mul_zero]
end Pent

end
section
namespace Pent
variable {P Q : (Frozen k)[X][X]}
def twist (P:(Frozen k)[X][X]) := P.map (mapRingHom (mirror k))

theorem twist_ne (hp:P≠0) : twist P≠0 := by
  intro h
  apply hp
  ext i j
  have eq := congrArg (fun V:(Frozen k)[X][X] => (V.coeff i).coeff j) h
  simp [twist,mapRingHom] at eq
  exact eq

theorem twist_scalar (hp:P≠0) (hd:P∣twist P) :
    ∃ r:Frozen k,twist P=C (C r)*P := by
  obtain ⟨R,hR⟩ := hd
  have hh := twist_ne hp
  have hr : R≠0 := right_ne_zero_of_mul (hR ▸ hh)
  have hz : R.natDegree=0 := by
    have ht : (twist P).natDegree ≤ P.natDegree := natDegree_map_le ..
    rw [hR,natDegree_mul hp hr] at ht
    omega
  have hc := eq_C_of_natDegree_eq_zero hz
  rw [hc,mul_comm P] at hR
  have h0 : R.coeff 0≠0 := by intro he;rw [he,map_zero,zero_mul] at hR;exact hh hR
  have h1 := congrArg (fun V:(Frozen k)[X][X] => V.coeff P.natDegree) hR
  change (twist P).coeff _ = _ at h1
  rw [twist,coeff_map] at h1
  change (P.coeff P.natDegree).map (mirror k) = (C (R.coeff 0)*P).coeff _ at h1
  rw [coeff_C_mul] at h1
  have hn := natDegree_map_le (f:=mirror k) (p:=P.coeff P.natDegree)
  rw [h1,natDegree_mul h0 (show P.coeff P.natDegree≠0 from leadingCoeff_ne_zero.mpr hp)] at hn
  have hr' := eq_C_of_natDegree_eq_zero (show (R.coeff 0).natDegree=0 by omega)
  exact ⟨_,hR.trans (congrArg (fun z => C z * P) hr')⟩

theorem picked {r:Frozen k} (h:twist (polar k A)=C (C r)*polar k A) (i j:ℕ) :
    mirror k (ice k (Aster71.Plane.QuadTaylor.Euler.Simple.pick A i j))=r*ice k (Aster71.Plane.QuadTaylor.Euler.Simple.pick A i j) := by
  have he := congrArg (fun V:(Frozen k)[X][X] => (V.coeff j).coeff i) h
  change ((twist (polar k A)).coeff _).coeff _ = ((C (C r)*polar k A).coeff _).coeff _ at he
  rw [twist,coeff_map,coeff_C_mul,coeff_C_mul] at he
  change (((polar k A).coeff j).map (mirror k)).coeff i = _ at he
  rw [coeff_map,polar_pick] at he
  exact he

open Cubic.Fuss

theorem attach_factor {a:PairPoly k} (h:∀i j,Along a (Aster71.Plane.QuadTaylor.Euler.Simple.pick A i j)) : attach k a ∣ A := by
  rw [reassemble A]
  refine Finset.dvd_sum (fun p _=>?_ )
  obtain ⟨x,hx⟩ := h p.1 p.2
  rw [hx,map_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _

theorem pinned {a:PairPoly k} (h:∀i j,Along a (Aster71.Plane.QuadTaylor.Euler.Simple.pick A i j)) (ha:IsUnit (attach k a))
    (g:k[X]) (s t:k) : applyTo g 0 0 A=applyTo g s t A := by
  obtain ⟨r,_,hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp ha
  rw [reassemble A,map_sum,map_sum]
  refine sum_congr rfl (fun p _=>?_)
  obtain ⟨x,hx⟩ := h p.1 p.2
  rw [hx,map_mul (Cubic.Fuss.attach k),hr]
  simp [applyTo,Cubic.Fuss.attach]
end Pent

end
end
section
open Pent
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
namespace Pent

theorem find_pick (hA:A≠0) : ∃i j,Aster71.Plane.QuadTaylor.Euler.Simple.pick A i j≠0 := by
  by_contra! hn
  apply hA
  rw [Cubic.Fuss.reassemble A]
  simp [hn]

theorem double_prime {K:Type} [Field K] {U P V Q:K[X][X]}
    (hr:IsRelPrime P U) (he:U*Q=V*P) : P∣Q := by
  letI : GCDMonoid (K[X][X]) := UniqueFactorizationMonoid.toGCDMonoid _
  apply hr.dvd_of_dvd_mul_left
  rw [he]
  exact dvd_mul_left ..

theorem relation (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hB:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hl:B≠0) (hr:IsRelPrime A B)
    (ht:polar k A * twist (polar k B)=twist (polar k A)*polar k B) :
    ∃a:PairPoly k,IsUnit (Cubic.Fuss.attach k a) ∧
      (∀i j,Along a (Aster71.Plane.QuadTaylor.Euler.Simple.pick A i j)) ∧ (∀i j,Along a (Aster71.Plane.QuadTaylor.Euler.Simple.pick B i j)) := by
  have hb := (map_ne_zero_iff _ (polar_injective k)).mpr hl
  have hd : polar k B ∣ twist (polar k B) := double_prime (polar_prime hr.symm) ht
  obtain ⟨r,hr'⟩ := twist_scalar hb hd
  have hu : twist (polar k A)=C (C r)*polar k A := by
    apply mul_right_cancel₀ hb
    rw [←ht,hr']
    ring
  obtain ⟨m,n,ha⟩ := find_pick hl
  let a := Aster71.Plane.QuadTaylor.Euler.Simple.pick B m n
  have helper {P:Form k} (hp:Aster71.Plane.QuadTaylor.Euler.Simple.narrow P) (hc:twist (polar k P)=C (C r)*polar k P)
      (i j:ℕ) : Along a (Aster71.Plane.QuadTaylor.Euler.Simple.pick P i j) := by
    apply parallel (pick_bound hB m n) (pick_bound hp i j) ha
    rw [picked hr' m n,picked hc i j]
    ring
  have h1 := helper hA hu
  have h2 := helper hB hr'
  exact ⟨a,hr (attach_factor h1) (attach_factor h2),h1,h2⟩
end Pent

theorem Firm.disparity [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hA : degreeOf 1 A ≤ 8) (hB:degreeOf 1 B ≤ 6) :
    polar k A * twist (polar k B) ≠ twist (polar k A)*polar k B := by
  intro ht
  obtain ⟨a,ha,h1,h2⟩ := relation h.num.2 h.den.2 h.live h.reduced ht
  have h' : Firm Γ g (fun _=>0) (fun _=>0) I site value A B := by
    refine ⟨h.large,h.size,h.hits,h.sites,h.inj,h.degrees,h.live,h.reduced,h.num,h.den,?_,?_⟩
    · intro z hz
      rw [pinned h1 ha _ (S z) (T z),pinned h2 ha _ (S z) (T z)]
      exact h.equation z hz
    intro z hz
    rw [pinned h2 ha _ (S z) (T z)]
    exact h.reg z hz
  have hx : ∀i,degreeOf i (mx 0:PairPoly k) ≤ 1 := by intro i;simp [MvPolynomial.degreeOf_X]; split <;> omega
  have hh := label_width h' (by decide : 1 ≤ 8) hA (by omega) (Finset.Subset.refl Γ)
    (MvPolynomial.X_ne_zero _) hx (fun z _=>by simp)
  have := h.large
  omega

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
section
theorem sum_order (hs:Set.InjOn site ↑I) (hg:g≠0)
    (h:∀i∈I,(«X»-C (site i))^(μ i)∣g) : (∑i∈I,μ i) ≤ g.natDegree := by
  have he : (∏ i∈I,(«X»-C (site i))^(μ i))∣g := by
    refine Finset.prod_dvd_of_coprime ?_ h
    intro i hi j hj hne
    have hu := Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=K))
      (show site i ≠ site j from fun e => hne (hs hi hj e))
    exact hu.pow
  have hd := natDegree_le_of_dvd he hg
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at hd
  simpa [natDegree_pow] using hd

theorem weighted_eval (hw:weighted P N H) (hg:g.natDegree ≤ N) :
    (P.eval g).natDegree ≤ H := by
  rw [eval_eq_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h := hw i (mem_support_iff.mp hi)
  exact (natDegree_mul_le ..).trans
    ((Nat.add_le_add_left ((natDegree_pow_le ..).trans (Nat.mul_le_mul_left i hg)) _).trans h)

theorem ordinary_eval (hw:Koala29.Contact.Syl.ordinary P m) (hg:«X»∣g) :
    «X»^m ∣ P.eval g := by
  rw [eval_eq_sum]
  apply Finset.dvd_sum
  intro j _
  have he := mul_dvd_mul (hw j) (pow_dvd_pow_of_dvd hg j)
  rw [←pow_add] at he
  exact (pow_dvd_pow _ (by omega : m ≤ m-j+j)).trans he

theorem center_eval (P:K[X][X]) (a b:K) (g:K[X]) :
    (moved a b P).eval (taylor a g-C b) = taylor a (P.eval g) := by
  rw [moved_def,taylor_eval_sub,eval_map]
  exact eval₂_at_apply (p:=P) (taylorAlgHom a).toRingHom g

theorem uncenter {u:K[X]} (h : «X»^m ∣ taylor α u) : («X»-C α)^m∣u := by
  obtain ⟨p,hp⟩ := h
  refine ⟨taylor (-α) p,?_⟩
  have hz := congrArg (taylor (-α)) hp
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
    map_neg,sub_eq_add_neg] using hz

theorem second (hg:g.coeff 0=0) : «X»^2∣g-«X»*g.derivative := by
  rw [X_pow_dvd_iff]
  intro i hi
  interval_cases i
  · simp [hg]
  · simp [coeff_derivative]

theorem mark (hg:g.eval α=r) (hp:Koala29.Contact.Syl.ordinary (moved α r P) (m-1))
    (hh:0<m → Koala29.Contact.Syl.ordinary (C «X»*moved α r U-«X»*moved α r P) (m-1+2)) :
    («X»-C α)^m ∣ U.eval g-g.derivative*P.eval g := by
  by_cases hm:m=0
  · simp [hm]
  let y:=taylor α g-C r
  have hy : y.coeff 0=0 := by simp [y,taylor_coeff_zero,hg]
  have hx : «X»∣y := X_dvd_iff.mpr hy
  have hn := ordinary_eval (hh (by omega)) hx
  rw [eval_sub,eval_mul,eval_mul,eval_C,eval_X] at hn
  have hm' := mul_dvd_mul (second hy) (ordinary_eval hp hx)
  rw [←pow_add,add_comm] at hm'
  have hu := dvd_add hn hm'
  rw [show m-1+2=m+1 by omega,pow_succ'] at hu
  apply uncenter
  rw [map_sub,taylor_mul,taylor_derivative,←center_eval U α r,←center_eval P α r]
  have eq : derivative y=derivative (taylor α g) := by simp [y]
  rw [←eq]
  apply (mul_dvd_mul_iff_left X_ne_zero).mp
  convert hu using 1
  ring

end
section
structure Ratio (P Q:K[X][X]) (β γ:K[X]) (G:K[X][X]) : Prop where
  hp : P=C β*G
  hq : Q=C γ*G
  den : β≠0
  num : γ≠0
  cop : IsRelPrime β γ
  eq : β.natDegree=γ.natDegree
  deg : G.natDegree=3

theorem ratio_exists (hp:P.natDegree=3) (hq:Q.natDegree=3)
    (hl:(P.coeff 3).natDegree=(Q.coeff 3).natDegree)
    (hc:C (P.coeff 3)*Q=C (Q.coeff 3)*P) : ∃β γ G, Ratio P Q β γ G := by
  have hp' : P.coeff 3≠0 := by rw [←hp,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (by intro e; simp [e] at hp)
  have hq' : Q.coeff 3≠0 := by rw [←hq,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (by intro e; simp [e] at hq)
  obtain ⟨β,γ,hβ,hγ,hd⟩ := extract_gcd (P.coeff 3) (Q.coeff 3)
  let w := GCDMonoid.gcd (P.coeff 3) (Q.coeff 3)
  change P.coeff 3=w*β at hβ
  change Q.coeff 3=w*γ at hγ
  have hw : w≠0 := left_ne_zero_of_mul (hβ ▸ hp')
  have h1 : β≠0 := right_ne_zero_of_mul (hβ ▸ hp')
  have h2 : γ≠0 := right_ne_zero_of_mul (hγ ▸ hq')
  have hrel := gcd_isUnit_iff_isRelPrime.mp hd
  rw [hβ,hγ,natDegree_mul hw h1,natDegree_mul hw h2] at hl
  rw [hβ,hγ,map_mul,map_mul,mul_assoc,mul_assoc] at hc
  have h₀ := mul_left_cancel₀ (show C w≠0 by simpa using hw) hc
  have h₁ : C β ∣ P := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have h := congrArg (fun R:K[X][X] => R.coeff i) h₀
    simp only [coeff_C_mul] at h
    apply hrel.dvd_of_dvd_mul_left
    rw [←h]
    exact dvd_mul_right ..
  obtain ⟨G,hG⟩ := h₁
  have hG' : G≠0 := right_ne_zero_of_mul (show C β*G≠0 by
    rw [←hG];intro e;simp [e] at hp)
  have hb' : C β≠0 := by simpa using h1
  refine ⟨β,γ,G,hG,?_,h1,h2,hrel,by omega,?_⟩
  · apply mul_left_cancel₀ hb'
    rw [h₀,hG,mul_left_comm]
  rw [hG,natDegree_mul hb' hG',natDegree_C,zero_add] at hp
  exact hp

theorem Ratio.det (h:Ratio P Q β γ G) : C γ*P=C β*Q := by rw [h.hp,h.hq,mul_left_comm]

theorem Ratio.reduce (h:Ratio P Q β γ G) {u v:K[X]} (h₀:γ*u=β*v) :
    β∣u := by
  apply h.cop.dvd_of_dvd_mul_left
  rw [h₀]
  exact dvd_mul_right ..

theorem Ratio.not_both (h:Ratio P Q β γ G) (α:K) :
    β.eval α≠0 ∨ γ.eval α≠0 := by
  by_contra! hh
  exact (prime_X_sub_C α).not_unit
    (h.cop (dvd_iff_isRoot.mpr hh.1) (dvd_iff_isRoot.mpr hh.2))

def defect (U V:K[X][X]) (β γ:K[X]) := C γ*U-C β*V

theorem Ratio.defect_ne (h:Ratio P Q β γ G) (he:U*Q≠V*P) : Aster71.Plane.Cramer.Pentagon.defect U V β γ≠0 := by
  intro hd
  apply he
  have hh := sub_eq_zero.mp hd
  rw [h.hp,h.hq,←mul_assoc,←mul_assoc,mul_comm U,mul_comm V,hh]

end
end Aster71.Plane.Cramer.Pentagon
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
section
namespace Pent
variable {a b c e:PairPoly k} {u v:Frozen k}

def Linked (u v:Frozen k) (a:PairPoly k) :=
  v*ice k a = u*mirror k (ice k a)

theorem Linked.along (h:Linked u v a) (hb:Along a b) : Linked u v b := by
  obtain ⟨x,rfl⟩ := hb
  unfold Linked
  rw [map_mul,map_mul]
  have hi : mirror k (ice k (mc x))=ice k (mc x) := mirror_incl x
  rw [hi,mul_left_comm v,mul_left_comm u,h]

theorem Linked.nonzero (h:Linked u v a) (hz:u≠0∨v≠0) (ha:a≠0) : u≠0 := by
  intro e
  have hv := hz.resolve_left (not_not.mpr e)
  have hh := (map_ne_zero_iff _ (IsFractionRing.injective (Salt k) (Frozen k))).mpr ha
  exact mul_ne_zero hv hh (h.trans (by rw [e,zero_mul]))

theorem Linked.proportional (h:Linked u v a) (he:Linked u v e) (hz:u≠0∨v≠0) (ha:a≠0)
    (h1:∀i,degreeOf i a ≤ 1) (h2:∀i,degreeOf i e ≤ 1) : Along a e := by
  refine parallel h1 h2 ha ?_
  apply mul_left_cancel₀ (h.nonzero hz ha)
  unfold Linked at h he
  rw [mul_left_comm u,←he,mul_left_comm u,←h]
  ring

theorem res_empty [CharP k 2130706433] {j:ℕ} (hj:j ≤ 132162)
    (hh:quadRes 0 b c e j=0) : Along e b := by
  have he : (mc (j:k)*e+b)*(mc (j:k)*e-mc ((j:k)+1)*b)=0 := by
    unfold quadRes at hh
    simp only [map_add,map_one,map_ofNat] at hh ⊢
    linear_combination hh
  rcases mul_eq_zero.mp he with h|h
  · exact ⟨-(j:k),by rw [map_neg,neg_mul];exact eq_neg_of_add_eq_zero_right h⟩
  have h1 : (j:k)+1≠0 := by simpa using Cubic.Grid.EulerFive.plus_live (k:=k) hj (u:=1) Dp Dp
  exact ⟨((j:k)+1)⁻¹*(j:k),by rw [drop_scalar h1 (sub_eq_zero.mp h).symm,map_mul,mul_assoc]⟩

theorem Linked.failure [CharP k 2130706433] (h:Linked u v a) (he:Linked u v e)
    (hz:u≠0∨v≠0)
    (hd:∀i,degreeOf i a ≤ 1) (hb:∀i,degreeOf i b ≤ 1) (hc:∀i,degreeOf i c ≤ 1)
    (hw:∀i,degreeOf i e ≤ 1)
    (hf:¬((a≠0∨b≠0) ∧ ∀j:ℕ,1 ≤ j → j ≤ 132162 → quadRes a b c e j≠0)) :
    Linked u v b ∧ (a≠0 → Linked u v c) := by
  by_cases h0:a≠0∨b≠0
  · have h1 : ¬(∀j:ℕ,1 ≤ j → j ≤ 132162 → quadRes a b c e j≠0) := fun hn=>hf ⟨h0,hn⟩
    push Not at h1
    obtain ⟨j,_,hj,hr⟩ := h1
    by_cases ha:a=0
    · subst a
      exact ⟨he.along (res_empty hj hr),fun h=>False.elim (h rfl)⟩
    obtain ⟨hu,hv⟩ := res_along ha (h.proportional he hz ha hd hw) hd hb hc hj hr
    exact ⟨h.along hu,fun _=>h.along hv⟩
  push Not at h0
  exact ⟨by simp [Linked,h0.2],fun hn=>False.elim (hn h0.1)⟩
end Pent

end
section
namespace Pent
open Koala29.Contact.Syl Pentagon
variable {β γ:(Frozen k)[X]} {G:(Frozen k)[X][X]}

theorem twist_moved (a b:k) (P:(Frozen k)[X][X]) :
    moved (incl k a) (incl k b) (twist P) = twist (moved (incl k a) (incl k b) P) := by
  rw [moved_def,moved_def,twist,twist,map_taylor]
  have h : mapRingHom (mirror k) (C (incl k b))=C (incl k b) := by
    change Polynomial.map _ _ = _
    rw [map_C,mirror_incl]
  rw [h,Polynomial.map_map,Polynomial.map_map]
  have hc : (taylorAlgHom (incl k a)).toRingHom.comp (mapRingHom (mirror k)) =
      (mapRingHom (mirror k)).comp (taylorAlgHom (incl k a)).toRingHom := by
    ext1
    · ext1 x; simp [mapRingHom]
    · simp [mapRingHom,taylor_X,mirror_incl]
  rw [hc]

theorem twist_pick (P : Form k) (ξ r : k) (i j : ℕ) :
    ((moved (incl k ξ) (incl k r) (twist (polar k P))).coeff j).coeff i =
      mirror k (ice k (Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r P) i j)) := by
  rw [twist_moved,twist,coeff_map]
  change (Polynomial.map (mirror k) _).coeff i=_
  rw [coeff_map,drift_pick]

theorem line_link (h:Ratio (polar k B) (twist (polar k B)) β γ G)
    {j:ℕ} (hz:Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 0 j=0) :
    Linked (β.eval (incl k ξ)) (γ.eval (incl k ξ)) (Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 1 j) := by
  let f:=moved (incl k ξ) (incl k r)
  have he := congrArg (fun V:(Frozen k)[X][X] => ((f V).coeff j).coeff 1) h.det
  simp only [f,map_mul,moved_cast,coeff_C_mul,mul_coeff_one,taylor_coeff_zero,
    drift_pick,twist_pick,hz,map_zero,mul_zero,add_zero,zero_add] at he
  exact he

theorem defect_at (A:Form k) (β γ:(Frozen k)[X]) (ξ r:k) (j:ℕ) :
    ((moved (incl k ξ) (incl k r) (Aster71.Plane.Cramer.Pentagon.defect (polar k A) (twist (polar k A)) β γ)).coeff j).coeff 0 = 0 ↔
      Linked (β.eval (incl k ξ)) (γ.eval (incl k ξ)) (Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 j) := by
  unfold Aster71.Plane.Cramer.Pentagon.defect
  rw [_root_.map_sub,_root_.map_mul,_root_.map_mul,moved_cast,moved_cast,coeff_sub,coeff_C_mul,
    coeff_C_mul,coeff_sub,mul_coeff_zero,mul_coeff_zero,taylor_coeff_zero,taylor_coeff_zero,
    drift_pick,twist_pick,sub_eq_zero]
  rfl

theorem top_at {a r:Frozen k} {n:ℕ} {P:(Frozen k)[X][X]} (hn:P.natDegree ≤ n) :
    ((moved a r P).coeff n).coeff 0 = (P.coeff n).eval a := by
  rcases hn.eq_or_lt with he|he
  · subst n
    have hd : (P.map (taylorAlgHom a).toRingHom).natDegree=P.natDegree :=
      natDegree_map_eq_of_injective (f:=(taylorAlgHom a).toRingHom) (taylor_injective a) P
    rw [moved_def,←hd,coeff_taylor_natDegree,leadingCoeff,hd,coeff_map]
    exact taylor_coeff_zero ..
  rw [coeff_eq_zero_of_natDegree_lt (show (moved a r P).natDegree<n by rwa [moved_natDegree]),
    coeff_zero,coeff_eq_zero_of_natDegree_lt he,eval_zero]
end Pent

end
end
section
open Koala29.Contact.Syl Pentagon
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
namespace Pent

theorem div_any {P:(Frozen k)[X][X]} (a b:Frozen k)
    (h:∀i,((moved a b P).coeff i).coeff 0=0) (g:(Frozen k)[X]) :
    «X»-C a ∣ P.eval g := by
  have hi : C «X» ∣ moved a b P := by
    rw [C_dvd_iff_dvd_coeff]
    exact fun i=>X_dvd_iff.mpr (h i)
  have he := map_dvd (evalRingHom (taylor a g-C b)) hi
  rw [coe_evalRingHom,eval_C,center_eval] at he
  simpa only [pow_one] using uncenter (m:=1) (by rw [pow_one];exact he : «X»^1∣taylor a (P.eval g))

theorem defect_deg {K : Type} [Field K] {U V:K[X][X]} {n:ℕ}
    (β γ:K[X]) (hu:U.natDegree ≤ n) (hv:V.natDegree ≤ n) :
    (Aster71.Plane.Cramer.Pentagon.defect U V β γ).natDegree ≤ n :=
  (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans hu)
    ((natDegree_C_mul_le ..).trans hv))

variable [CharP k 2130706433] {β γ:(Frozen k)[X]} {G:(Frozen k)[X][X]}

theorem obstruction (h : Firm Γ g S T I site value A B)
    (hA : degreeOf 1 A ≤ 5) (hB:degreeOf 1 B ≤ 3)
    (hr:Ratio (polar k B) (twist (polar k B)) β γ G)
    (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B)) (hT:¬Test A B ξ r) :
    let E := Aster71.Plane.Cramer.Pentagon.defect (polar k A) (twist (polar k A)) β γ
    (Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 3≠0 → (E.coeff 5).eval (incl k ξ)=0) ∧
    ((E.coeff 5).eval (incl k ξ)=0 → ∀g:(Frozen k)[X],«X»-C (incl k ξ) ∣ E.eval g) := by
  let E := Aster71.Plane.Cramer.Pentagon.defect (polar k A) (twist (polar k A)) β γ
  have hu : (polar k A).natDegree ≤ 5 := by rwa [polar_natDegree]
  have hv : (twist (polar k A)).natDegree ≤ 5 := (natDegree_map_le ..).trans hu
  have hE : E.natDegree ≤ 5 := defect_deg β γ hu hv
  obtain ⟨_,hN,_⟩ := layer_four h hA hB ht
  obtain ⟨_,hb,he⟩ := origin_coeffs ht
  have ha := line_link hr (hb 2 Dp)
  rw [he 2 Dp] at ha
  have h₀ := narrow_drift ξ r h.num.2
  have h₁ := narrow_drift ξ r h.den.2
  obtain ⟨h₃,h₄⟩ := ha.failure (line_link hr (hb 3 Dp)) (hr.not_both _)
    (pick_bound h₀ 0 3) (pick_bound h₀ 0 4) (pick_bound h₀ 0 5) (pick_bound h₁ 1 3) hT
  have ht' := top_at (a:=incl k ξ) (r:=incl k r) hE
  refine ⟨fun hx=>ht'.symm.trans ((defect_at A β γ ξ r 5).mpr (h₄ hx)),?_⟩
  intro hz
  apply div_any (incl k ξ) (incl k r)
  intro i
  by_cases h5:i=5
  · subst i;exact ht'.trans hz
  rw [defect_at]
  by_cases h3:i=3
  · subst i;exact ha
  by_cases h4:i=4
  · subst i;exact h₃
  rw [hN]
  simp [h5,h4,h3,Linked]
end Pent

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}
section
variable {Γ Δ:Finset ι} {J:ι→Finset κ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
theorem trim_mark {M f:ℕ} (I:Finset κ) (Γ:Finset ι) (J:ι→Finset κ) (p:κ→Prop)
    [DecidablePred p] (hmiss:∀i∈I,p i → (Γ.filter fun z=>i∉J z).card ≤ M) :
    ∃Δ⊆Γ, Γ.card ≤ Δ.card+f*M ∧
      ∀z∈Δ, (f-1)*(I.filter p).card ≤ f*((J z).filter p).card := by
  let A:=I.filter p
  let ok:=fun z=>(f-1)*A.card ≤ f*((J z).filter p).card
  let D:=Γ.filter (fun z=>¬ok z)
  refine ⟨Γ.filter ok,filter_subset ..,?_,fun _ hz=>(mem_filter.mp hz).2⟩
  have hc : (Γ.filter ok).card+D.card=Γ.card := card_filter_add_card_filter_not ok
  rw [←hc]
  apply Nat.add_le_add_left
  by_cases hA:A.card=0
  · have he:D=∅ := by simp [D,ok,hA]
    simp [he]
  have hx (z) (hz:z∈D) : A.card ≤ f*(A.filter fun i=>i∉J z).card := by
    have ho := (mem_filter.mp hz).2
    have hi : A.filter (fun i=>i∈J z) ⊆ (J z).filter p := by
      intro i h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h₂,(mem_filter.mp h₁).2⟩
    have hh : (A.filter fun i=>i∈J z).card+(A.filter fun i=>i∉J z).card=A.card :=
      card_filter_add_card_filter_not _
    have hd := Nat.mul_le_mul_left f (card_le_card hi)
    have ht := congrArg (fun n=>f*n) hh
    rw [Nat.mul_add] at ht
    unfold ok at ho
    rw [Nat.sub_mul,one_mul] at ho
    omega
  have hsum := sum_le_sum hx
  have he : (∑z∈D,(A.filter fun i=>i∉J z).card)  ≤  A.card*M := by
    simp only [card_filter]
    rw [sum_comm]
    refine (sum_le_sum (fun i hi=>show (∑z∈D,if i∉J z then 1 else 0)  ≤  M from ?_)).trans
      (by simp)
    rw [←card_filter]
    exact (card_le_card (filter_subset_filter _ (show D⊆Γ from filter_subset ..))).trans
      (hmiss i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  rw [sum_const,smul_eq_mul,←mul_sum] at hsum
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hA)
  rw [mul_right_comm f]
  exact hsum.trans (by simpa only [mul_assoc,mul_comm M A.card] using Nat.mul_le_mul_left f he)

theorem trim_roots {f:ι→K[X]} (hf:Set.InjOn f ↑Γ) (hp:P≠0) :
    ∃Δ⊆Γ,Γ.card ≤ Δ.card+P.natDegree ∧ ∀z∈Δ,P.eval (f z)≠0 := by
  let ok := fun z=>P.eval (f z)≠0
  let E:=Γ.filter (fun z=>¬ok z)
  refine ⟨Γ.filter ok,filter_subset ..,?_,fun _ hz=>(mem_filter.mp hz).2⟩
  have hc : (Γ.filter ok).card+E.card=Γ.card := card_filter_add_card_filter_not ok
  rw [←hc]
  apply Nat.add_le_add_left
  have he : E.image f ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset,mem_roots hp]
    exact not_not.mp (mem_filter.mp hz).2
  rw [←card_image_of_injOn (hf.mono (show E⊆Γ from filter_subset ..))]
  exact (card_le_card he).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))

end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
def eye (P:K[X][X]) (p:K[X]) := P.coeff 2 + 3*P.coeff 3*p

theorem eye_poly (hp:P.natDegree=3) (p:K[X]) :
    (taylor p P).coeff 2 = eye P p := by
  have he : hasseDeriv 2 P = C (P.coeff 2) + C (3*P.coeff 3)*«X» := by
    apply Polynomial.ext
    intro i
    rw [hasseDeriv_coeff,coeff_add]
    match i with
    | 0 => simp
    | 1 => norm_num [Nat.choose]
    | i+2 =>
      rw [coeff_eq_zero_of_natDegree_lt (p:=P) (by omega : P.natDegree < i+2+2)]
      rw [coeff_C_mul,coeff_X,coeff_C];simp
  rw [taylor_coeff,he,eval_add,eval_mul,eval_C,eval_C,eval_X,eye]

theorem eye_hit (hp:P.natDegree=3) (hm:«X»^m∣(moved α r P).coeff 2)
    (hl:(«X»-C α)^(m-1)∣P.coeff 3) (hg:g.eval α=r) : («X»-C α)^m ∣ eye P g := by
  have he : («X»-C α)^m ∣ eye P (C r) := by
    apply uncenter
    rw [moved_def,eye_poly (by rw [natDegree_map_eq_of_injective (taylor_injective α),hp]),
        eye,coeff_map,coeff_map] at hm
    unfold eye
    have ht : taylor α (3:K[X])=3 := map_ofNat (taylorAlgHom α) 3
    rw [map_add,taylor_mul,taylor_mul,ht,taylor_C];exact hm
  have h : «X»-C α ∣ g-C r := dvd_iff_isRoot.mpr (by simp [IsRoot,hg])
  have he' := mul_dvd_mul hl h
  rw [←pow_succ] at he'
  have h' := (pow_dvd_pow _ (by omega : m ≤ m-1+1)).trans he'
  rw [show eye P g = eye P (C r)+3*(P.coeff 3*(g-C r)) by unfold eye;ring]
  exact dvd_add he (dvd_mul_of_dvd_right h' _)

theorem eye_trim (hp:P.natDegree=3) (hc:(3:K)≠0)
    {Γ:Finset ι} {g:ι→K[X]} (hi:Set.InjOn g ↑Γ) :
    ∃Δ⊆Γ,Γ.card ≤ Δ.card+1 ∧ ∀z∈Δ,eye P (g z)≠0 := by
  let R := C (P.coeff 2) + C (3*P.coeff 3)*«X»
  have hn : R ≠ 0 := by
    intro h
    have hp' : P.coeff 3≠0 := by
      rw [←hp,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (by intro e;simp [e] at hp)
    have h3 : (3:K[X])≠0 := by simpa only [map_ofNat] using (map_ne_zero_iff C (C_injective (R:=K))).mpr hc
    apply mul_ne_zero h3 hp'
    simpa [R] using congrArg (fun Q:K[X][X]=>Q.coeff 1) h
  have hd : R.natDegree ≤ 1 := by
    unfold R
    exact (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))
  obtain ⟨Δ,hΔ,hc',he⟩ := trim_roots hi hn
  exact ⟨Δ,hΔ,by omega, fun z hz=> by simpa [R,eye] using he z hz⟩

end
end Aster71.Plane.Cramer.Pentagon
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
open Finset
open scoped Classical
variable {D B m n L p q t r j b h c δ : ℕ}
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d cap : ℕ} {J : ι → Finset κ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
structure Budget (I : Finset κ) (Γ : Finset ι) (J : ι → Finset κ) (μ : κ → ℕ)
    (d H cap : ℕ) : Prop where
  card : I.card≤262144
  freq : ∀ z∈Γ, 178305≤(J z).card
  sub : ∀ z∈Γ, J z⊆I
  low : d*132162≤H
  max : ∀ i∈I, μ i ≤ d
  charge : ∀ (D b L a : ℕ) (n:κ→ℕ), d≤D → 1≤b → 1≤L → 2*b≤D → 2*(b-1)≤D-d →
    D+D+3*b*d+2*d*L≤cap → (∀ i∈I, μ i≤n i) →
    (∀z∈Γ,a≤∑ i∈J z,n i) → Window I μ n H d D b L a

def priceRB (u:ℕ) : ℕ := match u with
  | 0=>0 | 1=>1 | 2=>2 | 3=>5 | 4=>10 | _=>15


end
section
theorem eight_item (u : ℕ) (hu : u≤8) :
    1*fee 8 310 150 9037 84 u ≤ 1629620016712 := by
  interval_cases u <;> decide +kernel

theorem Budget.eight (q:Budget I Γ J μ 8 H 148980) : False := by
  have hw := q.charge 310 150 9037 (84*178305) (fun _ => 84) Dp Dp
    Dp Dp Dp Dp
    (fun i hi => (q.max i hi).trans Dp)
    (fun z hz => by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (q.freq z hz))
  change H*1886516223900 + 37648189334643841800 + 1487855879775982080 ≤ 40680454617816939240 +
    ∑i∈I,fee 8 310 150 9037 84 (μ i) at hw
  have hsum := Finset.sum_le_sum (s := I) fun i hi => eight_item (μ i) (q.max i hi)
  simp only [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul] at hsum
  have := q.low
  have := q.card
  omega

theorem rb_item (u : ℕ) (hu : u≤5) :
    10000000*fee 5 1079 263 14260 621 u ≤ 736783751457139736000+51840964689033026400*priceRB u := by
  interval_cases u <;> decide +kernel

theorem Budget.rb (q:Budget I Γ J μ 5 H 148980)
    (hu:15*132162+(∑i∈I,priceRB (μ i))≤6*H) : False := by
  have hw := q.charge 1079 263 14260 (621*178305) (fun _ => 621) Dp Dp
    Dp Dp Dp Dp
    (fun i hi => (q.max i hi).trans Dp)
    (fun z hz => by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (q.freq z hz))
  change H*43479580484400 + 3085789045680869493600 + 42763843053085744440 ≤ 3127692108697994360952 +
    ∑i∈I,fee 5 1079 263 14260 621 (μ i) at hw
  have hsum := Finset.sum_le_sum (s := I) fun i hi => rb_item (μ i) (q.max i hi)
  simp only [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul] at hsum hu
  have := q.low
  have := q.card
  omega

theorem constant_item (u : ℕ) (hu : u≤5) :
    1000*fee 5 1079 263 14260 662 u ≤ 72271162901637600+18609260447323200*(first_fee 3 u+first_fee 0 u) := by
  interval_cases u <;> decide +kernel

theorem Budget.constant (q:Budget I Γ J μ 5 H 148980)
    (hu:5*132162+(∑i∈I,(first_fee 3 (μ i)+first_fee 0 (μ i)))≤2*H) : False := by
  have hw := q.charge 1079 263 14260 (662*178305) (fun _ => 662) Dp Dp
    Dp Dp Dp Dp
    (fun i hi => (q.max i hi).trans Dp)
    (fun z hz => by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (q.freq z hz))
  change H*43479580484400 + 3085789045680869493600 + 45587220774787057680 ≤ 3127692108697994360952 +
    ∑i∈I,fee 5 1079 263 14260 662 (μ i) at hw
  have hsum := Finset.sum_le_sum (s := I) fun i hi => constant_item (μ i) (q.max i hi)
  simp only [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul] at hsum hu
  have := q.low
  have := q.card
  omega

theorem law_item (u : ℕ) (hu : u≤5) :
    1000*fee 5 1079 263 14260 634 u ≤ 73741803248957200+4826233433768400*((if 3≤u then u else 0)+3*(first_fee 3 u+first_fee 1 u)) := by
  interval_cases u <;> decide +kernel

theorem Budget.law (q:Budget I Γ J μ 5 H 148980)
    (hu:18*132162+(∑i∈I,((if 3≤μ i then μ i else 0)+
      3*(first_fee 3 (μ i)+first_fee 1 (μ i))))≤7*H) : False := by
  have hw := q.charge 1079 263 14260 (634*178305) (fun _ => 634) Dp Dp
    Dp Dp Dp Dp
    (fun i hi => (q.max i hi).trans Dp)
    (fun z hz => by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (q.freq z hz))
  change H*43479580484400 + 3085789045680869493600 + 43659060379478843760 ≤ 3127692108697994360952 +
    ∑i∈I,fee 5 1079 263 14260 634 (μ i) at hw
  have hsum := Finset.sum_le_sum (s := I) fun i hi => law_item (μ i) (q.max i hi)
  simp only [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul] at hsum hu
  have := q.low
  have := q.card
  omega

end
section
theorem two_test (u : ℕ) (hu : u≤5) :
    u ≤ 686-16*u-8*(first_fee 0 u-first_fee 2 u)-20*(if 3≤u then 1 else 0) ∧
    686 ≤ (686-16*u-8*(first_fee 0 u-first_fee 2 u)-20*(if 3≤u then 1 else 0))+(16*u+8*(first_fee 0 u-first_fee 2 u)+20*(if 3≤u then 1 else 0)) ∧
    1*fee 5 1079 263 14260 (686-16*u-8*(first_fee 0 u-first_fee 2 u)-20*(if 3≤u then 1 else 0)) u ≤ 78734231947692+18537998488704*(first_fee 3 u+first_fee 2 u) := by
  interval_cases u <;> decide +kernel

theorem Budget.two (q:Budget I Γ J μ 5 H 148980) {r:ℕ}
    (hr:7*132162+r+(∑i∈I,(first_fee 3 (μ i)+first_fee 2 (μ i)))≤2*H)
    (hf:∀z∈Γ,(∑i∈J z,μ i)≤H)
    (hd:∀z∈Γ,(∑i∈J z,(first_fee 0 (μ i)-first_fee 2 (μ i)))≤2*132162+r)
    (ht:∀z∈Γ,((J z).filter fun i=>3≤μ i).card≤132162+2*r) : False := by
  let f := fun i => 686-16*(μ i)-8*(first_fee 0 (μ i)-first_fee 2 (μ i))-20*(if 3≤(μ i) then 1 else 0)
  let a : ℕ := 686*178305-(16*H+8*(2*132162+r)+20*(132162+2*r))
  have htst := fun i hi => two_test (μ i) (q.max i hi)
  have hfit : ∀ z∈Γ, a ≤ ∑ i∈J z,f i := by
    intro z hz
    have hx := Finset.sum_le_sum (s := J z) fun i hi => (htst i (q.sub z hz hi)).2.1
    change (∑ i ∈ J z, (686)) ≤ ∑ i ∈ J z, (f i+(16*(μ i)+8*(first_fee 0 (μ i)-first_fee 2 (μ i))+20*(if 3≤(μ i) then 1 else 0))) at hx
    simp only [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id] at hx
    have h₀ := hf z hz
    have h₁ := hd z hz
    have h₂ := ht z hz
    have hfreq := q.freq z hz
    unfold a
    omega
  have hwin := q.charge 1079 263 14260 a f Dp Dp Dp Dp
    Dp Dp (fun i hi => (htst i hi).1) hfit
  change H*43479580484400 + 3085789045680869493600 + a*386208301848 ≤ 3127692108697994360952 +
    ∑i∈I,fee 5 1079 263 14260 (f i) (μ i) at hwin
  have hcst := Finset.sum_le_sum (s := I) fun i hi => (htst i hi).2.2
  change (∑ i∈I, 1*fee 5 1079 263 14260 (f i) (μ i)) ≤ ∑ i ∈ I, (78734231947692+18537998488704*(first_fee 3 (μ i)+first_fee 2 (μ i))) at hcst
  simp only [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id] at hcst hr
  have hlo := q.low
  have hcard := q.card
  unfold a at hwin
  omega

end
end Aster71.Plane.Cramer.Lens
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Plane.Cramer.Lens
open Finset
open scoped Classical
variable {D B m n L p q t r j b h c δ : ℕ}
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d cap : ℕ} {J : ι → Finset κ}
theorem wedge_test (u : ℕ) (hu : u≤5) :
    u ≤ 659-23*(if 3≤u then 1 else 0) ∧
    659 ≤ (659-23*(if 3≤u then 1 else 0))+(23*(if 3≤u then 1 else 0)) ∧
    200*fee 5 1079 263 14260 (659-23*(if 3≤u then 1 else 0)) u ≤ 15292964301340400+1776558188500800*(first_fee 3 u+first_fee 1 u)+1782662799860400*min (first_fee 3 u+first_fee 0 u) (first_fee 1 u+first_fee 2 u) := by
  interval_cases u <;> decide +kernel

theorem Budget.wedge (q:Budget I Γ J μ 5 H 148980) {r:ℕ}
    (hr:6*132162+r+(∑i∈I,(first_fee 3 (μ i)+first_fee 1 (μ i)))≤2*H)
    (hw:5*132162+(∑i∈I,min (first_fee 3 (μ i)+first_fee 0 (μ i))
      (first_fee 1 (μ i)+first_fee 2 (μ i)))≤2*H)
    (ht:∀z∈Γ,((J z).filter fun i=>3≤μ i).card≤132162+r) : False := by
  let f := fun i => 659-23*(if 3≤(μ i) then 1 else 0)
  let a : ℕ := 659*178305-23*(132162+r)
  have htst := fun i hi => wedge_test (μ i) (q.max i hi)
  have hfit : ∀ z∈Γ, a ≤ ∑ i∈J z,f i := by
    intro z hz
    have hx := Finset.sum_le_sum (s := J z) fun i hi => (htst i (q.sub z hz hi)).2.1
    change (∑ i ∈ J z, (659)) ≤ ∑ i ∈ J z, (f i+(23*(if 3≤(μ i) then 1 else 0))) at hx
    simp only [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id] at hx
    have h₀ := ht z hz
    have hfreq := q.freq z hz
    unfold a
    omega
  have hwin := q.charge 1079 263 14260 a f Dp Dp Dp Dp
    Dp Dp (fun i hi => (htst i hi).1) hfit
  change H*43479580484400 + 3085789045680869493600 + a*386208301848 ≤ 3127692108697994360952 +
    ∑i∈I,fee 5 1079 263 14260 (f i) (μ i) at hwin
  have hcst := Finset.sum_le_sum (s := I) fun i hi => (htst i hi).2.2
  change (∑ i∈I, 200*fee 5 1079 263 14260 (f i) (μ i)) ≤ ∑ i ∈ I, (15292964301340400+1776558188500800*(first_fee 3 (μ i)+first_fee 1 (μ i))+1782662799860400*min (first_fee 3 (μ i)+first_fee 0 (μ i)) (first_fee 1 (μ i)+first_fee 2 (μ i))) at hcst
  simp only [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id] at hcst hr hw
  have hlo := q.low
  have hcard := q.card
  unfold a at hwin
  omega

end Aster71.Plane.Cramer.Lens
end
