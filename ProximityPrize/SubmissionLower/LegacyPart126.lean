-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart125

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {V : Cloud f s H B} {p : Series} {z : K}
theorem invoice (h : Scale H B) (c : ℕ) (hc : c < 131072) :
    (262144-c) * meter H B (131072-c) < limit H B * (A-c) := by
  have hh : (262144-c) * (2*(131072-c)+1) < 389400 * (A-c) := by
    unfold A
    have h₁ : c ≤ 262144 := by omega
    have h₂ : c ≤ 176547 := by omega
    zify [h₁,h₂,hc.le]
    nlinarith [mul_nonneg (Int.natCast_nonneg c)
      (show 0 ≤ 131072 - (c : ℤ) by omega)]
  rw [default_limit]
  unfold meter
  rw [← mul_assoc, mul_right_comm 389400]
  exact Nat.mul_lt_mul_of_pos_right hh h.aux.1
theorem price (h : Scale H B) {J : Finset I} (hc : J.card < 131072) {Q : I → ProductRing}
    (hq : ∀ t ∉ J, (Q t).totalDegree ≤ meter H B (window J)) :
    (∏ t ∈ univ \ J, Q t).totalDegree < limit H B * (A-J.card) := by
  refine (totalDegree_finsetProd _ _).trans_lt ?_
  refine (sum_le_sum fun t ht => hq t (mem_sdiff.mp ht).2).trans_lt ?_
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
  exact invoice h _ hc
theorem contact {d : ℕ} {J : Finset I} {Q : I → ProductRing} {x : Seg → Generic}
    (hz : d ≤ (zeros u f z).card)
    (hv : ∀ t ∉ J, t ∈ zeros u f z → eval x (Q t) = 0) :
    ∏ t ∈ univ \ J, Q t ∈ thick x (d-J.card) := by
  let H := zeros u f z \ J
  have hs : H ⊆ univ \ J := sdiff_subset_sdiff (subset_univ _) le_rfl
  have ha : d - J.card ≤ H.card :=
    (Nat.sub_le_sub_right hz _).trans (le_card_sdiff ..)
  have hi : ∏ t ∈ H, Q t ∈ ∏ _t ∈ H, thick x 1 := by
    apply Ideal.prod_mem_prod
    intro t ht
    rw [thick_one,aeval_eq_eval]
    exact hv t (mem_sdiff.mp ht).2 (mem_sdiff.mp ht).1
  rw [prod_const] at hi
  rw [thick_eq_pow,←prod_sdiff hs]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ha hi)
theorem on_all_sites (V : Cloud f s H B) {d : ℕ} {J : Finset I} {Q : I → ProductRing}
    (hm : ∀ z ∈ s, d ≤ (zeros u f z).card)
    (hv : ∀ t ∉ J, ∀ z ∈ V.labels, ∀ x : At, project (weights H B) V.c x = atJet f z →
        t ∈ zeros u f z → eval (segPoint group x) (Q t) = 0) :
    ∀ y ∈ V.sample, ∏ t ∈ univ \ J, Q t ∈ thick y (d-J.card) := by
  intro y hy
  obtain ⟨z,hz,x,rfl,he⟩ := V.labelled y hy
  exact contact (hm z (V.sub hz)) (fun t ht => hv t ht z hz x he)
theorem eliminate (V : Cloud f s H B) {d : ℕ} {J : Finset I} {Q : I → ProductRing}
    (hm : ∀ z ∈ s, d ≤ (zeros u f z).card)
    (ht : 0 < d-J.card)
    (hc : (∏ t ∈ univ \ J, Q t).totalDegree < limit H B * (d-J.card))
    (hn : ∀ t ∉ J, Q t ∉ V.P)
    (hv : ∀ t ∉ J, ∀ z ∈ V.labels, ∀ x : At, project (weights H B) V.c x = atJet f z →
        t ∈ zeros u f z → eval (segPoint group x) (Q t) = 0) : False := by
  have hsites := on_all_sites (u := u) (d := d) (J := J) (Q := Q) V hm hv
  have he : ∏ t ∈ univ \ J, Q t ∈ V.P :=
    V.dense.impose V.pay_pos ht hsites (by exact_mod_cast hc)
  have := V.dense.prime
  obtain ⟨t,ht,hh⟩ := Ideal.IsPrime.prod_mem_iff.mp he
  exact hn t (mem_sdiff.mp ht).2 hh
theorem exclude (h : Regular V p) (hu : Family u f s) : False := by
  let J := sharedHits V p u
  have hc : J.card < 131072 := sharedHits_lt h hu
  choose! Q hq hn hv using proper_test h hu
  have ht : 0 < A-J.card := by unfold A; omega
  exact eliminate V hu.mass ht (price V.scale hc hq) hn hv
theorem count (h : Scale H B) (hu : Family u f s) {q : Series}
    (hn : q ≠ 0) (hp : Limits H B B q) (hz : ∀ z ∈ s, eval (jet f z) q = 0)
    (hv : visible f s q) : s.card ≤ charge H B := by
  by_contra! hs
  have hne : gen q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn
  have he (z : K) (hh : z ∈ s) : eval (atJet f z) (gen q) = 0 := by
    rw [to_curve,hz z hh,map_zero]
  obtain ⟨V⟩ := h.choose hs hne (hp.mapped toGeneric) he
  obtain ⟨p,hh⟩ := V.regular hp hz hv
  exact exclude hh hu
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
theorem constant_term {q : Series} {d : ℕ}
    (hn : gen q ≠ 0) (hd : (gen q).totalDegree ≤ d) (hb : d < 2130706433) :
    ∃ n : ℕ, let r := gen ((pderiv none)^[n] q)
             r ≠ 0 ∧ r.totalDegree ≤ d ∧ none ∉ r.vars := by
  induction d generalizing q with
  | _ =>
    by_cases hi : none ∈ (gen q).vars
    · have he := active_partial (hd.trans_lt hb) hi
      have hh := partial_degree _ he
      rw [pderiv_map] at he hh
      first
      | omega
      | rename_i d ih
        obtain ⟨n,h₁,h₂,h₃⟩ := ih (q := pderiv none q) he (by unfold gen at *;omega) (by omega)
        refine ⟨n+1,?_⟩
        rw [Function.iterate_succ_apply]
        exact ⟨h₁,h₂.trans (Nat.le_succ _),h₃⟩
    · exact ⟨0,hn,hd,hi⟩
def compress : JetRing →+* Polynomial Generic :=
  eval₂Hom Polynomial.C (fun i : Axis =>
    i.elim 1 (fun j => if j = 0 then Polynomial.X else Polynomial.X^2130706433))
def index (m : Axis →₀ ℕ) : ℕ := m (some 0) + 2130706433*m (some 1)
theorem compress_term (m : Axis →₀ ℕ) (a : Generic) :
    compress (monomial m a) = Polynomial.C a * Polynomial.X^index m := by
  unfold compress
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp [Axis,JetVariable,Fintype.prod_option,Fin.prod_univ_succ,index,pow_add,pow_mul]
theorem compress_sum (r : JetRing) :
    compress r = ∑ m ∈ r.support, Polynomial.C (r.coeff m) * Polynomial.X^index m := by
  conv_lhs => rw [r.as_sum,map_sum]
  exact sum_congr rfl (fun m _ => compress_term m _)
variable {r : JetRing}
theorem compress_degree (r : JetRing) :
    (compress r).natDegree ≤ r.totalDegree * 2130706434 := by
  rw [compress_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  refine (Polynomial.natDegree_C_mul_le ..).trans ?_
  rw [Polynomial.natDegree_X_pow]
  have hd (i : Axis) : m i ≤ r.totalDegree :=
    (le_degreeOf_of_mem_support _ hm).trans (degreeOf_le_totalDegree _ _)
  unfold index
  have := hd (some 0)
  have := hd (some 1)
  omega
theorem absent {m : Axis →₀ ℕ} (hr : none ∉ r.vars) (hm : m ∈ r.support) : m none = 0 := by
  have he : degreeOf none r = 0 := by
    by_contra hn
    exact hr (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support _ hm).trans_eq he)
theorem index_inj (hr : none ∉ r.vars) (hd : r.totalDegree < 2130706433)
    {m n : Axis →₀ ℕ} (hm : m ∈ r.support) (hn : n ∈ r.support)
    (he : index m = index n) : m = n := by
  have ha := (le_degreeOf_of_mem_support (some 0) hm).trans_lt
    ((degreeOf_le_totalDegree _ _).trans_lt hd)
  have hb := (le_degreeOf_of_mem_support (some 0) hn).trans_lt
    ((degreeOf_le_totalDegree _ _).trans_lt hd)
  unfold index at he
  ext i
  cases i with
  | none => rw [absent hr hm,absent hr hn]
  | some i =>
    fin_cases i
    · change m (some 0) = n (some 0);omega
    · change m (some 1) = n (some 1);omega
theorem compress_ne (hr : none ∉ r.vars) (hd : r.totalDegree < 2130706433)
    (hn : r ≠ 0) : compress r ≠ 0 := by
  intro he
  obtain ⟨m,hm⟩ := support_nonempty.mpr hn
  have hx := congrArg (fun q : Polynomial Generic => q.coeff (index m)) he
  rw [compress_sum] at hx
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hx
  rw [sum_eq_single_of_mem m hm] at hx
  · simp [Polynomial.coeff_C_mul] at hx; exact mem_support_iff.mp hm hx
  intro n hne hnm
  have he' : index m ≠ index n := fun h => hnm (index_inj hr hd hm hne h).symm
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right he',mul_zero]
theorem compress_apply (hr : none ∉ r.vars) (f : Decoders) (z : K) :
    Polynomial.eval (baseK z) (compress r) = eval (atJet f z) r := by
  rw [compress_sum,Polynomial.eval_finsetSum]
  conv_rhs => rw [r.as_sum,map_sum]
  apply sum_congr rfl
  intro m hm
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  have hx := absent hr hm
  simp [Axis,JetVariable,Fintype.prod_option,Fin.prod_univ_succ,index,pow_add,pow_mul,
    atJet,baseK,jet,hx]
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
theorem bound (h : Scale H B) (hu : Family u f s) {q : Series}
    (hn : q ≠ 0) (hp : Limits H B B q) (hz : ∀ z ∈ s, eval (jet f z) q = 0) :
    s.card ≤ charge H B + (H+B) * 2130706434 := by
  have he : gen q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn
  obtain ⟨n,hr,hd,ha⟩ := constant_term he (hp.mapped toGeneric).total h.sum
  let r := gen ((pderiv none)^[n] q)
  let t := s.filter fun z => eval (atJet f z) r = 0
  have ht : t.card ≤ (H+B) * 2130706434 := by
    refine le_trans ?_ ((compress_degree r).trans (Nat.mul_le_mul_right _ hd))
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (compress_ne ha (hd.trans_lt h.sum) hr) baseK.injective.injOn
    intro z hz'
    rw [compress_apply ha f]
    exact (mem_filter.mp hz').2
  have vis : visible f (s \ t) q := by
    intro z hs
    refine ⟨n,fun h₁ => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,?_⟩)⟩
    unfold r
    rw [to_curve,h₁,map_zero]
  have hsub : s \ t ⊆ s := sdiff_subset
  have hv := count h (hu.sub hsub) hn hp (fun z ht' => hz z (hsub ht')) vis
  have hl := le_card_sdiff t s
  omega
theorem stop (hu : Family u f s) (hs : 133021931750570104 ≤ s.card) {q : Series}
    (hn : q ≠ 0) (hp : Limits 9 180 180 q) (hz : ∀ z ∈ s, eval (jet f z) q = 0) :
    False := by
  have hl := bound ⟨by decide, by decide, by decide⟩ hu hn hp hz
  exact (not_lt_of_ge (hs.trans hl)) (by decide +kernel)
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
abbrev Source (r : ℕ) := box 131071 tally 9 (budget r)
abbrev Expense (r : ℕ) := box 131071 (tally-(131071+21905)) 8 (budget r-r)
abbrev Refund (r : ℕ) := box 1 6 5 (budget r-r)
theorem in_box (hn : 0 < n) :
    F ∈ box d n B H ↔ WeightCap (height d) (n-1) F ∧ WeightCap values B F ∧
      WeightCap joint H F := by
  rw [box,mem_restrictSupport_iff]
  constructor
  · intro hs
    refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
    · rw [ht]; exact Nat.le_sub_one_of_lt (hs hi).1
    · rw [val_wt]; exact (hs hi).2.1
    · rw [both]; exact (hs hi).2.2
  · rintro ⟨ha,hb,hc⟩ e he
    refine ⟨?_,?_,?_⟩
    · rw [←ht];exact (ha e he).trans_lt (by omega)
    · rw [←val_wt]; exact hb e he
    · rw [←both]; exact hc e he
theorem divide (h : Reduced P Q R) (hl : 21905 ≤ widthPair P Q)
    (hr : weightedTotalDegree joint (row P Q R) = r)
    (hf : F ∈ Source r) (he : F = row P Q R * G) : G ∈ Expense r := by
  by_cases hg : G = 0
  · rw [hg];exact Submodule.zero_mem _
  have hn := row_ne h.lp Q R
  obtain ⟨ha,hb,hc⟩ := (in_box (by decide : 0 < tally)).mp hf
  have h₁ := cap_iff.mp ha
  have h₂ := cap_iff.mp hb
  have h₃ := cap_iff.mp hc
  rw [he,cap_mul hn hg] at h₁ h₂ h₃
  rw [row_values h.lp] at h₂
  rw [hr] at h₃
  have hm := lower_height (R:=R) hl
  apply (in_box (by decide : 0 < tally-(131071+21905))).mpr
  exact ⟨cap_iff.mpr (by omega),cap_iff.mpr (by omega),cap_iff.mpr (by omega)⟩
def multiples (L : Form) (r : ℕ) : ↥(Expense r) →ₗ[K] Form where
  toFun x := L*x.val
  map_add' x y := mul_add _ _ _
  map_smul' c x := mul_smul_comm _ _ _
theorem select {M N : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Finite K N]
    (g : M →ₗ[K] N) (t : M →ₗ[K] Form)
    (hi : ∀ x ∈ LinearMap.ker g, t x = 0 → x = 0)
    (hl : finrank K N + finrank K (Expense r) < finrank K M) (L : Form) :
    ∃ x ∈ LinearMap.ker g, t x ∉ LinearMap.range (multiples L r) := by
  by_contra! hn
  let φ := t.comp (LinearMap.ker g).subtype
  have hh : Function.Injective φ := by
    intro a b he
    exact Subtype.ext (sub_eq_zero.mp (hi (a.val-b.val)
      (Submodule.sub_mem _ a.property b.property) ((map_sub ..).trans (sub_eq_zero.mpr he))))
  have hx : LinearMap.range φ ≤ LinearMap.range (multiples L r) := by
    rintro _ ⟨x,rfl⟩
    exact hn _ x.property
  have hker := (LinearMap.finrank_range_of_inj hh).symm.le.trans
    ((Submodule.finrank_mono hx).trans (LinearMap.finrank_range_le _))
  have hdim := g.finrank_range_add_finrank_ker
  have hi' := (LinearMap.range g).finrank_le
  omega
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
def pin (i : ν) (x : K) : MvPolynomial ν K →+* MvPolynomial ν K :=
  eval₂Hom C (fun j => if i = j then C x else MvPolynomial.X j)
omit [Fintype ν] in
@[simp] theorem pin_C (i : ν) (x c : K) : pin i x (C c) = C c := eval₂Hom_C ..
omit [Fintype ν] in
@[simp] theorem pin_X (i j : ν) (x : K) :
    pin i x (MvPolynomial.X j) = if i = j then C x else MvPolynomial.X j :=
  eval₂Hom_X' ..
theorem pin_cap (i : ν) (x : K) (g : MvPolynomial ν K) (j : ν) :
    degreeOf j (pin i x g) ≤ if i = j then 0 else degreeOf j g := by
  conv_lhs => rw [g.as_sum,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun m hm => ?_)
  rw [pin,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  refine (degreeOf_C_mul_le ..).trans ((degreeOf_prod_le ..).trans ?_)
  rw [sum_eq_single j]
  · refine (degreeOf_pow_le ..).trans ?_
    by_cases hj : i = j
    · simp [hj]
    simpa [hj,degreeOf_X] using (degreeOf_le_iff.mp le_rfl m hm : m j ≤ degreeOf j g)
  · intro k _ hne
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_pow_le ..).trans ?_
    split <;> simp [degreeOf_X,hne.symm]
  · simp
theorem pin_mono (i : ν) (x : K) (g : MvPolynomial ν K) (j : ν) :
    degreeOf j (pin i x g) ≤ degreeOf j g :=
  (pin_cap ..).trans (by split <;> omega)
theorem pin_constant (i : ν) (x : K) (g : MvPolynomial ν K) :
    degreeOf i (pin i x g) = 0 :=
  Nat.eq_zero_of_le_zero ((pin_cap ..).trans (by simp))
@[simp] theorem look_C (x c : K) : look x (C c) = C c := by
  rw [look_apply,layers,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply,Polynomial.eval_C]
@[simp] theorem look_X (x : K) (j : Fin 2) :
    look x (MvPolynomial.X j.succ) = MvPolynomial.X j := by
  rw [look_apply,layers,finSuccEquiv_X_succ,Polynomial.eval_C]
@[simp] theorem look_X0 (x : K) : look x (MvPolynomial.X 0) = C x := by
  rw [look_apply,layers,finSuccEquiv_X_zero,Polynomial.eval_X]
theorem commute (j : Fin 2) (x z : K) (P : Form3) :
    look x (pin j.succ z P) = pin j z (look x P) := by
  suffices hh : (look x).comp (pin j.succ z) = (pin j z).comp (look x) by
    exact DFunLike.congr_fun hh P
  apply MvPolynomial.ringHom_ext
  · intro c;simp
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  simp only [RingHom.comp_apply,pin_X,look_X,Fin.succ_inj]
  by_cases h : j = i <;> simp [h]
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
def coord (i : Fin 2) (z : K) := ![z,σ z] i
theorem coord_inj (i : Fin 2) : Function.Injective (coord i) := by
  fin_cases i
  · exact Function.injective_id
  exact σ.injective
theorem value_C (z c : K) : value z (C c) = Polynomial.C c := by
  rw [value_apply,layers,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply,Polynomial.map_C]
  simp [point]
theorem value_X (z : K) (i : Fin 2) :
    value z (MvPolynomial.X i.succ) = Polynomial.C (coord i z) := by
  rw [value_apply,layers,finSuccEquiv_X_succ,Polynomial.map_C]
  simp [point,coord]
theorem specialized (i : Fin 2) (z : K) (P : Form3) :
    value z (pin i.succ (coord i z) P) = value z P := by
  suffices he : (value z).comp (pin i.succ (coord i z)) = value z by
    exact DFunLike.congr_fun he P
  apply MvPolynomial.ringHom_ext
  · intro c;simp
  intro j
  rw [RingHom.comp_apply,pin_X]
  split_ifs with h
  · subst j;rw [value_C,value_X]
  rfl
theorem pick (i : Fin 2) (hn : P ≠ 0) (hp : thin 8 P) (s : Finset K)
    (hl : 133021931750570104 ≤ s.card) :
    ∃ a b : K, a ≠ b ∧ pin i.succ a P ≠ 0 ∧ pin i.succ b P ≠ 0 := by
  let B := s.filter fun z => value z P = 0
  have hh : B.card ≤ 8+p*8 := hp.few (by decide) hn s
  have hx : 1 < (s \ B).card := by
    rw [card_sdiff_of_subset (show B ⊆ s from filter_subset ..)]
    unfold p at hh;omega
  have hne (z : K) (hz : z ∈ s \ B) : pin i.succ (coord i z) P ≠ 0 := by
    intro h
    have he := specialized i z P
    rw [h,map_zero] at he
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he.symm⟩)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hx
  exact ⟨_,_,(coord_inj i).ne hab,hne a ha,hne b hb⟩
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
theorem term (e : Powers) (a : K) :
    monomial e a = C a * (MvPolynomial.X 0^e 0 * (MvPolynomial.X 1^e 1 * (MvPolynomial.X 2^e 2 * (MvPolynomial.X 3^e 3 * MvPolynomial.X 4^e 4)))) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ]
theorem up_down (h : WeightCap values 0 F) : up (down F) = F := by
  rw [F.as_sum,map_sum,map_sum]
  refine sum_congr rfl ?_
  intro e he
  have hw := h e he
  rw [val_wt] at hw
  have hl : e 3 = 0 := by omega
  have hr : e 4 = 0 := by omega
  simp [term e,hl,hr,up,down]
theorem unit_factor (hp : Primitive P Q R) (he : row P Q R = F*G)
    (hf : WeightCap values 0 F) : IsUnit F := by
  have h₁ : F ∣ up P := by
    rw [←row_y P Q R,he,pderiv_mul,independent hf 3 (.inl rfl),zero_mul,zero_add]
    exact dvd_mul_right _ _
  have h₂ : F ∣ up Q := by
    rw [←row_w P Q R,he,pderiv_mul,independent hf 4 (.inr rfl),zero_mul,zero_add]
    exact dvd_mul_right _ _
  have h₃ : down F ∣ R := by
    rw [←dvd_neg,←row_down P Q R,he,map_mul]
    exact dvd_mul_right _ _
  have hi := hp (down F) (by simpa only [down_up] using map_dvd down h₁)
    (by simpa only [down_up] using map_dvd down h₂) h₃
  rw [←up_down hf]
  exact hi.map up
theorem row_add (h : Reduced P Q R) (he : row P Q R = F*G) :
    weightedTotalDegree values F + weightedTotalDegree values G = 1 := by
  have hn : F*G ≠ 0 := he ▸ row_ne h.lp Q R
  rw [←cap_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),←he,row_values h.lp]
theorem row_not_dvd (h : Reduced P Q R) (hn : F ≠ 0) (hf : WeightCap values 0 F) :
    ¬row P Q R ∣ F := by
  rintro ⟨G,hg⟩
  have hg' : G ≠ 0 := right_ne_zero_of_mul (hg ▸ hn : row P Q R*G ≠ 0)
  have hl := cap_iff.mp hf
  rw [hg,cap_mul (row_ne h.lp Q R) hg',row_values h.lp] at hl
  omega
theorem row_prime (h : Reduced P Q R) : Prime (row P Q R) := by
  rw [←irreducible_iff_prime,irreducible_iff]
  refine ⟨fun he => row_not_dvd h (one_ne_zero : (1:Form) ≠ 0) WeightCap.one he.dvd,?_⟩
  intro F G he
  have hc := row_add h he
  rcases (show weightedTotalDegree values F ≤ 0 ∨ weightedTotalDegree values G ≤ 0
    from by omega) with hf|hg
  · exact .inl (unit_factor h.prim he (cap_iff.mpr hf))
  · exact .inr (unit_factor h.prim (he.trans (mul_comm ..)) (cap_iff.mpr hg))
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
def run (f : Decoders) (z : K) : Form →+* Polynomial K :=
  eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.C z,Polynomial.C (σ z),f z,primeMap f z]
def pack : Form3 →+* Series :=
  eval₂Hom (C.comp Polynomial.C) ![C Polynomial.X,MvPolynomial.X (some 0),MvPolynomial.X (some 1)]
def embed : Series →+* Form :=
  eval₂Hom (Polynomial.eval₂RingHom C (MvPolynomial.X 0))
    (fun i : Axis => i.elim (MvPolynomial.X 3) (fun j => if j = 0 then MvPolynomial.X 1 else MvPolynomial.X 2))
theorem embed_pack (P : Form3) : embed (pack P) = up P := by
  suffices embed.comp pack = up from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [pack,embed,up]
  · intro i; fin_cases i <;> simp [pack,embed,up]
theorem run_base (f : Decoders) (z : K) :
    (run f z).comp (Polynomial.eval₂RingHom C (MvPolynomial.X 0)) = RingHom.id (Polynomial K) := by
  apply Polynomial.ringHom_ext
  · intro c; simp [run]
  · simp [run]
theorem run_embed (f : Decoders) (z : K) (q : Series) :
    run f z (embed q) = eval (jet f z) q := by
  suffices (run f z).comp embed = eval (jet f z) from DFunLike.congr_fun this q
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,embed,eval₂Hom_C,eval_C]
    exact DFunLike.congr_fun (run_base f z) c
  · rintro (_|j)
    · simp [run,embed,jet]
    · fin_cases j
      · change run f z (embed (MvPolynomial.X (some 0))) = eval (jet f z) (MvPolynomial.X (some 0))
        have he : jet f z (some 0) = Polynomial.C z := by rw [jet,ite_eq_left rfl]
        rw [eval_X,he]
        simp [run,embed]
      · have he : jet f z (some 1) = Polynomial.C (σ z) := by
          rw [jet,ite_eq_right (by decide)]
          exact congrArg Polynomial.C (frobenius_def p z).symm
        change run f z (embed (MvPolynomial.X (some 1))) = eval (jet f z) (MvPolynomial.X (some 1))
        rw [eval_X,he]
        simp [run,embed]
theorem run_up (f : Decoders) (z : K) (P : Form3) : run f z (up P) = value z P := by
  suffices (run f z).comp up = value z from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [run,up,value_C]
  · intro i
    induction i using Fin.cases with
    | zero =>
      rw [RingHom.comp_apply,value_apply,layers,finSuccEquiv_X_zero,Polynomial.map_X]
      simp [run,up]
    | succ i =>
      rw [RingHom.comp_apply,value_X]
      fin_cases i <;> simp [up,run,coord]
theorem run_row (h : Marked u f s P Q R) (hz : z ∈ s) : run f z (row P Q R) = 0 := by
  rw [row,map_sub,map_add,map_mul,map_mul,run_up,run_up,run_up]
  rw [run,eval₂Hom_X',eval₂Hom_X']
  exact sub_eq_zero.mpr (h.law z hz)
theorem pack_limits (hp : WeightCap seeds n P) : Limits 0 n n (pack P) := by
  have h₀ : WeightCap (fun _ => 0) 0 P := by intro i _; simp [Finsupp.weight_eq_sum]
  have hj : WeightCap (fee 1 0 1 0) n (pack P) := by
    apply hp.substitute
    · intro c; simp only [pack,eval₂Hom_C,RingHom.comp_apply];exact WeightCap.const _
    · intro i; fin_cases i <;> simp [pack]
      all_goals first | exact WeightCap.const _ | exact WeightCap.var _
  refine ⟨?_,hj,hj.decrease _ ?_⟩
  · apply h₀.substitute
    · intro c; simp only [pack,eval₂Hom_C,RingHom.comp_apply];exact WeightCap.const _
    · intro i; fin_cases i <;> simp [pack]
      all_goals first | exact WeightCap.const _ | exact WeightCap.var _
  · rintro (_|j)
    · decide
    · fin_cases j <;> decide
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
def rise (u : Words) (i : I) : Form := C (u 0 i) + MvPolynomial.X 1*C (u 1 i)
def rise' (u : Words) (i : I) : Form := C (σ (u 0 i)) + MvPolynomial.X 2*C (σ (u 1 i))
def center (u : Words) (i : I) : Form →+* Form := eval₂Hom C
  ![MvPolynomial.X 0+C (P1.node i), MvPolynomial.X 1,MvPolynomial.X 2,MvPolynomial.X 3+rise u i,MvPolynomial.X 4+rise' u i]
def base : Form →+* Form2 := eval₂Hom C ![0,MvPolynomial.X 0,MvPolynomial.X 1,0,0]
theorem base_on (u : Words) (i : I) (P : Form3) :
    base (center u i (up P)) = look (P1.node i) P := by
  suffices base.comp ((center u i).comp up) = look (P1.node i) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [look_apply,layers,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply]
    simp [base,center,up]
  · intro j
    induction j using Fin.cases with
    | zero =>
      rw [look_apply,layers,finSuccEquiv_X_zero]
      simp [base,center,up]
    | succ j =>
      rw [look_apply,layers,finSuccEquiv_X_succ]
      fin_cases j <;> simp [base,center,up]
theorem center_cost (hf : WeightCap joint n F) (u : Words) (i : I) :
    WeightCap joint n (center u i F) := by
  apply hf.substitute
  · intro c; simp only [center,eval₂Hom_C]; exact WeightCap.const _
  · intro j
    have hx (c : K) : WeightCap joint 0 (C c : Form) := WeightCap.const c
    have ht (a b : K) (l : Fin 5) (hl : joint l = 1) :
        WeightCap joint 1 (C a+MvPolynomial.X l*C b) :=
      ((hx a).mono (by decide)).add
        (((WeightCap.var l).mul (hx b)).mono (by omega))
    rw [center,eval₂Hom_X']
    fin_cases j
    · exact (WeightCap.var 0).add (hx _)
    · exact WeightCap.var 1
    · exact WeightCap.var 2
    · exact (WeightCap.var 3).add (ht _ _ 1 rfl)
    · exact (WeightCap.var 4).add (ht _ _ 2 rfl)
theorem center_smul (u : Words) (i : I) (a : K) (F : Form) :
    center u i (a • F) = a • center u i F := by
  rw [smul_eq_C_mul,map_mul,center,eval₂Hom_C,smul_eq_C_mul]
end Koala73.Slices.Cut
end
end
