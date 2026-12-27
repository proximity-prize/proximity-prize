-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky042
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzMissFailure -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {b w m u n k S h E r μ ν : ℕ}
    {A : I → Frame} {z : L} {q : I → ℕ}
variable {f : K → Polynomial L} {Γ : Finset K}
def failure (P : Panel) (A : I → Frame) (q : I → ℕ) (g : Polynomial L) (z : L)
    (i : I) := q i = 4 ∧ ¬(A i).hit g z ∧ (top ((A i).move P)).eval z = 0
def lost (P : Panel) (A : I → Frame) (q : I → ℕ) (g : Polynomial L) (z : L) :=
  (univ.filter (failure P A q g z)).card
def bad (ν : ℕ) (P : Panel) (A : I → Frame) (q : I → ℕ)
    (f : K → Polynomial L) (Γ : Finset K) :=
  Γ.filter fun z => ν < lost P A q (f z) (label z)
theorem failure_bound (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q) (hf : Solves f Γ P) (i : I) :
    (Γ.filter fun z => failure P A q (f z) (label z) i).card ≤
      if 5 ≤ Axis.Forced.bump q i then E else 0 := by
  by_cases hq : q i = 4
  · rw [ite_eq_left (show 5 ≤ Axis.Forced.bump q i by rw [Axis.Forced.bump,hq])]
    have hm := ready hi hu hv (A := A i) ((pow_dvd_pow _ hq.ge).trans (hh.vanish i))
    have hd := ((A i).move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
    rcases hm.nonempty with hn|hn
    · refine (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
        label.injective.injOn ?_).trans ((Apex.face_degree ..).trans hd)
      intro z hz
      obtain ⟨hz,_,hmiss,hzero⟩ := mem_filter.mp hz
      rw [← residual_root hm (hf z hz) hmiss,hzero,zero_mul]
    · refine (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
        label.injective.injOn ?_).trans ((Apex.face_degree ..).trans hd)
      exact fun _ hz => (mem_filter.mp hz).2.2.2
  · simp [failure,hq]
theorem bad_price (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q) (hf : Solves f Γ P) (ν : ℕ) :
    (ν+1)*(bad ν P A q f Γ).card ≤ cnt q 4 * E := by
  rw [← Axis.Forced.bump_eq]
  exact charge_select Γ (Axis.Forced.bump q)
    (fun z => failure P A q (f z) (label z)) (failure_bound hi hu hv he hh hf)
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissCredit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {b w m u n k S h E r μ ν : ℕ}
    {A : I → Frame} {z : L} {q : I → ℕ}
variable {f : Polynomial L}
def need (n m u r : ℕ) := (m + if 5 ≤ n then u else 0) + alt n r
def plan (q : I → ℕ) (b w m u r : ℕ) : Scheme :=
  ⟨b,w,fun i => need (q i) m u r⟩
def weight (P : Panel) (A : I → Frame) (q : I → ℕ) (f : Polynomial L) (z : L)
    (m u r : ℕ) (i : I) :=
  (if (A i).hit f z then (m + if 5 ≤ q i then u else 0) else 0) +
    if failure P A q f z i then 0 else alt (q i) r
theorem balance (P : Panel) (A : I → Frame) (q : I → ℕ) (f : Polynomial L) (z : L)
    (b w m u r : ℕ) :
    (boost q b w m u).credit A f z + r*quartic q =
      (∑ i, weight P A q f z m u r i) + r*lost P A q f z := by
  unfold Scheme.credit quartic lost
  rw [Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : failure P A q f z i
  · simp [weight,boost,h,h.1]
  · by_cases he : q i = 4 <;> simp [weight,boost,h,alt,he]
theorem credit (hs : target ≤ score A f z) (hl : lost₄ A f z q ≤ μ)
    (hr : lost P A q f z ≤ ν) (m u r : ℕ) :
    m*target + u*(cnt q 5-μ) + r*(quartic q-ν) ≤
      ∑ i, weight P A q f z m u r i := by
  rw [Nat.mul_sub r]
  apply gain_arith (balance P A q f z 0 0 m u r) (gain_floor hs hl 0 0 m u)
    (Nat.mul_le_mul_left r hr)
  exact Nat.mul_le_mul_left _ (card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
theorem order (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q) (he : sample f z P = 0) (hq : jdeg Q ≤ b)
    (ht : trained₄ A q (plan q b w m u r) P Q)
    (hg : ∀ i, xVar^(alt (q i) r) ∣ scale (targetPoly (A i) P b Q)) (i : I) :
    (Polynomial.X - Polynomial.C (A i).α)^(weight P A q f z m u r i) ∣ sample f z Q := by
  by_cases hm : (A i).hit f z
  · obtain ⟨M,hM⟩ := ht i
    have hx := (A i).contact_at hm hM
    rw [map_sub,map_mul,he,zero_mul,sub_zero] at hx
    rw [weight,ite_eq_left hm,ite_eq_right (show ¬failure P A q f z i from
      fun h => h.2.1 hm)]
    exact hx
  · by_cases h₄ : q i = 4
    · by_cases hd : (top ((A i).move P)).eval z = 0
      · rw [weight,ite_eq_right hm,ite_eq_left (show failure P A q f z i from ⟨h₄,hm,hd⟩),
          zero_add,pow_zero]
        exact one_dvd _
      · rw [weight,ite_eq_right hm,ite_eq_right (show ¬failure P A q f z i from
          fun h => hd h.2.2),zero_add]
        exact miss_contact hq (ready hi hu hv ((pow_dvd_pow _ h₄.ge).trans (hh.vanish i)))
          he hm hd (hg i)
    · simp [weight,hm,alt,h₄]
end Miss
end Pressure
end Quartz71
end
end

set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {D J f : Polynomial L} {b w m u n k S h E : ℕ}
namespace Fibre
/-- Pad by total degree in the two jet coordinates. -/
def padBoth (F : Panel) (b : ℕ) : Panel →ₗ[L] Panel :=
  (MvPolynomial.basisMonomials (Fin 4) L).constr L
    (fun d => F^(b-(d 0+d 1)) * monomial d 1)
theorem padBoth_mono (F : Panel) (b : ℕ) (d : Exp) (a : L) :
    padBoth F b (monomial d a) = F^(b-(d 0+d 1))*monomial d a := by
  have ho : padBoth F b (monomial d 1) = F^(b-(d 0+d 1))*monomial d 1 := by
    simpa only [padBoth,coe_basisMonomials] using
      (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L
        (fun d => F^(b-(d 0+d 1)) * monomial d 1) d
  have he : monomial d a = a • (monomial d 1 : Panel) := by
    rw [smul_monomial,smul_eq_mul,mul_one]
  rw [he,map_smul,ho,mul_smul_comm]
def lower (D J : Polynomial L) (b : ℕ) : Panel →ₗ[L] Panel :=
  (changeU (uVar+zp J)).toLinearMap.comp (padBoth (zp D) b)
def stretch (D : Polynomial L) : Panel →ₐ[L] Panel :=
  bind₁ ![zp D*uVar,zp D*vVar,xVar,zVar]
@[simp] theorem stretch_C (D : Polynomial L) (a : L) :
    stretch D (MvPolynomial.C a) = MvPolynomial.C a := bind₁_C_right ..
@[simp] theorem stretch_X (D : Polynomial L) (i : Fin 4) :
    stretch D (MvPolynomial.X i) = ![zp D*uVar,zp D*vVar,xVar,zVar] i := bind₁_X_right ..
@[simp] theorem stretch_u (D : Polynomial L) : stretch D uVar = zp D*uVar := stretch_X ..
@[simp] theorem stretch_v (D : Polynomial L) : stretch D vVar = zp D*vVar := stretch_X ..
@[simp] theorem stretch_x (D : Polynomial L) : stretch D xVar = xVar := stretch_X ..
@[simp] theorem stretch_z (D : Polynomial L) : stretch D zVar = zVar := stretch_X ..
@[simp] theorem stretch_zp (D J : Polynomial L) : stretch D (zp J) = zp J := by
  induction J using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ]
  | monomial n a => rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_X,zp_C,
      map_mul,map_pow,stretch_z,stretch_C]
@[simp] theorem scale_zp (D : Polynomial L) : scale (zp D) = zp D := by
  induction D using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ]
  | monomial n a => rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_X,zp_C,
      map_mul,map_pow,scale_z,scale_C]
theorem commutes (D : Polynomial L) (Q : Panel) :
    stretch D (scale Q) = scale (stretch D Q) := by
  suffices (stretch D).comp scale = scale.comp (stretch D) by
    exact DFunLike.congr_fun this Q
  ext i : 1
  fin_cases i <;> simp [uVar,vVar,xVar,zVar] <;> ring
theorem restores (hu : jdeg Q ≤ b) :
    stretch D (lower D J b Q) = liftAt D J b Q := by
  rw [Q.as_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have hm := jdeg_le.mp hu d hd
  have h₀ := Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg D).le)
  change stretch D (changeU _ (padBoth _ _ _)) = changeU _ (pad _ _ _)
  rw [padBoth_mono,pad_mono,map_mul (changeU _),map_mul (changeU _),
    change_fixed _ (degree_free h₀ _),change_fixed _ (degree_free h₀ _),
    change_mono,change_mono]
  simp only [map_mul,map_pow,map_add,stretch_zp,stretch_u,stretch_v,stretch_x,stretch_z,stretch_C,
    mul_pow]
  have he : b-d 0 = b-(d 0+d 1)+d 1 := by omega
  rw [he,pow_add]
  ring

def cost (E : ℕ) : Fin 4 → ℕ := ![E,E,0,1]
theorem zp_cost (D : Polynomial L) (E : ℕ) :
    weightedTotalDegree (cost E) (zp D) ≤ D.natDegree := by
  conv_lhs => rw [D.as_sum_range_C_mul_X_pow,map_sum]
  apply wt_sum
  intro i hi
  rw [map_mul,zp_C,map_pow,zp_X]
  refine (weightedTotalDegree_mul_le ..).trans
    ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans ?_)
  rw [weightedTotalDegree_C,wt_var,show cost E 3 = 1 by rfl,mul_one,zero_add]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem lower_wt (v : Fin 4 → ℕ) (hd : weightedTotalDegree v (zp D) ≤ n)
    (hj : weightedTotalDegree v (zp J) ≤ v 0)
    (hw : ∀ d ∈ Q.support, (b-(d 0+d 1))*n + Finsupp.weight v d ≤ m) :
    weightedTotalDegree v (lower D J b Q) ≤ m := by
  have h₀ := Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg D).le)
  have hl : weightedTotalDegree v (uVar+zp J) ≤ 0 + v 0 := by
    rw [zero_add]
    exact (wt_add ..).trans (max_le (wt_var _ _).le hj)
  conv_lhs => rw [Q.as_sum,map_sum]
  apply wt_sum
  intro d he
  change weightedTotalDegree v (changeU _ (padBoth _ _ _)) ≤ _
  rw [padBoth_mono,map_mul,change_fixed _ (degree_free h₀ _)]
  refine (weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
    ((weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ hd))
    (mono_change v hl d (Q.coeff d))).trans ?_)
  rw [mul_zero,zero_add]
  exact hw d he

theorem lower_caps (hd : D.natDegree ≤ E) (hj : J.natDegree ≤ E)
    (hq : Q ∈ strip b w S) :
    ∀ d ∈ (lower D J b Q).support, d 0+d 1 ≤ b ∧ d 1 ≤ w ∧
      d 3 < S+(b-(d 0+d 1))*E := by
  have h₀ : jdeg (lower D J b Q) ≤ b := by
    refine lower_wt _ (zp_jdeg D).le ((zp_jdeg J).le.trans (Nat.zero_le _)) ?_
    intro d h
    rw [mul_zero,zero_add,exp_weight]
    simpa using (mem_strip.mp hq d h).1
  have h₁ : degreeOf 1 (lower D J b Q) ≤ w := by
    rw [← weightedTotalDegree_piSingle]
    refine lower_wt _ (zp_wt _ (by simp [Pi.single_apply]) D).le
      ((zp_wt _ (by simp [Pi.single_apply]) J).le.trans (Nat.zero_le _)) ?_
    intro d h
    rw [mul_zero,zero_add,exp_weight]
    simpa [Pi.single_apply] using (mem_strip.mp hq d h).2.1
  have h₃ : weightedTotalDegree (cost E) (lower D J b Q) ≤ S+b*E-1 := by
    refine lower_wt _ ((zp_cost D E).trans hd) ((zp_cost J E).trans hj) ?_
    intro d h
    obtain ⟨hu,_,hz⟩ := mem_strip.mp hq d h
    have ha := congrArg (· * E) (Nat.sub_add_cancel hu)
    rw [exp_weight]
    simp [cost]
    rw [Nat.add_mul (b-(d 0+d 1)),Nat.add_mul] at ha
    omega
  intro d h
  have hl := jdeg_le.mp h₀ d h
  refine ⟨hl,degreeOf_le_iff.mp h₁ d h,?_⟩
  have ht := (show Finsupp.weight (cost E) d ≤ _ from Finset.le_sup h).trans h₃
  rw [exp_weight] at ht
  have he := congrArg (· * E) (Nat.sub_add_cancel hl)
  rw [Nat.add_mul (b-(d 0+d 1)),Nat.add_mul] at he
  have hs : 0 < S := by
    by_contra! he'
    have hn : Q = 0 := by
      by_contra hne
      obtain ⟨e,he⟩ := support_nonempty.mpr hne
      exact (mem_strip.mp hq e he).2.2.not_ge (by omega)
    simp [hn] at h
  simp [cost] at ht
  omega

/-- Each total degree uses a different number of coefficient slots. -/
abbrev Slots (b w S E m : ℕ) :=
  (l : Fin (b+1)) × (j : Fin (min l.val w + 1)) ×
    Fin (spanAt w m l j) × Fin (S+(b-l.val)*E)
def space (b w S E m : ℕ) : Submodule L (Panel ⧸ curtain m) :=
  LinearMap.range (mix fun i : Slots b w S E m =>
    trim m (wave i.1 (min i.1 w) i.2.1 i.2.2.1 i.2.2.2))
instance (b w S E m : ℕ) : Module.Finite L (space b w S E m) := by
  unfold space
  infer_instance
def saving (b w m : ℕ) := ∑ l ∈ range (b+1),
  ∑ j ∈ range (min l w+1), l * spanAt w m l j
theorem card (b w S E m : ℕ) :
    Fintype.card (Slots b w S E m) + E * saving b w m = (S+b*E)*area b w m := by
  simp only [Slots,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  rw [saving,area,mul_sum,mul_sum,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum,mul_sum,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h := Nat.le_of_lt_succ l.isLt
  change spanAt w m l j * (S+(b-l.val)*E) + E*(l.val*spanAt w m l j) =
    (S+b*E)*spanAt w m l j
  rw [show S+b*E = S+(b-l.val)*E+l.val*E by
    rw [add_assoc,← add_mul,Nat.sub_add_cancel h]]
  ring
theorem rank (b w S E m : ℕ) :
    finrank L (space b w S E m) + E*saving b w m ≤ (S+b*E)*area b w m := by
  rw [← card]
  exact Nat.add_le_add_right ((LinearMap.finrank_range_le _).trans (finrank_pi L).le) _
variable {l j r : ℕ}
theorem wave_mem (hl : l ≤ b) (hj : j ≤ min l w) (hk : k < S+(b-l)*E) (a : ℕ) :
    trim m (wave l (min l w) j a k) ∈ space b w S E m := by
  by_cases ha : a < spanAt w m l j
  · exact in_mix _ (⟨⟨l,Nat.lt_succ_of_le hl⟩,⟨j,Nat.lt_succ_of_le hj⟩,
      ⟨a,ha⟩,⟨k,hk⟩⟩ : Slots b w S E m)
  · have hx : m ≤ a+(l-min l w)+2*j := by unfold spanAt at ha; omega
    have he : xVar^m ∣ wave l (min l w) j a k :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (pow_dvd_pow _ hx) _) _) _) _
    rw [trim_zero.mpr he]
    exact Submodule.zero_mem _
theorem wave_space (hl : l ≤ b) (hj : j ≤ r) (hr : r ≤ min l w)
    (hk : k < S+(b-l)*E) (a : ℕ) :
    trim m (wave l r j a k) ∈ space b w S E m := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction n generalizing j r a with
  | zero =>
    simp only [add_zero] at hn
    subst r
    exact wave_mem hl hj hk a
  | succ n ih =>
    have hb : r < l := by omega
    rw [wave_step hj hb,map_sub]
    exact Submodule.sub_mem _ (ih (by omega : j ≤ r+1) _ (by omega))
      (ih (by omega : j+1 ≤ r+1) _ (by omega))
theorem scaled (hd : D.natDegree ≤ E) (hj : J.natDegree ≤ E)
    (hq : Q ∈ strip b w S) (m : ℕ) :
    trim m (scale (lower D J b Q)) ∈ space b w S E m := by
  rw [(lower D J b Q).as_sum,map_sum,map_sum]
  refine Submodule.sum_mem _ fun d h => ?_
  obtain ⟨hu,hv,hz⟩ := lower_caps hd hj hq d h
  rw [scale_unit,map_smul]
  exact Submodule.smul_mem _ _
    (wave_space hu (Nat.zero_le _) (le_min (Nat.le_add_left ..) hv) hz _)

abbrev Data (q : I → ℕ) (b w S E m : ℕ) :=
  (i : I) → space b w (S+b) E (alt (q i) m)
instance (q : I → ℕ) (b w S E m : ℕ) : Module.Finite L (Data q b w S E m) := by
  unfold Data
  infer_instance
def charge (q : I → ℕ) (b w S E m : ℕ) :=
  (S+b+b*E)*(quartic q * area b w m) - E*(quartic q*saving b w m)
theorem total (q : I → ℕ) (b w S E m : ℕ) :
    finrank L (Data q b w S E m) ≤ charge q b w S E m := by
  let _ : ∀ i : I, Module.Free L (space b w (S+b) E (alt (q i) m)) := fun i => inferInstance
  have ha (i : I) : area b w (alt (q i) m) = if q i = 4 then area b w m else 0 := by
    unfold alt
    split
    · rfl
    · exact area_zero ..
  have hs (i : I) : saving b w (alt (q i) m) = if q i = 4 then saving b w m else 0 := by
    unfold alt
    split
    · rfl
    · have hz (l j : ℕ) : spanAt w 0 l j = 0 := by unfold spanAt; omega
      simp [saving,hz]
  have hx := sum_le_sum (s := univ) (fun (i : I) _ => rank b w (S+b) E (alt (q i) m))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hx
  simp only [ha,hs,←sum_filter,sum_const,smul_eq_mul,quartic] at hx
  rw [finrank_pi_fintype,charge]
  exact Nat.le_sub_of_add_le hx

def projection (A : Frame) (P : Panel) (b : ℕ) : Panel →ₗ[L] Panel :=
  (lower (top (A.move P)) (line (A.move P)) b).comp A.move.toLinearMap
theorem room (he : degreeOf 3 P + 4 ≤ E) (hu : jdeg P ≤ 4)
    (hq : Q ∈ strip b w S) (A : Frame) (m : ℕ) :
    trim m (scale (projection A P b Q)) ∈ space b w (S+b) E m := by
  have hz := (A.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
  exact scaled ((Apex.face_degree _ 4 0 0).trans hz) ((Apex.face_degree _ 2 1 1).trans hz)
    (A.move_strip hq) _
def panel (A : I → Frame) (q : I → ℕ) (he : degreeOf 3 P + 4 ≤ E)
    (hu : jdeg P ≤ 4) (b w S h m : ℕ) :
    box b w S h →ₗ[L] Data q b w S E m :=
  LinearMap.pi fun i =>
    ((trim (alt (q i) m)).comp (scale.toLinearMap.comp
      ((projection (A i) P b).comp (box b w S h).subtype))).codRestrict _
      fun Q => room he hu (box_strip Q.property) (A i) _
theorem restore_target (A : Frame) (hb : jdeg Q ≤ b) :
    stretch (top (A.move P)) (scale (projection A P b Q)) = scale (targetPoly A P b Q) := by
  rw [commutes]
  exact congrArg (fun R : Panel => scale R) (restores (Q := A.move Q) (b := b)
    (D := top (A.move P)) (J := line (A.move P)) ((A.move_jdeg Q).trans hb))
theorem panel_zero {A : I → Frame} {q : I → ℕ}
    {he : degreeOf 3 P + 4 ≤ E} {hu : jdeg P ≤ 4}
    {Q : box b w S h} (hz : panel A q he hu b w S h m Q = 0) (i : I) :
    xVar^(alt (q i) m) ∣ scale (targetPoly (A i) P b Q.val) := by
  have hg : xVar^(alt (q i) m) ∣ scale (projection (A i) P b Q.val) :=
    trim_zero.mp (congrArg Subtype.val (congrFun hz i))
  have ht := map_dvd (stretch (top ((A i).move P))) hg
  have hb : jdeg Q.val ≤ b :=
    jdeg_le.mpr fun d hd => (mem_box.mp Q.property d hd).1
  rw [map_pow,stretch_x,restore_target (A i) hb] at ht
  exact ht

end Fibre
end Miss
end Pressure
end Quartz71
end

/- QuartzMissTrain -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
def depth (q : I → ℕ) (m u l k a μ ν : ℕ) :=
  m*target + u*(cnt q 5-μ) + l*(quartic q-ν) + k*a
def fee (q : I → ℕ) (b v S l E : ℕ) :=
  Fibre.charge q b v S E l
theorem train {A : I → Frame} {J : Switch} (hJ : Layout J a)
    (hi : Irreducible P) (hj : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q)
    (hb : Bounds (plan q b v m u l) P k S h)
    (hc : fits P (plan q b v m u l) q S h a k (fee q b v S l E)) :
    ∃ Q ∈ box b v S h, ¬P ∣ Q ∧ trained₄ A q (plan q b v m u l) P Q ∧
      residue J P Q b k ∧ ∀ i, xVar^(alt (q i) l) ∣ scale (targetPoly (A i) P b Q) := by
  have hd := Fibre.total q b v S E l
  obtain ⟨Q,hnd,ht,hr,hg⟩ := @Congruence.train P a k S J h (plan q b v m u l) q A hJ hi hj hv hh hb
    (Fibre.Data q b v S E l) inferInstance inferInstance inferInstance
    (Fibre.panel A q he hj.le b v S h l) (lt_of_le_of_lt (Nat.add_le_add_left hd _) hc)
  exact ⟨Q,Q.property,hnd,ht,hr,Fibre.panel_zero hg⟩
theorem fixed (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (ha : Function.Injective fun i => (frame r B V F w i).α)
    (hz : z ∈ t) (hi : Irreducible P) (hj : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hex : Exact (frame r B V F w) P q)
    (he : sample (raw f z) (label z) P = 0) (hq : jdeg Q ≤ b)
    (ht : trained₄ (frame r B V F w) q (plan q b v m u l) P Q)
    (hr : residue (bank B V F w) P Q b k)
    (hg : ∀ i, xVar^(alt (q i) l) ∣ scale (targetPoly (frame r B V F w i) P b Q))
    (hl : lost₄ (frame r B V F w) (raw f z) (label z) q ≤ μ)
    (hm : lost P (frame r B V F w) q (raw f z) (label z) ≤ ν)
    (hx : Pressure.ht Q < depth q m u l k a μ ν) : sample (raw f z) (label z) Q = 0 := by
  by_contra hn
  have hd := residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
    (bank_coprime hh hz _) hj hq he
  rw [bank_value hh] at hd
  have hy := floor_degree ha (ho.degree hh hz) hn hd (lift_clean (hh.safe z hz))
    _ (order hi hj.le hv hex he hq ht hg)
  rw [lift_degree,hh.height z hz] at hy
  exact hx.not_ge ((Nat.add_le_add_right (credit (ho.hits hh hz) hl hm _ _ _) _).trans hy)
end Miss
end Pressure
end Quartz71
end
end
end Twice
