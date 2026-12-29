import ProximityPrize.SubmissionLower.Arc026
import ProximityPrize.SubmissionLower.ScalarPairRate
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {n b e z m : ℕ}
abbrev Biv (k : Type) [Field k] := Polynomial (Polynomial k)
variable {P : Biv k} {t : Polynomial k}

def res (P : Biv k) (b : ℕ) := resultant P (derivative P) b (b-1)
theorem move (hP : P.natDegree=b) (t : Polynomial k) :
    res (taylor t P) b = res P b := by
  let ι := algebraMap (Polynomial k) (FractionRing (Polynomial k))
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  apply hi
  unfold res
  rw [←resultant_map_map,←resultant_map_map,←derivative_map,←derivative_map,map_taylor,←taylor_derivative]
  have hdeg : (P.map ι).natDegree=b := (natDegree_map_eq_of_injective hi _).trans hP
  have he := Aster71.Pool.resultant_shift (P.map ι)
    (show (derivative (P.map ι)).natDegree ≤ b-1 by
      simpa only [hdeg] using natDegree_derivative_le (P.map ι)) (ι t)
  rwa [hdeg] at he

theorem det_dvd {A : Matrix (Fin n) (Fin n) (Polynomial k)} (r c : Fin n → ℕ)
    (hw : ∀ i j,t^(r i-c j) ∣ A i j)
    (hh : e+∑ j,c j ≤ ∑ i,r i) : t^e ∣ A.det := by
  rw [Matrix.det_apply']
  refine dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
  have h : e ≤ ∑ j,(r (σ j)-c j) := by
    have hsum : (∑ j,r (σ j)) ≤ (∑ j,(r (σ j)-c j)) + ∑ j,c j := by
      rw [←sum_add_distrib]
      exact sum_le_sum fun _ _ => by omega
    rw [Equiv.sum_comp σ r] at hsum
    omega
  refine (pow_dvd_pow _ h).trans ?_
  rw [←prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ (fun _ _ => hw _ _)

theorem det_high {A : Matrix (Fin n) (Fin n) (Polynomial k)} (r c : Fin n → ℕ)
    (hw : ∀ i j,A i j ≠ 0 → (A i j).natDegree+r i ≤ c j)
    (hh : ∑ j,c j ≤ e+∑ i,r i) : A.det.natDegree ≤ e := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  by_cases hz : ∏ j,A (σ j) j = 0
  · simp [hz]
  refine (natDegree_mul_le ..).trans ?_
  rw [natDegree_intCast,zero_add]
  apply (natDegree_prod_le _ _).trans
  have hs := sum_le_sum (s:=univ) (fun j hj => hw (σ j) j (fun h => hz (prod_eq_zero hj h)))
  rw [sum_add_distrib,Equiv.sum_comp σ r] at hs
  omega

def top (P : Biv k) (z : ℕ) :=
  ∀ i,P.coeff i ≠ 0 → (P.coeff i).natDegree + 131071*i ≤ z

def fee (b z : ℕ) := (b+(b-1))*z-131071*(b*b)

theorem res_high (hp : top P z) (hb : 0<b) (hu : b≤8) (hz : 131071*b ≤ z) :
    (res P b).natDegree ≤ fee b z := by
  let r (i : Fin (b+(b-1))) := 131071*i.val
  let c (j : Fin (b+(b-1))) : ℕ := j.addCases
    (fun x : Fin b => z-131071+131071*x.val) (fun x : Fin (b-1) => z+131071*x.val)
  apply det_high r c
  · intro i j
    unfold sylvester r c
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left,Fin.addCases_left]
      split
      next hj =>
        rw [coeff_derivative]
        intro hn
        have he := hp _ (left_ne_zero_of_mul hn)
        refine (Nat.add_le_add_right (natDegree_mul_le ..) _).trans ?_
        rw [←Nat.cast_succ,natDegree_natCast,add_zero]
        have := hj.1
        omega
      exact fun hn => (hn rfl).elim
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        intro hn
        have he := hp _ hn
        have := hj.1
        omega
      exact fun hn => (hn rfl).elim
  unfold c r
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,Fin.coe_castAdd,Fin.val_natAdd,
    Nat.mul_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  unfold fee
  interval_cases b <;> simp only [Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> omega

def lower (t : Polynomial k) (P : Biv k) (b : ℕ) (w : List ℕ) :=
  ∀ i : ℕ,i ≤ b → t^(w.getD i 0) ∣ P.coeff i

def charge (b : ℕ) (c : List ℕ) (j : Fin (b+(b-1))) : ℕ :=
  j.addCases (fun u : Fin b => c.getD u.val 0)
    (fun u : Fin (b-1) => c.getD (b+u.val) 0)

def valid (b e : ℕ) (w r c : List ℕ) :=
  (e+∑ j,charge b c j ≤ ∑ i : Fin (b+(b-1)),r.getD i.val 0) ∧
  (∀ (i : Fin (b+(b-1))) (j : Fin b), j.val ≤ i.val → i.val ≤ j.val+(b-1) →
    r.getD i.val 0 ≤ c.getD j.val 0+w.getD (i.val-j.val+1) 0) ∧
  (∀ (i : Fin (b+(b-1))) (j : Fin (b-1)), j.val ≤ i.val → i.val ≤ j.val+b →
    r.getD i.val 0 ≤ c.getD (b+j.val) 0+w.getD (i.val-j.val) 0)

instance (b e : ℕ) (w r c : List ℕ) : Decidable (valid b e w r c) := by
  unfold valid
  infer_instance

theorem res_low {w r c : List ℕ} (hl : lower t P b w) (h : valid b e w r c) :
    t^e ∣ res P b := by
  apply det_dvd (fun i => r.getD i.val 0) (charge b c) _ h.1
  intro i j
  unfold sylvester charge
  rw [Matrix.of_apply]
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.addCases_left,Fin.addCases_left]
    split
    next hj =>
      rw [coeff_derivative]
      have hh := h.2.1 i j hj.1 hj.2
      have := j.isLt
      have := hj.2
      exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le_iff_le_add'.mpr hh)).trans
        (hl _ (by omega))) _
    exact dvd_zero _
  | right j =>
    rw [Fin.addCases_right,Fin.addCases_right]
    split
    next hj =>
      have hh := h.2.2 i j hj.1 hj.2
      have := hj.2
      exact (pow_dvd_pow _ (Nat.sub_le_iff_le_add'.mpr hh)).trans (hl _ (by omega))
    exact dvd_zero _

end Scalar7109.Discs
end

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {n b e z m : ℕ}
variable {P Q G E : Biv k} {t : Polynomial k}
structure Gauge (k : Type) [Field k] where
  val : Polynomial k → ℤ
  mul : ∀ x y,x≠0 → y≠0 → val (x*y)=val x+val y
  sub : ∀ x y (b : ℤ),(x≠0 → b≤val x) → (y≠0 → b≤val y) → x-y≠0 → b≤val (x-y)

variable (g : Gauge k) (u : ℤ)
def low (P : Biv k) (b : ℤ) :=
  ∀ i,P.coeff i ≠ 0 → b ≤ g.val (P.coeff i)+u*i

theorem first (h : P ≠ 0) : ∃ i,P.coeff i ≠ 0 ∧
    ∀ j,P.coeff j≠0 → g.val (P.coeff i)+u*i ≤ g.val (P.coeff j)+u*j ∧
      (g.val (P.coeff i)+u*i = g.val (P.coeff j)+u*j → i≤j) := by
  let f (i : ℕ) := g.val (P.coeff i)+u*i
  obtain ⟨i,hi,he⟩ := exists_min_image P.support f (Polynomial.support_nonempty.mpr h)
  let A := P.support.filter fun j => f j=f i
  obtain ⟨j,hj,hm⟩ := exists_min_image A id ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨hj,eq⟩ := mem_filter.mp hj
  refine ⟨j,mem_support_iff.mp hj,fun r hr => ⟨eq.trans_le (he _ (mem_support_iff.mpr hr)),?_⟩⟩
  intro hx
  exact hm _ (mem_filter.mpr ⟨mem_support_iff.mpr hr,hx.symm.trans eq⟩)

theorem split_low {b : ℤ} (h : low g u (P*Q) b)
    (i j : ℕ) (hi : P.coeff i ≠ 0) (hj : Q.coeff j ≠ 0) :
    b ≤ g.val (P.coeff i)+u*i+(g.val (Q.coeff j)+u*j) := by
  obtain ⟨a,ha,hm⟩ := first g u (show P≠0 by intro he; rw [he,coeff_zero] at hi;contradiction)
  obtain ⟨c,hc,hn⟩ := first g u (show Q≠0 by intro he; rw [he,coeff_zero] at hj;contradiction)
  apply le_trans _ (add_le_add (hm _ hi).1 (hn _ hj).1)
  by_contra! hsmall
  let f (p : ℕ × ℕ) := P.coeff p.1*Q.coeff p.2
  let M := g.val (P.coeff a*Q.coeff c)+1
  have hm' : M = g.val (P.coeff a)+g.val (Q.coeff c)+1 := by unfold M;rw [g.mul _ _ ha hc]
  have key (s : Finset (ℕ × ℕ)) (hs : ∀ p∈s,p.1+p.2=a+c ∧ p≠(a,c)) :
      ∀ x : Polynomial k,(x≠0 → M≤g.val x) →
      x-∑ p∈s,f p≠0 → M≤g.val (x-∑ p∈s,f p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      intro x hx
      rw [sum_insert hp,←sub_sub]
      apply ih (fun r hr => hs r (mem_insert_of_mem hr))
      apply g.sub _ _ _ hx
      intro hne
      obtain ⟨he,hd⟩ := hs p (mem_insert_self ..)
      have h₁ := left_ne_zero_of_mul hne
      have h₂ := right_ne_zero_of_mul hne
      obtain ⟨h₃,h₄⟩ := hm p.1 h₁
      obtain ⟨h₅,h₆⟩ := hn p.2 h₂
      have he' : u*(p.1:ℤ)+u*p.2=u*(a:ℤ)+u*c := by
        rw [←mul_add,←mul_add,←Nat.cast_add,←Nat.cast_add,he]
      unfold f
      rw [g.mul _ _ h₁ h₂]
      by_contra! hh
      apply hd
      apply Prod.ext <;> simp only <;> omega
  have hh : (P*Q).coeff (a+c)≠0 → M ≤ g.val ((P*Q).coeff (a+c)) := by
    intro hh
    have he := h _ hh
    rw [Nat.cast_add,mul_add] at he
    omega
  have hmem : (a,c) ∈ antidiagonal (a+c) := by simp
  have he := key ((antidiagonal (a+c)).erase (a,c)) (fun p hp =>
    ⟨mem_antidiagonal.mp (mem_erase.mp hp).2,(mem_erase.mp hp).1⟩) _ hh
  rw [coeff_mul,←add_sum_erase _ _ hmem,add_sub_cancel_right] at he
  have hh' : g.val (P.coeff a*Q.coeff c)+1 ≤ g.val (P.coeff a*Q.coeff c) := he (mul_ne_zero ha hc)
  omega

def highGauge (k : Type) [Field k] : Gauge k where
  val x := -(x.natDegree:ℤ)
  mul x y hx hy := by rw [natDegree_mul hx hy];omega
  sub x y b hx hy h := by
    by_cases hx' : x=0
    · subst x
      rw [zero_sub,natDegree_neg]
      exact hy (by simpa using h)
    by_cases hy' : y=0
    · subst y
      rw [sub_zero]
      exact hx hx'
    have := natDegree_sub_le x y
    specialize hx hx'
    specialize hy hy'
    omega

def localGauge (α : k) (v : ℕ) : Gauge k where
  val x := ↑(v*rootMultiplicity α x)
  mul x y hx hy := by rw [rootMultiplicity_mul (mul_ne_zero hx hy),Nat.mul_add,Nat.cast_add]
  sub x y b hx hy h := by
    by_cases hx' : x=0
    · subst x
      have hy0 : y≠0 := by simpa using h
      have hh := (le_rootMultiplicity_iff h).mpr (dvd_sub (dvd_zero _) (pow_rootMultiplicity_dvd y α))
      exact (hy hy0).trans (by exact_mod_cast Nat.mul_le_mul_left v hh)
    by_cases hy' : y=0
    · subst y
      rw [sub_zero]
      exact hx hx'
    have hl : min (rootMultiplicity α x) (rootMultiplicity α y) ≤ rootMultiplicity α (x-y) :=
      (le_rootMultiplicity_iff h).mpr (dvd_sub ((le_rootMultiplicity_iff hx').mp (min_le_left ..))
        ((le_rootMultiplicity_iff hy').mp (min_le_right ..)))
    have hh := Nat.mul_le_mul_left v hl
    rcases le_total (rootMultiplicity α x) (rootMultiplicity α y) with he|he
    · rw [min_eq_left he] at hh
      exact (hx hx').trans (by exact_mod_cast hh)
    rw [min_eq_right he] at hh
    specialize hx hx'
    specialize hy hy'
    omega

def weight (P : Biv k) := P.support.sup fun i => (P.coeff i).natDegree+131071*i

theorem weight_le : weight P ≤ z ↔ top P z := by
  simp only [weight,Finset.sup_le_iff,mem_support_iff,top]

theorem degree_le (h : P≠0) : 131071*P.natDegree ≤ weight P := by
  have hh := (weight_le.mp le_rfl : top P (weight P)) _ (show P.coeff P.natDegree ≠ 0 by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h)
  omega

theorem weight_mul (hp : P≠0) (hq : Q≠0) :
    weight P+weight Q ≤ weight (P*Q) := by
  have h : low (highGauge k) (-131071) (P*Q) (-(weight (P*Q):ℤ)) := by
    intro i hi
    have := (weight_le.mp le_rfl : top (P*Q) (weight (P*Q))) i hi
    simp only [highGauge]
    omega
  obtain ⟨i,hi,he⟩ := P.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hp)
    (fun i => (P.coeff i).natDegree+131071*i)
  obtain ⟨j,hj,hf⟩ := Q.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hq)
    (fun i => (Q.coeff i).natDegree+131071*i)
  have hs := split_low _ _ h i j (mem_support_iff.mp hi) (mem_support_iff.mp hj)
  simp only [highGauge] at hs
  unfold weight at hs
  unfold weight
  rw [he,hf]
  omega

variable (K' : Type) [Field K'] [Algebra (Polynomial k) K'] [IsFractionRing (Polynomial k) K']
local notation "φ" => algebraMap (Polynomial k) K'

theorem prim (hp : Irreducible P) (hd : 0<P.natDegree) : P.IsPrimitive := by
  refine isPrimitive_iff_isUnit_of_C_dvd.mpr fun x hx => ?_
  obtain ⟨a,ha⟩ := hx
  rcases hp.isUnit_or_isUnit ha with h|h
  · simpa using h.map (evalRingHom (0:Polynomial k))
  have h₁ := natDegree_mul_le (p:=C x) (q:=a)
  rw [←ha,natDegree_C,natDegree_eq_zero_of_isUnit h] at h₁
  omega

variable [CharP K' 2130706433]
include K' in
theorem disc_ne (hg : Irreducible G) (hd : 0<G.natDegree) (hu : G.natDegree≤8) :
    res G G.natDegree≠0 := by
  have hi : Function.Injective φ := IsFractionRing.injective _ _
  have hm := ((prim hg hd).irreducible_iff_irreducible_map_fraction_map (K:=K')).mp hg
  have hc := Aster71.Pool.derivative_regular hm (by rw [natDegree_map_eq_of_injective hi];omega)
  intro he
  have hx := Aster71.Pool.resultant_long hm.ne_zero (natDegree_derivative_le _) hc
  rw [derivative_map,natDegree_map_eq_of_injective hi,resultant_map_map] at hx
  exact hx (by unfold res at he;rw [he,map_zero])

def tr (P : Biv k) (f : Polynomial k) : Polynomial k :=
  P.coeff (P.natDegree-1)+(P.natDegree:Polynomial k)*P.leadingCoeff*f

theorem tr_eq (hd : 0<P.natDegree) (f : Polynomial k) :
    (taylor f P).coeff (P.natDegree-1) = tr P f := by
  have hh : (hasseDeriv (P.natDegree-1) P).natDegree < 2 :=
    (natDegree_hasseDeriv_le ..).trans_lt (by omega)
  rw [taylor_coeff,eval_eq_sum_range' hh,Finset.sum_range_succ,Finset.sum_range_one]
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,pow_one,
    Nat.add_comm 1 (P.natDegree-1),Nat.sub_add_cancel hd,coeff_natDegree]
  unfold tr
  rw [←Nat.choose_symm (Nat.sub_le P.natDegree 1),Nat.sub_sub_self hd,Nat.choose_one_right]

theorem tr_deg (hp : P≠0) (hd : 0<P.natDegree) (f : Polynomial k) (hf : f.natDegree≤131071) :
    (tr P f).natDegree+131071*P.natDegree ≤ weight P + 131071 := by
  have ht : top P (weight P) := weight_le.mp le_rfl
  have h₁ := ht _ (show P.coeff P.natDegree ≠ 0 by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp)
  rw [coeff_natDegree] at h₁
  have h₂ : (P.coeff (P.natDegree-1)).natDegree+131071*(P.natDegree-1) ≤ weight P := by
    by_cases he : P.coeff (P.natDegree-1)=0
    · rw [he,natDegree_zero];omega
    exact ht _ he
  unfold tr
  refine le_trans (Nat.add_le_add_right (natDegree_add_le ..) _) ?_
  have h₃ := natDegree_mul_le (p:=(P.natDegree:Polynomial k)) (q:=P.leadingCoeff)
  rw [natDegree_natCast] at h₃
  have h₄ := natDegree_mul_le (p:=(P.natDegree:Polynomial k)*P.leadingCoeff) (q:=f)
  omega

theorem lead_deg (hp : P≠0) :
    P.leadingCoeff.natDegree+131071*P.natDegree ≤ weight P := by
  have ht : top P (weight P) := weight_le.mp le_rfl
  have h₁ := ht _ (show P.coeff P.natDegree ≠ 0 by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp)
  rwa [coeff_natDegree] at h₁

def stamp (α : k) (P : Biv k) := rootMultiplicity α P.leadingCoeff

variable {α β : k} {f : Polynomial k}
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
def Notes (pin msg : ι → k) (P : Biv k) : Prop :=
  ∃ f : Polynomial k, f.natDegree ≤ 131071 ∧ tr P f ≠ 0 ∧
    178324 ≤ (∑ i,if f.eval (pin i)=msg i then 1 else 0 : ℕ)

theorem total {f : Polynomial k} (hi : Function.Injective pin) (hn : f≠0) :
    (∑ i,rootMultiplicity (pin i) f) ≤ f.natDegree :=
  Aster71.Contact.roots_bound hi hn (fun i _ => pow_rootMultiplicity_dvd f (pin i))

theorem receipt (hd : 0<G.natDegree) (hn : tr G f≠0) {b : ℕ}
    (hl : b ≤ stamp α G+1)
    (hh : (Polynomial.X-C α)^b ∣ (taylor (C β) G).coeff (G.natDegree-1)) :
    b ≤ rootMultiplicity α (tr G f) + (if f.eval α=β then 0 else 1 : ℕ) := by
  rw [tr_eq hd] at hh
  let δ : ℕ := if f.eval α=β then 1 else 0
  have hev : (Polynomial.X-C α)^δ ∣ f-C β := by
    unfold δ
    split
    next h =>
      rw [pow_one,dvd_iff_isRoot]
      change eval α (f-C β)=0
      rw [eval_sub,eval_C,h,sub_self]
    rw [pow_zero];exact one_dvd _
  have hv : (Polynomial.X-C α)^(stamp α G+δ) ∣ tr G f - tr G (C β) := by
    rw [tr,tr,add_sub_add_left_eq_sub,←mul_sub,mul_assoc,pow_add]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_rootMultiplicity_dvd ..) hev) _
  have hs := dvd_add ((pow_dvd_pow _ (min_le_right b _)).trans hv)
    ((pow_dvd_pow _ (min_le_left b (stamp α G+δ))).trans hh)
  rw [sub_add_cancel] at hs
  have ht := (le_rootMultiplicity_iff hn).mpr hs
  unfold δ at ht
  split_ifs at ht ⊢ <;> omega

def toll (α β : k) (G : Biv k) (f : Polynomial k) :=
  rootMultiplicity α (tr G f) + (if f.eval α=β then 0 else 1 : ℕ)

theorem toll_sum (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hg : G≠0) (hd : 0<G.natDegree) (hf : f.natDegree≤131071) (hn : tr G f≠0)
    (hm : 178324 ≤ (∑ i,if f.eval (pin i)=msg i then 1 else 0 : ℕ)) :
    (∑ i,toll (pin i) (msg i) G f)+131071*G.natDegree ≤ weight G+214891 := by
  have h₀ : (∑ i,if f.eval (pin i)=msg i then 0 else 1 : ℕ) +
      (∑ i,if f.eval (pin i)=msg i then 1 else 0 : ℕ) = 262144 := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _i : ι,(1:ℕ) := by refine sum_congr rfl fun i _ => ?_;split <;> rfl
      _ = _ := by simp [hc]
  have he := total hi hn
  have hh := tr_deg hg hd f hf
  unfold toll
  rw [sum_add_distrib]
  omega


end Scalar7109.Discs
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {n b e z m v i h r d : ℕ}
variable {P Q G E : Biv k} {t : Polynomial k} {α β : k} {f : Polynomial k}
variable {ι : Type} [Fintype ι] {pin msg : ι → k}

/-- Minimum order after translating the second variable by the received value. -/
def level (α β : k) (v : ℕ) (P : Biv k) :=
  sInf {n : ℕ | ∃ i,(taylor (C β) P).coeff i ≠ 0 ∧
    n=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i}

theorem level_le (h : (taylor (C β) P).coeff i ≠ 0) (α : k) (v : ℕ) :
    level α β v P ≤ v*rootMultiplicity α ((taylor (C β) P).coeff i)+i :=
  Nat.sInf_le ⟨i,h,rfl⟩

theorem attained (hp : P ≠ 0) (α β : k) (v : ℕ) :
    ∃ i,(taylor (C β) P).coeff i ≠ 0 ∧
      level α β v P=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i := by
  have hi : (taylor (C β) P).coeff (taylor (C β) P).natDegree ≠ 0 := by
    rw [coeff_natDegree,leadingCoeff_taylor]
    exact leadingCoeff_ne_zero.mpr hp
  apply Nat.sInf_mem (s:={n : ℕ | ∃ i,(taylor (C β) P).coeff i ≠ 0 ∧
    n=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i})
  exact ⟨_,_,hi,rfl⟩

theorem level_mul (hp : P≠0) (hq : Q≠0) (α β : k) (v : ℕ) :
    level α β v (P*Q) ≤ level α β v P + level α β v Q := by
  obtain ⟨i,hi,he⟩ := attained hp α β v
  obtain ⟨j,hj,hf⟩ := attained hq α β v
  have hl : low (localGauge α v) 1 (taylor (C β) P*taylor (C β) Q)
      (level α β v (P*Q)) := by
    rw [←taylor_mul]
    intro b hb
    simp only [localGauge,one_mul]
    exact_mod_cast level_le hb α v
  have hx := split_low _ _ hl i j hi hj
  simp only [localGauge,one_mul] at hx
  omega

theorem level_cap (hp : Irreducible P) (hd : 0<P.natDegree) (α β : k) :
    level α β 2 P ≤ P.natDegree := by
  by_contra! h
  have hdv : C (Polynomial.X-C α) ∣ taylor (C β) P := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro i
    by_cases he : (taylor (C β) P).coeff i = 0
    · rw [he];exact dvd_zero _
    have hi : i ≤ P.natDegree := by
      rw [←natDegree_taylor P (C β)]
      exact le_of_not_gt (fun h => he (coeff_eq_zero_of_natDegree_lt h))
    have hx := level_le he α 2
    have he' := (le_rootMultiplicity_iff (a:=α) (n:=1) he).mp (by omega)
    rwa [pow_one] at he'
  obtain ⟨R,hR⟩ := hdv
  have hx : C (Polynomial.X-C α) ∣ P := by
    refine ⟨taylor (-C β) R,?_⟩
    have ht := congrArg (taylor (-C β)) hR
    rwa [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
  have hh := natDegree_eq_zero_of_isUnit ((isPrimitive_iff_isUnit_of_C_dvd.mp (prim hp hd)) _ hx)
  rw [natDegree_X_sub_C] at hh
  omega

theorem level_shape (hp : P≠0) (α β : k) :
    level α β 1 P ≤ level α β 2 P ∧ level α β 2 P ≤ 2*level α β 1 P := by
  obtain ⟨i,hi,he⟩ := attained hp α β 1
  obtain ⟨j,hj,hf⟩ := attained hp α β 2
  have := level_le hi α 2
  have := level_le hj α 1
  omega

theorem level_dvd (hh : h≤level α β 2 G) (hr : r≤level α β 1 G)
    (hi : b=0 ∨ 2*(b-1)+i<h ∨ b-1+i<r) :
    (Polynomial.X-C α)^b ∣ (taylor (C β) G).coeff i := by
  by_cases hx : (taylor (C β) G).coeff i=0
  · rw [hx]; exact dvd_zero _
  have := level_le hx α 2
  have := level_le hx α 1
  exact (le_rootMultiplicity_iff hx).mp (by omega)

theorem max_toll (hd : 0<G.natDegree) (hn : tr G f≠0)
    (hh : G.natDegree ≤ level α β 2 G) : 1 ≤ toll α β G f :=
  receipt hd hn (Nat.succ_pos _) (level_dvd hh le_rfl (by omega))

theorem level_row {w R S : List ℕ} (hh : h≤level α β 2 G) (hr : r≤level α β 1 G)
    (hd : G.natDegree=d) (hn : res G G.natDegree≠0)
    (hw : ∀ i : Fin (d+1), let b := w.getD i.val 0
          b=0 ∨ 2*(b-1)+i.val<h ∨ b-1+i.val<r)
    (hv : valid d b w R S) :
    b ≤ rootMultiplicity α (res G G.natDegree) := by
  apply (le_rootMultiplicity_iff hn).mpr
  rw [hd,←move hd (C β)]
  exact res_low (fun i hi => level_dvd hh hr (hw ⟨i,by omega⟩)) hv

/-- Each linear factor pays through its trace. Higher degree irreducible factors
also pay through the resultant with their derivative. -/
def effort (α β : k) (G : Biv k) := 81*level α β 2 G + 79*level α β 1 G

end Scalar7109.Discs
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {n b e z m v i h r d : ℕ}
variable {P Q G E : Biv k} {t : Polynomial k} {α β : k} {f : Polynomial k}
variable {ι : Type} [Fintype ι] {pin msg : ι → k}


theorem cost_1 (hg : Irreducible G) (hd : G.natDegree=1) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    1*effort α β G ≤ 0+160*toll α β G f+0*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  omega

theorem cost_2 (hg : Irreducible G) (hd : G.natDegree=2) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    1*effort α β G ≤ 160+2*toll α β G f+79*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h2 : 2 ≤ level α β 2 G
  · have xh : level α β 2 G = 2 := by omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 2 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,1,0]) (R:=[2,1,0]) (S:=[1,0,0]) h2 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r1 : 1 ≤ level α β 1 G
    · have hx : 1 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[1,1,0]) (R:=[1,0,0]) (S:=[0,0,0]) h2 r1 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

theorem cost_3 (hg : Irreducible G) (hd : G.natDegree=3) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    3*effort α β G ≤ 802+164*toll α β G f+79*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h3 : 3 ≤ level α β 2 G
  · have xh : level α β 2 G = 3 := by omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,0]) (R:=[4,3,2,1,0]) (S:=[2,1,0,1,0]) h3 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,1,1,0]) (R:=[2,1,1,0,0]) (S:=[1,0,0,0,0]) h3 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h2 : 2 ≤ level α β 2 G
  · have xh : level α β 2 G = 2 := by omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 2 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,1,0,0]) (R:=[2,1,0,0,0]) (S:=[1,0,0,0,0]) h2 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

theorem cost_4 (hg : Irreducible G) (hd : G.natDegree=4) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    1*effort α β G ≤ 320+52*toll α β G f+27*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h4 : 4 ≤ level α β 2 G
  · have xh : level α β 2 G = 4 := by omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 12 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,0]) (R:=[6,5,4,3,2,1,0]) (S:=[3,2,1,0,2,1,0]) h4 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 7 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,1,0]) (R:=[4,3,2,1,1,0,0]) (S:=[2,1,0,0,1,0,0]) h4 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,2,1,1,0]) (R:=[3,2,2,1,1,0,0]) (S:=[1,1,0,0,1,0,0]) h4 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h3 : 3 ≤ level α β 2 G
  · have xh : level α β 2 G = 3 := by omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,0,0]) (R:=[4,3,2,1,0,0,0]) (S:=[2,1,0,0,1,0,0]) h3 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,1,1,0,0]) (R:=[2,1,1,0,0,0,0]) (S:=[1,0,0,0,0,0,0]) h3 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

theorem cost_5 (hg : Irreducible G) (hd : G.natDegree=5) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    3*effort α β G ≤ 1130+6*toll α β G f+79*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h5 : 5 ≤ level α β 2 G
  · have xh : level α β 2 G = 5 := by omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 20 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,0]) (R:=[8,7,6,5,4,3,2,1,0]) (S:=[4,3,2,1,0,3,2,1,0]) h5 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 13 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,1,0]) (R:=[6,5,4,3,2,1,1,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h5 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 10 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,2,1,1,0]) (R:=[4,3,3,2,2,1,1,0,0]) (S:=[2,1,1,0,0,1,1,0,0]) h5 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h4 : 4 ≤ level α β 2 G
  · have xh : level α β 2 G = 4 := by omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 12 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,0,0]) (R:=[6,5,4,3,2,1,0,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h4 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 7 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,1,0,0]) (R:=[4,3,2,1,1,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h4 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,2,1,1,0,0]) (R:=[3,2,2,1,1,0,0,0,0]) (S:=[1,1,0,0,0,1,0,0,0]) h4 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h3 : 3 ≤ level α β 2 G
  · have xh : level α β 2 G = 3 := by omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,0,0,0]) (R:=[4,3,2,1,0,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h3 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,1,1,0,0,0]) (R:=[2,1,1,0,0,0,0,0,0]) (S:=[1,0,0,0,0,0,0,0,0]) h3 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

theorem cost_6 (hg : Irreducible G) (hd : G.natDegree=6) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    1*effort α β G ≤ 461+21*toll α β G f+20*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h6 : 6 ≤ level α β 2 G
  · have xh : level α β 2 G = 6 := by omega
    by_cases r6 : 6 ≤ level α β 1 G
    · have hx : 30 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[6,5,4,3,2,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0]) (S:=[5,4,3,2,1,0,4,3,2,1,0]) h6 r6 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 21 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,1,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h6 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 16 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,2,1,1,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0]) (S:=[3,2,1,1,0,0,2,1,1,0,0]) h6 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 15 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,3,2,2,1,1,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0]) (S:=[2,2,1,1,0,0,2,1,1,0,0]) h6 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h5 : 5 ≤ level α β 2 G
  · have xh : level α β 2 G = 5 := by omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 20 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h5 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 13 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,1,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h5 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 10 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,2,1,1,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,1,1,0,0,0,1,1,0,0,0]) h5 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h4 : 4 ≤ level α β 2 G
  · have xh : level α β 2 G = 4 := by omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 12 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h4 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 7 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,1,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h4 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,2,1,1,0,0,0]) (R:=[3,2,2,1,1,0,0,0,0,0,0]) (S:=[1,1,0,0,0,0,1,0,0,0,0]) h4 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h3 : 3 ≤ level α β 2 G
  · have xh : level α β 2 G = 3 := by omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,0,0,0,0]) (R:=[4,3,2,1,0,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h3 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

theorem cost_7 (hg : Irreducible G) (hd : G.natDegree=7) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    13*effort α β G ≤ 6722+0*toll α β G f+241*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h7 : 7 ≤ level α β 2 G
  · have xh : level α β 2 G = 7 := by omega
    by_cases r7 : 7 ≤ level α β 1 G
    · have hx : 42 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[7,6,5,4,3,2,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[6,5,4,3,2,1,0,5,4,3,2,1,0]) h7 r7 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r6 : 6 ≤ level α β 1 G
    · have hx : 31 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[6,5,4,3,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h7 r6 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 24 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,2,1,1,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,1,1,0,0,3,2,1,1,0,0]) h7 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 21 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,3,2,2,1,1,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,2,2,1,1,0,0,2,2,1,1,0,0]) h7 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h6 : 6 ≤ level α β 2 G
  · have xh : level α β 2 G = 6 := by omega
    by_cases r6 : 6 ≤ level α β 1 G
    · have hx : 30 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[6,5,4,3,2,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h6 r6 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 21 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,1,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h6 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 16 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,2,1,1,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 15 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,3,2,2,1,1,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h5 : 5 ≤ level α β 2 G
  · have xh : level α β 2 G = 5 := by omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 20 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h5 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 13 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,1,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h5 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 10 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,2,1,1,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,1,1,0,0,0,0]) h5 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h4 : 4 ≤ level α β 2 G
  · have xh : level α β 2 G = 4 := by omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 12 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,0,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h4 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 7 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,1,0,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,0,1,0,0,0,0,0]) h4 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

theorem cost_8 (hg : Irreducible G) (hd : G.natDegree=8) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    1*effort α β G ≤ 578+1*toll α β G f+16*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h8 : 8 ≤ level α β 2 G
  · have xh : level α β 2 G = 8 := by omega
    by_cases r8 : 8 ≤ level α β 1 G
    · have hx : 56 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[8,7,6,5,4,3,2,1,0]) (R:=[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[7,6,5,4,3,2,1,0,6,5,4,3,2,1,0]) h8 r8 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r7 : 7 ≤ level α β 1 G
    · have hx : 43 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[7,6,5,4,3,2,1,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h8 r7 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r6 : 6 ≤ level α β 1 G
    · have hx : 34 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[6,5,4,3,2,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[5,4,3,2,1,1,0,0,4,3,2,1,1,0,0]) h8 r6 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 29 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,3,2,2,1,1,0]) (R:=[8,7,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 28 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,4,3,3,2,2,1,1,0]) (R:=[7,6,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h7 : 7 ≤ level α β 2 G
  · have xh : level α β 2 G = 7 := by omega
    by_cases r7 : 7 ≤ level α β 1 G
    · have hx : 42 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[7,6,5,4,3,2,1,0,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h7 r7 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r6 : 6 ≤ level α β 1 G
    · have hx : 31 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[6,5,4,3,2,1,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h7 r6 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 24 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,2,1,1,0,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[4,3,2,1,1,0,0,0,3,2,1,1,0,0,0]) h7 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 21 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,3,2,2,1,1,0,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,2,1,1,0,0,0,2,2,1,1,0,0,0]) h7 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h6 : 6 ≤ level α β 2 G
  · have xh : level α β 2 G = 6 := by omega
    by_cases r6 : 6 ≤ level α β 1 G
    · have hx : 30 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[6,5,4,3,2,1,0,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h6 r6 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 21 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h6 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 16 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,2,1,1,0,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 15 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,3,2,2,1,1,0,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h5 : 5 ≤ level α β 2 G
  · have xh : level α β 2 G = 5 := by omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 20 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,0,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h5 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 13 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,1,0,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h5 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 10 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,2,1,1,0,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,0,1,1,0,0,0,0,0]) h5 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h4 : 4 ≤ level α β 2 G
  · have xh : level α β 2 G = 4 := by omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 12 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,0,0,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h4 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

end Scalar7109.Discs
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {n b e z m v i h r d : ℕ}
variable {P Q G E : Biv k} {t : Polynomial k} {α β : k} {f : Polynomial k}
variable {ι : Type} [Fintype ι] {pin msg : ι → k}

theorem constant_effort (hi : Function.Injective pin) (hp : P≠0) (hd : P.natDegree=0) :
    (∑ i,effort (pin i) (msg i) P) ≤ 2794449*P.natDegree + 241*weight P := by
  have hh (i : ι) : effort (pin i) (msg i) P ≤
      241*rootMultiplicity (pin i) P.leadingCoeff := by
    let T := taylor (C (msg i)) P
    have hc : T.coeff T.natDegree=P.leadingCoeff := by rw [coeff_natDegree]; exact leadingCoeff_taylor ..
    have ht : T.coeff T.natDegree≠0 := by rw [hc];exact leadingCoeff_ne_zero.mpr hp
    have h₁ := level_le ht (pin i) 1
    have h₂ := level_le ht (pin i) 2
    rw [hc] at h₁ h₂
    have he : T.natDegree=0 := (natDegree_taylor ..).trans hd
    unfold effort
    omega
  have hz := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [←mul_sum] at hz
  have := total hi (leadingCoeff_ne_zero.mpr hp)
  have := lead_deg hp
  omega

variable (K' : Type) [Field K'] [Algebra (Polynomial k) K'] [IsFractionRing (Polynomial k) K']
  [CharP K' 2130706433]

include K' in
theorem irreducible_effort (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hg : Irreducible G) (hu : G.natDegree≤8)
    (hn : ∀ F : Biv k,F≠0 → 0<F.natDegree → F.natDegree≤8 → Notes pin msg F) :
    (∑ i,effort (pin i) (msg i) G) ≤ 2794449*G.natDegree + 241*weight G := by
  by_cases hz : G.natDegree=0
  · exact constant_effort hi hg.ne_zero hz
  have hd : 0<G.natDegree := by omega
  have hv := disc_ne K' hg hd hu
  obtain ⟨f,hf,ht,hm⟩ := hn G hg.ne_zero hd hu
  have h₁ := toll_sum hi hc hg.ne_zero hd hf ht hm
  have h₂ := (total hi hv).trans (res_high (weight_le.mp le_rfl : top G (weight G)) hd hu
    (degree_le hg.ne_zero))
  have h₃ := degree_le hg.ne_zero
  have cases : G.natDegree=1 ∨ G.natDegree=2 ∨ G.natDegree=3 ∨ G.natDegree=4 ∨
      G.natDegree=5 ∨ G.natDegree=6 ∨ G.natDegree=7 ∨ G.natDegree=8 := by omega
  rcases cases with h|h|h|h|h|h|h|h
  · have he := sum_le_sum (s:=univ) fun i _ => cost_1 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_2 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_3 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_4 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_5 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_6 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_7 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_8 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega

include K' in
theorem effort_bound (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : P≠0) (hu : P.natDegree≤8)
    (hn : ∀ F : Biv k,F≠0 → 0<F.natDegree → F.natDegree≤8 → Notes pin msg F) :
    (∑ i,effort (pin i) (msg i) P) ≤ 2794449*P.natDegree + 241*weight P := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu' => exact constant_effort hi hp (natDegree_eq_zero_of_isUnit hu')
  | mul P G hP hG ih =>
    rw [natDegree_mul hG.ne_zero hP] at hu ⊢
    have h₁ := irreducible_effort K' hi hc hG (by omega) hn
    have h₂ := ih hP (by omega)
    have h₃ := weight_mul hG.ne_zero hP
    have h₄ : (∑ i,effort (pin i) (msg i) (G*P)) ≤
        (∑ i,effort (pin i) (msg i) G)+(∑ i,effort (pin i) (msg i) P) := by
      rw [←sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := level_mul hG.ne_zero hP (pin i) (msg i) 1
      have := level_mul hG.ne_zero hP (pin i) (msg i) 2
      unfold effort
      omega
    omega

end Scalar7109.Discs
end
