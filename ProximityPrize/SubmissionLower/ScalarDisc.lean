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

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} {w v : List ℕ}
structure Landscape (pin msg : ι → k) (μ : ι → ℕ) (w v : List ℕ) (P : Biv k) : Prop where
  seven : ∀ i,7 ≤ μ i → lower (Aster71.Contact.localX (pin i)) (taylor (C (msg i)) P) P.natDegree w
  eight : ∀ i,8 ≤ μ i → lower (Aster71.Contact.localX (pin i)) (taylor (C (msg i)) P) P.natDegree v

theorem cap {r c R C' : List ℕ} {d : ℕ} (hp : top P z) (hdeg : P.natDegree=b)
    (hb : 0<b) (hu : b≤8) (hz : 131071*b ≤ z) (hi : Function.Injective pin)
    (hc : Fintype.card ι=262144) (ha : Landscape pin msg μ w v P)
    (h : valid b e w r c) (h' : valid b d v R C') (hed : e ≤ d)
    (hn : res P b ≠ 0) :
    262144*d ≤ fee b z + (∑ i,(8-μ i))*(d-e)+(∑ i,if μ i < 7 then 1 else 0 : ℕ)*e := by
  let a := fun i => if 8 ≤ μ i then d else if 7 ≤ μ i then e else 0
  have hv (i : ι) : (Aster71.Contact.localX (pin i))^(a i) ∣ res P b := by
    rw [←move hdeg (C (msg i))]
    unfold a
    split
    next h8 =>
      have hh := ha.eight i h8
      rw [hdeg] at hh
      exact res_low hh h'
    split
    next h7 =>
      have hh := ha.seven i h7
      rw [hdeg] at hh
      exact res_low hh h
    rw [pow_zero]
    exact one_dvd _
  have hx := (Aster71.Contact.roots_bound (J:=univ) (μ:=a) hi hn (fun i _ => hv i)).trans (res_high hp hb hu hz)
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right hx _) _)
  rw [sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
  refine sum_le_sum fun i _ => ?_
  have hh : μ i < 8 → d-e ≤ (8-μ i)*(d-e) := fun h0 => Nat.le_mul_of_pos_left _ (by omega)
  unfold a
  split_ifs <;> simp only [one_mul,zero_mul] <;> first | omega | exact le_trans (by omega : d ≤ d-e+e) (by gcongr <;> omega)

theorem blocked101 (hp : top P (1048568+m))
    (hu : P.natDegree≤8) (hb : 0<P.natDegree) (hi : Function.Injective pin)
    (hc : Fintype.card ι=262144) (ha : Landscape pin msg μ [5,4,3,2,2,1,1,0,0] [6,5,4,3,2,2,1,1,0] P)
    (hm : m≤78629) (hq : (∑ i,(8-μ i)) < 118100-3*m/2)
    (hr : (∑ i,if μ i<7 then 1 else 0 : ℕ)<16325) : res P P.natDegree = 0 := by
  by_contra hn
  generalize hdeg : P.natDegree=b at hu hb hn
  interval_cases b
  · have h := cap (r:=[4]) (c:=[0]) (R:=[5]) (C':=[0]) (e:=4) (d:=5)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[5,4,3]) (c:=[1,0,0]) (R:=[6,5,4]) (C':=[1,0,0]) (e:=11) (d:=14)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[6,5,4,3,2]) (c:=[2,1,0,1,0]) (R:=[7,6,5,4,3]) (C':=[2,1,0,1,0]) (e:=16) (d:=21)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[6,5,4,3,2,2,2]) (c:=[2,1,0,0,1,0,0]) (R:=[8,7,6,5,4,3,2]) (C':=[3,2,1,0,2,1,0]) (e:=20) (d:=26)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[7,6,5,4,3,2,2,1,1]) (c:=[3,2,1,0,0,2,1,0,0]) (R:=[8,7,6,5,4,3,2,2,2]) (C':=[3,2,1,0,0,2,1,0,0]) (e:=22) (d:=30)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[7,6,5,4,3,2,2,1,1,1,1]) (c:=[3,2,1,0,0,0,2,1,0,0,0]) (R:=[9,8,7,6,5,4,3,2,2,1,1]) (C':=[4,3,2,1,0,0,3,2,1,0,0]) (e:=24) (d:=32)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[8,7,6,5,4,3,3,2,2,1,1,0,0]) (c:=[4,3,2,1,1,0,0,3,2,1,1,0,0]) (R:=[9,8,7,6,5,4,3,2,2,1,1,1,1]) (C':=[4,3,2,1,0,0,0,3,2,1,0,0,0]) (e:=24) (d:=34)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[8,7,6,5,4,3,3,2,2,1,1,0,0,0,0]) (c:=[4,3,2,1,1,0,0,0,3,2,1,1,0,0,0]) (R:=[10,9,8,7,6,5,4,3,3,2,2,1,1,0,0]) (C':=[5,4,3,2,1,1,0,0,4,3,2,1,1,0,0]) (e:=24) (d:=34)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
theorem blocked210 (hp : top P (917497+m))
    (hu : P.natDegree≤5) (hb : 0<P.natDegree) (hi : Function.Injective pin)
    (hc : Fintype.card ι=262144) (ha : Landscape pin msg μ [4,3,3,2,1,1] [5,4,3,3,2,1] P)
    (hm : m≤78629) (hq : (∑ i,(8-μ i)) < 118100-3*m/2)
    (hr : (∑ i,if μ i<7 then 1 else 0 : ℕ)<16325) : res P P.natDegree = 0 := by
  by_contra hn
  generalize hdeg : P.natDegree=b at hu hb hn
  interval_cases b
  · have h := cap (r:=[3]) (c:=[0]) (R:=[4]) (C':=[0]) (e:=3) (d:=4)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[3,3,3]) (c:=[0,0,0]) (R:=[5,4,3]) (C':=[1,0,0]) (e:=9) (d:=11)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[4,3,3,2,2]) (c:=[1,0,0,0,0]) (R:=[5,4,3,3,3]) (C':=[1,0,0,0,0]) (e:=13) (d:=17)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[5,4,3,3,2,1,1]) (c:=[2,1,0,0,1,0,0]) (R:=[6,5,4,3,3,2,2]) (C':=[2,1,0,0,1,0,0]) (e:=15) (d:=21)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[5,4,3,3,2,1,1,1,1]) (c:=[2,1,0,0,0,1,0,0,0]) (R:=[7,6,5,4,3,3,2,1,1]) (C':=[3,2,1,0,0,2,1,0,0]) (e:=17) (d:=23)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
theorem blocked400 (hp : top P (786426+m))
    (hu : P.natDegree≤4) (hb : 0<P.natDegree) (hi : Function.Injective pin)
    (hc : Fintype.card ι=262144) (ha : Landscape pin msg μ [4,3,2,2,1] [4,4,3,2,2] P)
    (hm : m≤78629) (hq : (∑ i,(8-μ i)) < 118100-3*m/2)
    (hr : (∑ i,if μ i<7 then 1 else 0 : ℕ)<16325) : res P P.natDegree = 0 := by
  by_contra hn
  generalize hdeg : P.natDegree=b at hu hb hn
  interval_cases b
  · have h := cap (r:=[3]) (c:=[0]) (R:=[4]) (C':=[0]) (e:=3) (d:=4)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[4,3,2]) (c:=[1,0,0]) (R:=[4,3,3]) (C':=[0,0,0]) (e:=8) (d:=10)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[4,3,2,2,2]) (c:=[1,0,0,0,0]) (R:=[4,4,3,2,2]) (C':=[1,0,0,0,0]) (e:=12) (d:=14)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega
  · have h := cap (r:=[5,4,3,2,2,1,1]) (c:=[2,1,0,0,1,0,0]) (R:=[4,4,3,2,2,2,2]) (C':=[1,0,0,0,0,0,0]) (e:=14) (d:=18)
      hp hdeg (by decide) (by decide) (by omega) hi hc ha
      (by decide +kernel) (by decide +kernel) (by decide) hn
    unfold fee at h
    norm_num at h hr
    omega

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

theorem find_bad (P Q : Biv k) (hp : P≠0) (h : ¬ IsCoprime (P.map φ) (Q.map φ)) :
    ∃ G : Biv k,Irreducible G ∧ 0<G.natDegree ∧ G ∣ P ∧ ¬IsCoprime (G.map φ) (Q.map φ) := by
  have unit_case {x : Polynomial K'} (hu : IsUnit x) : IsCoprime x (Q.map φ) := by
    obtain ⟨a,ha⟩ := hu.exists_left_inv
    exact ⟨a,0,by rw [ha,zero_mul,add_zero]⟩
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu => exact (h (unit_case (hu.map (mapRingHom φ)))).elim
  | mul a i ha hi ih =>
    rw [Polynomial.map_mul] at h
    by_cases hc : IsCoprime (i.map φ) (Q.map φ)
    · obtain ⟨G,hg,hd,hv,hh⟩ := ih ha (fun hh => h (hc.mul_left hh))
      exact ⟨G,hg,hd,dvd_mul_of_dvd_right hv _,hh⟩
    refine ⟨i,hi,?_,dvd_mul_right ..,hc⟩
    by_contra! hz
    obtain ⟨x,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    apply hc
    rw [map_C]
    have hx : x ≠ 0 := C_ne_zero.mp hi.ne_zero
    exact unit_case ((isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr hx)).map C)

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
theorem square (hp : P ≠ 0) (hr : P.natDegree≤8) (h : res P P.natDegree=0) :
    ∃ G E : Biv k, G≠0 ∧ E≠0 ∧ 0<G.natDegree ∧ res G G.natDegree≠0 ∧ P=G*G*E := by
  have hi : Function.Injective φ := IsFractionRing.injective _ _
  have hn : ¬ IsCoprime (P.map φ) ((derivative P).map φ) := by
    intro hn
    have hh := Aster71.Pool.resultant_long (show P.map φ ≠ 0 by intro hh;apply hp; exact Polynomial.map_injective φ hi (by rw [hh,Polynomial.map_zero]))
      ((natDegree_map_le ..).trans (natDegree_derivative_le P)) hn
    rw [natDegree_map_eq_of_injective hi,resultant_map_map] at hh
    exact hh (by unfold res at h; rw [h,map_zero])
  obtain ⟨G,hG,hd,hv,hh⟩ := find_bad K' P _ hp hn
  have hdeg : G.natDegree≤8 := (natDegree_le_of_dvd hv hp).trans hr
  have hm := ((prim hG hd).irreducible_iff_irreducible_map_fraction_map (K:=K')).mp hG
  have hc := Aster71.Pool.derivative_regular hm (by rw [natDegree_map_eq_of_injective hi];omega)
  have hn' : res G G.natDegree≠0 := by
    intro he
    have hx := Aster71.Pool.resultant_long hm.ne_zero (natDegree_derivative_le _) hc
    rw [derivative_map,natDegree_map_eq_of_injective hi,resultant_map_map] at hx
    exact hx (by unfold res at he;rw [he,map_zero])
  have hv' : G.map φ ∣ (derivative P).map φ :=
    (hm.isCoprime_or_dvd _).resolve_left hh
  obtain ⟨Q,hQ⟩ := hv
  rw [hQ,derivative_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    ←derivative_map] at hv'
  have hv'' : G.map φ ∣ derivative (G.map φ)*Q.map φ :=
    (dvd_add_left (dvd_mul_right ..)).mp hv'
  have hv₀ : G ∣ Q := (prim hG hd).dvd_of_fraction_map_dvd_fraction_map
    ((hm.prime.dvd_or_dvd hv'').resolve_left (hm.coprime_iff_not_dvd.mp hc))
  obtain ⟨E,rfl⟩ := hv₀
  rw [←mul_assoc] at hQ
  exact ⟨G,E,hG.ne_zero,right_ne_zero_of_mul (hQ ▸ hp : G*G*E≠0),hd,hn',hQ⟩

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

def point (α β : k) (P : Biv k) (f : Polynomial k) :=
  stamp α P + (if f.eval α=β then 1 else 0 : ℕ) - rootMultiplicity α (tr P f)

def debit (j : ℕ) := 2*j-1

variable {α β : k} {f : Polynomial k}
theorem point_bound (hp : P≠0) (hd : 0<P.natDegree) (hn : tr P f ≠ 0) (α β : k) :
    ∃ i,(taylor (C β) P).coeff i≠0 ∧
      2*rootMultiplicity α ((taylor (C β) P).coeff i)+i+debit (point α β P f) ≤
        P.natDegree + 2*stamp α P := by
  by_cases hz : point α β P f=0
  · refine ⟨(taylor (C β) P).natDegree,?_,?_⟩
    · rw [coeff_natDegree,leadingCoeff_taylor];exact leadingCoeff_ne_zero.mpr hp
    rw [coeff_natDegree,leadingCoeff_taylor,natDegree_taylor,hz]
    unfold debit stamp
    omega
  have hev : (Polynomial.X-C α)^(if f.eval α=β then 1 else 0 : ℕ) ∣ f-C β := by
    split
    next h =>
      rw [pow_one,dvd_iff_isRoot]
      change eval α (f-C β)=0
      rw [eval_sub,eval_C,h,sub_self]
    rw [pow_zero];exact one_dvd _
  let j := rootMultiplicity α (tr P f)
  have hdv : (Polynomial.X-C α)^(j+1) ∣ tr P f - tr P (C β) := by
    rw [tr,tr,add_sub_add_left_eq_sub,←mul_sub,mul_assoc]
    apply dvd_mul_of_dvd_right
    have he : j+1 ≤ stamp α P + (if f.eval α=β then 1 else 0 : ℕ) := by
      unfold point at hz;unfold j;omega
    apply (pow_dvd_pow _ he).trans
    rw [pow_add]
    exact mul_dvd_mul (pow_rootMultiplicity_dvd ..) hev
  have hndv : ¬(Polynomial.X-C α)^(j+1) ∣ tr P (C β) := by
    intro h
    have hh := dvd_add hdv h
    rw [sub_add_cancel] at hh
    have := (le_rootMultiplicity_iff hn).mpr hh
    exact (Nat.lt_irrefl _ this)
  have hn' : tr P (C β)≠0 := fun he => hndv (he.symm ▸ dvd_zero _)
  have hh : rootMultiplicity α (tr P (C β)) ≤ j :=
    Nat.le_of_not_gt (fun h => hndv ((le_rootMultiplicity_iff hn').mp h))
  refine ⟨P.natDegree-1,by rwa [tr_eq hd],?_⟩
  rw [tr_eq hd]
  unfold point at hz ⊢
  unfold debit
  unfold j at hh
  split_ifs at hz ⊢ <;> omega

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
def Notes (pin msg : ι → k) (P : Biv k) : Prop :=
  ∃ f : Polynomial k, f.natDegree ≤ 131071 ∧ tr P f ≠ 0 ∧
    178334 ≤ (∑ i,if f.eval (pin i)=msg i then 1 else 0 : ℕ)

theorem total {f : Polynomial k} (hi : Function.Injective pin) (hn : f≠0) :
    (∑ i,rootMultiplicity (pin i) f) ≤ f.natDegree :=
  Aster71.Contact.roots_bound hi hn (fun i _ => pow_rootMultiplicity_dvd f (pin i))

theorem point_sum (hi : Function.Injective pin) (hp : P≠0) (hd : 0<P.natDegree)
    (hf : f.natDegree≤131071) (hn : tr P f≠0)
    (hc : 178334 ≤ (∑ i,if f.eval (pin i)=msg i then 1 else 0 : ℕ)) :
    (∑ i,stamp (pin i) P) + 47263 + 131071*P.natDegree ≤
      (∑ i,point (pin i) (msg i) P f)+weight P := by
  have he := total hi hn
  have hh := tr_deg hp hd f hf
  have hu : (∑ i,stamp (pin i) P) + (∑ i,if f.eval (pin i)=msg i then 1 else 0 : ℕ) ≤
      (∑ i,point (pin i) (msg i) P f) + ∑ i,rootMultiplicity (pin i) (tr P f) := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold point;omega
  omega

variable {a d j : ℕ}
def press (α β : k) (P : Biv k) (a j : ℕ) :=
  ∀ i,(taylor (C β) P).coeff i ≠ 0 →
    a ≤ 2*rootMultiplicity α ((taylor (C β) P).coeff i)+i+(8-j)

def dense (α β : k) (P : Biv k) (j : ℕ) :=
  ∀ i,(taylor (C β) P).coeff i ≠ 0 →
    6 ≤ rootMultiplicity α ((taylor (C β) P).coeff i)+i+(8-j)

theorem twice {v : ℕ}
    (h : ∀ i,P.coeff i ≠ 0 → a ≤ v*rootMultiplicity α (P.coeff i)+i+(8-j))
    (he : P=G*G*E)
    {i l : ℕ} (hi : G.coeff i≠0) (hl : E.coeff l≠0) :
    a ≤ 2*(v*rootMultiplicity α (G.coeff i)+i) + (v*rootMultiplicity α (E.coeff l)+l)+(8-j) := by
  have hh : low (localGauge α v) 1 (G*G*E) (↑a-((8-j:ℕ):ℤ)) := by
    rw [←he]
    intro r hr
    simp only [localGauge,one_mul]
    have := h r hr
    omega
  have hG : low (localGauge α v) 1 (G*G)
      (↑a-((8-j:ℕ):ℤ)-((localGauge α v).val (E.coeff l)+1*(l:ℤ))) :=
    fun r hr => sub_le_iff_le_add.mpr (split_low _ _ hh r l hr hl)
  have hx := split_low _ _ hG i i hi hi
  simp only [localGauge,one_mul] at hx
  omega

theorem twice_shift (he : P=G*G*E) (β : k) :
    taylor (C β) P=taylor (C β) G*taylor (C β) G*taylor (C β) E := by
  rw [he,taylor_mul,taylor_mul]

theorem double_bound {g : Polynomial k} (hg : G≠0) (hd : 0<G.natDegree) (hn : tr G f≠0)
    (he : E≠0) (hr : 0<E.natDegree) (hn' : tr E g≠0) (hx : P=G*G*E)
    (hh : press α β P a j) :
    a + 2*debit (point α β G f) + debit (point α β E g) ≤
      P.natDegree + 2*(2*stamp α G+stamp α E)+(8-j) := by
  obtain ⟨i,hi,hu⟩ := point_bound hg hd hn α β
  obtain ⟨l,hl,hv⟩ := point_bound he hr hn' α β
  have h := twice (v:=2) hh (twice_shift hx β) hi hl
  rw [hx,natDegree_mul (mul_ne_zero hg hg) he,natDegree_mul hg hg]
  omega

theorem stamp_sum (hi : Function.Injective pin) (hp : P≠0) :
    (∑ i,stamp (pin i) P) + 131071*P.natDegree ≤ weight P :=
  (Nat.add_le_add_right (total hi (leadingCoeff_ne_zero.mpr hp)) _).trans (lead_deg hp)

theorem parity (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : P≠0) (ht : top P (131071*a+m)) (hd : P.natDegree≤a)
    (h : ∀ i,press (pin i) (msg i) P a (μ i))
    (hq : (∑ i,(8-μ i)) < 118100-3*m/2) :
    ∃ q,a=P.natDegree+2*q := by
  by_contra! hn
  have hs : (∑ _i : ι,(a+1)) ≤ ∑ i,(P.natDegree + 2*stamp (pin i) P + 2*(8-μ i)) := by
    refine sum_le_sum fun i _ => ?_
    have hl : (taylor (C (msg i)) P).coeff (taylor (C (msg i)) P).natDegree≠0 := by
      rw [coeff_natDegree,leadingCoeff_taylor];exact leadingCoeff_ne_zero.mpr hp
    have he := h i _ hl
    rw [coeff_natDegree,leadingCoeff_taylor,natDegree_taylor] at he
    specialize hn ((a-P.natDegree)/2)
    unfold stamp
    omega
  rw [sum_const,card_univ,hc,smul_eq_mul,sum_add_distrib,sum_add_distrib,
    sum_const,card_univ,hc,smul_eq_mul,←mul_sum,←mul_sum] at hs
  have h₀ := stamp_sum hi hp
  have h₁ := weight_le.mpr ht
  omega

theorem no_mixed (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hg : G≠0) (hd : 0<G.natDegree) (hG : Notes pin msg G)
    (he : E≠0) (hr : 0<E.natDegree) (hE : Notes pin msg E)
    (hx : P=G*G*E) (ht : top P (131071*a+m)) (hb : P.natDegree≤a)
    (h : ∀ i,press (pin i) (msg i) P a (μ i))
    (hq : (∑ i,(8-μ i)) < 118100-3*m/2) : False := by
  obtain ⟨f,hf,hn,hc₁⟩ := hG
  obtain ⟨g,hh,hn',hc₂⟩ := hE
  have hp : P≠0 := hx.symm ▸ mul_ne_zero (mul_ne_zero hg hg) he
  obtain ⟨q,hq₀⟩ := parity hi hc hp ht hb h hq
  have sx := point_sum hi hg hd hf hn hc₁
  have sy := point_sum hi he hr hh hn' hc₂
  have hx₁ := stamp_sum hi hg
  have hx₂ := stamp_sum hi he
  have hm : G.natDegree+G.natDegree+E.natDegree=P.natDegree := by
    rw [hx,natDegree_mul (mul_ne_zero hg hg) he,natDegree_mul hg hg]
  have hw := weight_mul hg hg
  have hw' := weight_mul (mul_ne_zero hg hg) he
  rw [←hx] at hw'
  have ht' := weight_le.mpr ht
  let U i := point (pin i) (msg i) G f
  let V i := point (pin i) (msg i) E g
  let M i := 2*stamp (pin i) G + stamp (pin i) E
  have key (i : ι) :
      2*q+2*U i+V i ≤ 2*M i+(8-μ i) ∧
      q+U i+V i ≤ M i+(8-μ i) := by
    have hi' := double_bound hg hd hn he hr hn' hx (h i)
    unfold debit at hi'
    unfold U V M
    omega
  have h₁ := sum_le_sum (s:=univ) (fun i _ => (key i).1)
  have h₂ := sum_le_sum (s:=univ) (fun i _ => (key i).2)
  unfold U V M at h₁ h₂
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at h₁ h₂
  omega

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
    (hm : 178334 ≤ (∑ i,if f.eval (pin i)=msg i then 1 else 0 : ℕ)) :
    (∑ i,toll (pin i) (msg i) G f)+131071*G.natDegree ≤ weight G+214881 := by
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

variable {S : Polynomial k}
def bounds (α β : k) (G : Biv k) (l q : ℕ) :=
  ∀ i,(taylor (C β) G).coeff i≠0 →
    (8 ≤ 4*rootMultiplicity α ((taylor (C β) G).coeff i)+2*i+2*l+q ∧
    6 ≤ 2*rootMultiplicity α ((taylor (C β) G).coeff i)+2*i+l+q)

theorem get_bounds (h : press α β P 8 j) (h' : dense α β P j)
    (he : P=G*G*C S) (hs : S≠0) :
    bounds α β G (rootMultiplicity α S) (8-j) := by
  have hh := twice_shift he β
  rw [taylor_C] at hh
  intro i hi
  have hc : (C S).coeff 0≠0 := by rwa [coeff_C_zero]
  have h₀ := twice (v:=2) h hh hi hc
  have h₁ := twice (v:=1) (a:=6) (j:=j) (α:=α) (P:=taylor (C β) P)
    (by simpa only [one_mul] using (show ∀ i,(taylor (C β) P).coeff i≠0 → _ from h')) hh hi hc
  rw [coeff_C_zero] at h₀ h₁
  omega

theorem local_coeff {l q i : ℕ} (h : bounds α β G l q)
    (h₁ : l≤n) (h₂ : q≤e)
    (hr : b=0 ∨ 4*(b-1)+2*i+2*n+e<8 ∨ 2*(b-1)+2*i+n+e<6) :
    (Polynomial.X-C α)^b ∣ (taylor (C β) G).coeff i := by
  by_cases hz : (taylor (C β) G).coeff i=0
  · rw [hz];exact dvd_zero _
  obtain ⟨h₃,h₄⟩ := h i hz
  exact (le_rootMultiplicity_iff hz).mp (by omega)

theorem some_row {l q : ℕ} {w r c : List ℕ} (h : bounds α β G l q)
    (hd : G.natDegree=d) (hn : res G G.natDegree≠0) (h₁ : l≤n) (h₂ : q≤e)
    (hr : ∀ i : Fin (d+1), let b := w.getD i.val 0
          b=0 ∨ 4*(b-1)+2*i.val+2*n+e<8 ∨ 2*(b-1)+2*i.val+n+e<6)
    (hv : valid d b w r c) :
    b ≤ rootMultiplicity α (res G G.natDegree) := by
  apply (le_rootMultiplicity_iff hn).mpr
  rw [hd,←move hd (C β)]
  exact res_low (fun i hi => local_coeff h h₁ h₂ (hr ⟨i,by omega⟩)) hv

theorem one_cost (hg : G≠0) (hn : tr G f≠0) (hd : G.natDegree=1)
    {l q : ℕ} (h : bounds α β G l q) : 6 ≤ l+q+2*toll α β G f := by
  let b := (7-(l+q))/2
  have he : b ≤ stamp α G + 1 := by
    have hh := h (taylor (C β) G).natDegree (by rw [coeff_natDegree,leadingCoeff_taylor];exact leadingCoeff_ne_zero.mpr hg)
    rw [coeff_natDegree,leadingCoeff_taylor,natDegree_taylor,hd] at hh
    unfold b stamp;omega
  have hh : b ≤ toll α β G f :=
    receipt (by omega) hn he (local_coeff h le_rfl le_rfl (by unfold b;omega))
  unfold b at hh
  omega
theorem cost2 (hg : G≠0) (hn : tr G f≠0) (hd : G.natDegree=2)
    (hz : res G G.natDegree≠0) {l q : ℕ} (h : bounds α β G l q) :
    10 ≤ 3*l+2*q+2*rootMultiplicity α (res G G.natDegree) := by
  by_cases case0_0 : l≤0 ∧ q≤0
  · have hs : 5 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[3,2,1]) (r:=[3,2,1]) (c:=[1,0,0]) h hd hz case0_0.1 case0_0.2 (by decide +kernel) (by decide +kernel)
    omega
  by_cases case1_0 : l≤1 ∧ q≤0
  · have hs : 5 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[3,2,1]) (r:=[3,2,1]) (c:=[1,0,0]) h hd hz case1_0.1 case1_0.2 (by decide +kernel) (by decide +kernel)
    omega
  by_cases case2_0 : l≤2 ∧ q≤0
  · have hs : 2 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[2,1,0]) (r:=[2,1,0]) (c:=[1,0,0]) h hd hz case2_0.1 case2_0.2 (by decide +kernel) (by decide +kernel)
    omega
  by_cases case3_0 : l≤3 ∧ q≤0
  · have hs : 2 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[2,1,0]) (r:=[2,1,0]) (c:=[1,0,0]) h hd hz case3_0.1 case3_0.2 (by decide +kernel) (by decide +kernel)
    omega
  by_cases case0_1 : l≤0 ∧ q≤1
  · have hs : 5 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[3,2,1]) (r:=[3,2,1]) (c:=[1,0,0]) h hd hz case0_1.1 case0_1.2 (by decide +kernel) (by decide +kernel)
    omega
  by_cases case1_1 : l≤1 ∧ q≤1
  · have hs : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[2,1,1]) (r:=[1,1,1]) (c:=[0,0,0]) h hd hz case1_1.1 case1_1.2 (by decide +kernel) (by decide +kernel)
    omega
  by_cases case2_1 : l≤2 ∧ q≤1
  · have hs : 2 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[2,1,0]) (r:=[2,1,0]) (c:=[1,0,0]) h hd hz case2_1.1 case2_1.2 (by decide +kernel) (by decide +kernel)
    omega
  by_cases case0_2 : l≤0 ∧ q≤2
  · have hs : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[2,1,1]) (r:=[1,1,1]) (c:=[0,0,0]) h hd hz case0_2.1 case0_2.2 (by decide +kernel) (by decide +kernel)
    omega
  by_cases case1_2 : l≤1 ∧ q≤2
  · have hs : 2 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[2,1,0]) (r:=[2,1,0]) (c:=[1,0,0]) h hd hz case1_2.1 case1_2.2 (by decide +kernel) (by decide +kernel)
    omega
  by_cases case0_3 : l≤0 ∧ q≤3
  · have hs : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[2,1,1]) (r:=[1,1,1]) (c:=[0,0,0]) h hd hz case0_3.1 case0_3.2 (by decide +kernel) (by decide +kernel)
    omega
  by_cases case1_3 : l≤1 ∧ q≤3
  · have hs : 1 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[1,1,0]) (r:=[1,0,0]) (c:=[0,0,0]) h hd hz case1_3.1 case1_3.2 (by decide +kernel) (by decide +kernel)
    omega
  by_cases case0_4 : l≤0 ∧ q≤4
  · have hs : 1 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[1,1,0]) (r:=[1,0,0]) (c:=[0,0,0]) h hd hz case0_4.1 case0_4.2 (by decide +kernel) (by decide +kernel)
    omega
  omega

theorem cost3 (hg : G≠0) (hn : tr G f≠0) (hd : G.natDegree=3)
    (hz : res G G.natDegree≠0) {l q : ℕ} (h : bounds α β G l q) :
    10 ≤ 4*l+3*q+(if 1<q then 1 else 0)+rootMultiplicity α (res G G.natDegree)+3*stamp α G := by
  by_cases case0_0 : l≤0 ∧ q≤0
  · have hs : 7 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[3,2,1,1]) (r:=[3,2,1,1,1]) (c:=[1,0,0,0,0]) h hd hz case0_0.1 case0_0.2 (by decide +kernel) (by decide +kernel)
    have ht : 1 ≤ stamp α G := by
      have he := h (taylor (C β) G).natDegree (by rw [coeff_natDegree,leadingCoeff_taylor];exact leadingCoeff_ne_zero.mpr hg)
      rw [coeff_natDegree,leadingCoeff_taylor,natDegree_taylor,hd] at he
      unfold stamp;omega
    split <;> omega
  by_cases case1_0 : l≤1 ∧ q≤0
  · have hs : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[3,2,1,0]) (r:=[4,3,2,1,0]) (c:=[2,1,0,1,0]) h hd hz case1_0.1 case1_0.2 (by decide +kernel) (by decide +kernel)
    split <;> omega
  by_cases case2_0 : l≤2 ∧ q≤0
  · have hs : 2 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[2,1,0,0]) (r:=[2,1,0,0,0]) (c:=[1,0,0,0,0]) h hd hz case2_0.1 case2_0.2 (by decide +kernel) (by decide +kernel)
    split <;> omega
  by_cases case0_1 : l≤0 ∧ q≤1
  · have hs : 7 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[3,2,1,1]) (r:=[3,2,1,1,1]) (c:=[1,0,0,0,0]) h hd hz case0_1.1 case0_1.2 (by decide +kernel) (by decide +kernel)
    have ht : 1 ≤ stamp α G := by
      have he := h (taylor (C β) G).natDegree (by rw [coeff_natDegree,leadingCoeff_taylor];exact leadingCoeff_ne_zero.mpr hg)
      rw [coeff_natDegree,leadingCoeff_taylor,natDegree_taylor,hd] at he
      unfold stamp;omega
    split <;> omega
  by_cases case1_1 : l≤1 ∧ q≤1
  · have hs : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[2,1,1,0]) (r:=[2,1,1,0,0]) (c:=[1,0,0,0,0]) h hd hz case1_1.1 case1_1.2 (by decide +kernel) (by decide +kernel)
    split <;> omega
  by_cases case0_2 : l≤0 ∧ q≤2
  · have hs : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[2,1,1,0]) (r:=[2,1,1,0,0]) (c:=[1,0,0,0,0]) h hd hz case0_2.1 case0_2.2 (by decide +kernel) (by decide +kernel)
    split <;> omega
  split <;> omega

theorem cost4 (hg : G≠0) (hn : tr G f≠0) (hd : G.natDegree=4)
    (hz : res G G.natDegree≠0) {l q : ℕ} (h : bounds α β G l q) :
    12 ≤ 6*l+4*q+(if 1<q then 1 else 0)+rootMultiplicity α (res G G.natDegree)+5*toll α β G f := by
  by_cases case0_0 : l≤0 ∧ q≤0
  · have hs : 7 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[3,2,1,1,0]) (r:=[4,3,2,1,1,0,0]) (c:=[2,1,0,0,1,0,0]) h hd hz case0_0.1 case0_0.2 (by decide +kernel) (by decide +kernel)
    have ht : 1 ≤ toll α β G f :=
      receipt (by omega) hn (Nat.succ_pos _) (local_coeff h case0_0.1 case0_0.2 (by omega))
    split <;> omega
  by_cases case1_0 : l≤1 ∧ q≤0
  · have hs : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[3,2,1,0,0]) (r:=[4,3,2,1,0,0,0]) (c:=[2,1,0,0,1,0,0]) h hd hz case1_0.1 case1_0.2 (by decide +kernel) (by decide +kernel)
    split <;> omega
  by_cases case0_1 : l≤0 ∧ q≤1
  · have hs : 7 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[3,2,1,1,0]) (r:=[4,3,2,1,1,0,0]) (c:=[2,1,0,0,1,0,0]) h hd hz case0_1.1 case0_1.2 (by decide +kernel) (by decide +kernel)
    have ht : 1 ≤ toll α β G f :=
      receipt (by omega) hn (Nat.succ_pos _) (local_coeff h case0_1.1 case0_1.2 (by omega))
    split <;> omega
  by_cases case1_1 : l≤1 ∧ q≤1
  · have hs : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[2,1,1,0,0]) (r:=[2,1,1,0,0,0,0]) (c:=[1,0,0,0,0,0,0]) h hd hz case1_1.1 case1_1.2 (by decide +kernel) (by decide +kernel)
    split <;> omega
  by_cases case0_2 : l≤0 ∧ q≤2
  · have hs : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
      some_row (w:=[2,1,1,0,0]) (r:=[2,1,1,0,0,0,0]) (c:=[1,0,0,0,0,0,0]) h hd hz case0_2.1 case0_2.2 (by decide +kernel) (by decide +kernel)
    split <;> omega
  split <;> omega

theorem no_pure (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hg : G≠0) (hd : 0<G.natDegree) (hG : Notes pin msg G) (hz : res G G.natDegree≠0)
    (hs : S≠0) (hx : P=G*G*C S) (ht : top P (131071*8+m)) (hb : P.natDegree≤8)
    (h : ∀ i,press (pin i) (msg i) P 8 (μ i)) (h' : ∀ i,dense (pin i) (msg i) P (μ i))
    (hq : (∑ i,(8-μ i)) < 118100-3*m/2)
    (hr : (∑ i,if μ i<7 then 1 else 0 : ℕ)<16325) : False := by
  obtain ⟨f,hf,hn,hc₁⟩ := hG
  have hc₂ := C_ne_zero.mpr hs
  have hw₁ := weight_mul hg hg
  have hw₂ := weight_mul (mul_ne_zero hg hg) hc₂
  rw [←hx] at hw₂
  have hw₃ := weight_le.mpr ht
  have hw₄ := lead_deg hc₂
  rw [leadingCoeff_C,natDegree_C] at hw₄
  rw [hx,natDegree_mul (mul_ne_zero hg hg) hc₂,natDegree_mul hg hg,natDegree_C] at hb
  have hy : G.natDegree≤4 := by omega
  have hu := toll_sum hi hc hg hd hf hn hc₁
  have hv := stamp_sum hi hg
  have hl := total hi hs
  have hres := (total hi hz).trans (res_high (weight_le.mp le_rfl : top G (weight G)) hd
    (by omega : G.natDegree≤8) (degree_le hg))
  have hh (i : ι) := get_bounds (h i) (h' i) hx hs
  have ht₀ : (∑ i,if 1<8-μ i then 1 else 0 : ℕ)<16325 := by
    apply lt_of_eq_of_lt _ hr
    exact sum_congr rfl fun i _ => by split_ifs <;> omega
  unfold fee at hres
  have ht₁ := degree_le hg
  rcases (show G.natDegree=1 ∨ G.natDegree=2 ∨ G.natDegree=3 ∨ G.natDegree=4 by omega) with h₁|h₁|h₁|h₁
  · have x := sum_le_sum (s:=univ) fun i _ => one_cost hg hn h₁ (hh i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at x
    omega
  · have x := sum_le_sum (s:=univ) fun i _ => cost2 hg hn h₁ hz (hh i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at x
    rw [h₁] at hres x
    norm_num at hres
    omega
  · have x := sum_le_sum (s:=univ) fun i _ => cost3 hg hn h₁ hz (hh i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at x
    rw [h₁] at hres x
    norm_num at hres
    omega
  · have x := sum_le_sum (s:=univ) fun i _ => cost4 hg hn h₁ hz (hh i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at x
    rw [h₁] at hres x
    norm_num at hres
    omega

theorem degree_min (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : P≠0) (ht : top P (131071*a+m)) (ha : a≤8)
    (h : ∀ i,dense (pin i) (msg i) P (μ i))
    (hq : (∑ i,(8-μ i)) < 118100-3*m/2) : 0<P.natDegree := by
  by_contra! hz
  obtain ⟨S,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
  have hs := C_ne_zero.mp hp
  have hd := ht 0 (by rwa [coeff_C_zero])
  rw [coeff_C_zero] at hd
  have hb (i : ι) : 6 ≤ rootMultiplicity (pin i) S+(8-μ i) := by
    have hh := h i 0 (by rwa [taylor_C,coeff_C_zero])
    rwa [taylor_C,coeff_C_zero,add_zero] at hh
  have hx := sum_le_sum (s:=univ) fun i _ => hb i
  rw [sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul] at hx
  have := total hi hs
  omega

theorem excess (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : P≠0) (ht : top P (131071*6+m))
    (h : ∀ i,press (pin i) (msg i) P 7 (μ i))
    (hq : (∑ i,(8-μ i)) < 118100-3*m/2) : False := by
  have hs : (∑ _i : ι,7) ≤ ∑ i,(P.natDegree + 2*stamp (pin i) P + (8-μ i)) := by
    refine sum_le_sum fun i _ => ?_
    have hl : (taylor (C (msg i)) P).coeff (taylor (C (msg i)) P).natDegree≠0 := by
      rw [coeff_natDegree,leadingCoeff_taylor];exact leadingCoeff_ne_zero.mpr hp
    have he := h i _ hl
    rw [coeff_natDegree,leadingCoeff_taylor,natDegree_taylor] at he
    unfold stamp
    omega
  rw [sum_const,card_univ,hc,smul_eq_mul,sum_add_distrib,sum_add_distrib,
    sum_const,card_univ,hc,smul_eq_mul,←mul_sum] at hs
  have h₀ := stamp_sum hi hp
  have h₁ := weight_le.mpr ht
  omega

include K' in
theorem finish (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : P≠0) (ht : top P (131071*a+m)) (ha : a=7 ∨ a=8) (hb : P.natDegree≤a)
    (h : ∀ i,press (pin i) (msg i) P a (μ i))
    (h' : a=8 → ∀ i,dense (pin i) (msg i) P (μ i))
    (hq : (∑ i,(8-μ i)) < 118100-3*m/2)
    (hr : (∑ i,if μ i<7 then 1 else 0 : ℕ)<16325)
    (hn : ∀ F : Biv k,F≠0 → 0<F.natDegree → F.natDegree≤8 → Notes pin msg F)
    (hz : 0<P.natDegree → res P P.natDegree=0) : False := by
  obtain ⟨q,hq'⟩ := parity hi hc hp ht hb h hq
  have hd : 0<P.natDegree := by
    rcases ha with ha|ha
    · omega
    exact degree_min hi hc hp ht ha.le (h' ha) hq
  obtain ⟨G,E,hg,he,hb',hres,hx⟩ := square K' hp (by omega) (hz hd)
  have hs := hb
  rw [hx,natDegree_mul (mul_ne_zero hg hg) he,natDegree_mul hg hg] at hs hq'
  have hG := hn G hg hb' (by omega)
  by_cases h₀ : 0<E.natDegree
  · exact no_mixed hi hc hg hb' hG he h₀ (hn E he h₀ (by omega)) hx ht hb h hq
  obtain ⟨S,rfl⟩ := natDegree_eq_zero.mp (by omega : E.natDegree=0)
  rw [natDegree_C] at hq'
  have ha' : a=8 := by omega
  rw [ha'] at ht hb h h'
  exact no_pure hi hc hg hb' hG hres (C_ne_zero.mp he) hx ht hb h (h' rfl) hq hr

end Scalar7109.Discs
end
