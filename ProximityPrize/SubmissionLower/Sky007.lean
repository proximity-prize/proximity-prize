import ProximityPrize.SubmissionLower.LiftStep
import ProximityPrize.SubmissionLower.SummitChart7101
import ProximityPrize.SubmissionLower.Sky005
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Lift
open Polynomial Finset K1_14 K1_14_1
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (hasse2 hasse2_mul)
open scoped Classical

/-- A single copy of a factor clears the first two logarithmic derivatives
    of every positive power, with one copy per order. -/
private theorem clear_pow (P : Polynomial L) (hp : P ≠ 0) (n : ℕ) : Clears (P^n) P := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨one_ne_zero,one_dvd _,one_dvd _⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih.first
    obtain ⟨b,hb⟩ := ih.second
    rw [pow_succ]
    refine ⟨mul_ne_zero ih.regular hp, ⟨a + P.derivative,?_⟩, ⟨b + a*P.derivative + P*hasse2 P,?_⟩⟩
    · rw [derivative_mul]
      linear_combination P*ha
    · rw [hasse2_mul]
      linear_combination P*hb + P*P.derivative*ha

private theorem clear_join {P Q R T : Polynomial L} (p : Clears P R) (q : Clears Q T) :
    Clears (P*Q) (R*T) := by
  obtain ⟨a,ha⟩ := p.first
  obtain ⟨b,hb⟩ := p.second
  obtain ⟨c,hc⟩ := q.first
  obtain ⟨d,hd⟩ := q.second
  refine ⟨mul_ne_zero p.regular q.regular, ⟨T*a+R*c,?_⟩, ⟨T^2*b+R*T*a*c+R^2*d,?_⟩⟩
  · rw [derivative_mul]
    linear_combination T*Q*ha+R*P*hc
  · rw [hasse2_mul]
    linear_combination T^2*Q*hb + R^2*P*hd + R*T^2*Q.derivative*ha + R*T*P*a*hc

private theorem clear_prod (S : Finset L) (f : L → L) (e : L → ℕ) :
    Clears (∏ x ∈ S, (Polynomial.X - Polynomial.C (f x))^e x) (∏ x ∈ S, (Polynomial.X - Polynomial.C (f x))) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact ⟨one_ne_zero,one_dvd _,one_dvd _⟩
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact clear_join (clear_pow _ (X_sub_C_ne_zero _) _) ih

private theorem split_from_roots (s : Finset L) (e : L → ℕ) (f : L → L)
    (hf : Function.Injective f) {b C₀ : ℕ} {H : Polynomial L}
    (hprod : H = ∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))^e x)
    (hc : H.natDegree+2*s.card ≤ C₀)
    (hb : H.natDegree ≤ b + (s.filter fun x => e x = 1).card) : SplitAt H C₀ b := by
  let s₁ := s.filter fun x => e x = 1
  let s₂ := s.filter fun x => ¬e x = 1
  let K₀ := ∏ x ∈ s₂, (Polynomial.X - Polynomial.C (f x))^e x
  have hK : H = K₀ * ∏ y ∈ s₁.image f, (Polynomial.X - Polynomial.C y) := by
    rw [prod_image hf.injOn,mul_comm,hprod]
    symm
    refine Eq.trans ?_ (prod_filter_mul_prod_filter_not s (fun x => e x = 1)
      (fun x => (Polynomial.X - Polynomial.C (f x))^e x))
    apply congrArg (· * K₀)
    refine prod_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2,pow_one]
  have hclr : Clears H (∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))) := hprod.symm ▸ clear_prod s f e
  refine ⟨_,K₀,s₁.image f,hclr,(monic_prod_X_sub_C f s).ne_zero,?_,?_,hK,?_⟩
  · rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C (f x))]
    simpa only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one] using hc
  · have hne : K₀ ≠ 0 := by
      intro h
      exact hclr.regular (by rw [hK,h,zero_mul])
    have ht := congrArg natDegree hK
    rw [natDegree_mul hne (monic_prod_X_sub_C (fun y : L => y) (s₁.image f)).ne_zero,
        natDegree_prod_of_monic (s₁.image f) (fun y => Polynomial.X - Polynomial.C y) (fun y _ => monic_X_sub_C y)] at ht
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_image_of_injective _ hf] at ht
    change H.natDegree ≤ b + s₁.card at hb
    omega
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    unfold K₀
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun z hz => ?_
    have hne : x ≠ z := fun he => (mem_filter.mp hz).2 (he ▸ (mem_filter.mp hx).2)
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hf.ne hne))

private theorem both_splits (H : Polynomial L) (hm : H.Monic) (m : ℕ) :
    (∀ φ : L →+* L, SplitAt (H.map φ) (3*H.natDegree) (H.natDegree-m)) ∨
    (∀ φ : L →+* L, SplitAt (H.map φ) (2*H.natDegree+m) H.natDegree) := by
  let s := H.roots.toFinset
  let e := fun x => H.roots.count x
  let t := s.filter fun x => e x = 1
  have hd : ∑ x ∈ s, e x = H.natDegree :=
    (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
  have hP : ∀ (φ : L →+* L), H.map φ = ∏ x ∈ s, (Polynomial.X - Polynomial.C (φ x))^e x := by
    intro φ
    have h := (IsAlgClosed.splits H).eq_prod_roots
    rw [hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at h
    conv_lhs => rw [h]
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  have he (x : L) (hx : x ∈ s) : 0 < e x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  have hsmall : s.card ≤ H.natDegree := by
    rw [←hd]
    simpa only [sum_const,smul_eq_mul,mul_one] using (sum_le_sum (s:=s) (f:=fun _ => (1:ℕ)) he)
  by_cases ht : m ≤ t.card
  · left
    intro φ
    refine split_from_roots s e φ φ.injective (hP φ) ?_ ?_
    · rw [natDegree_map_eq_of_injective φ.injective]; omega
    · rw [natDegree_map_eq_of_injective φ.injective]
      change H.natDegree ≤ H.natDegree-m + t.card
      omega
  · have hlow : 2*s.card ≤ H.natDegree + t.card := by
      have he' : ∑ _x ∈ s, (2:ℕ) ≤ ∑ x ∈ s, (e x + if e x = 1 then 1 else 0) := by
        exact sum_le_sum fun x hx => by have := he x hx; split <;> omega
      rw [sum_add_distrib,←sum_filter,hd] at he'
      simpa [t,mul_comm] using he'
    right
    intro φ
    refine split_from_roots s e φ φ.injective (hP φ) ?_ ?_ <;>
      rw [natDegree_map_eq_of_injective φ.injective] <;> omega

open Paired7101
open Koala73.Slices.Soft.Twist (σ)

variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a h : ℕ} {w : K}

set_option maxHeartbeats 210000
def splitMap (i : Fin 2) : L →+* L := if i=0 then RingHom.id L else frobenius L K1.p
theorem twist_map_eq : (frobenius L K1.p).comp (algebraMap K L) =
    (algebraMap K L).comp σ := by
  apply RingHom.ext
  intro z
  change (algebraMap K L z)^K1.p = algebraMap K L (z^K1.p)
  exact (_root_.map_pow _ _ _).symm

theorem extAt_lift (i : Fin 2) : (extAt 0 B).map (splitMap i) = extAt i B := by
  fin_cases i
  · exact Polynomial.map_id
  · change (B.map (algebraMap K L)).map (frobenius L K1.p) =
      (B.map σ).map (algebraMap K L)
    rw [Polynomial.map_map,Polynomial.map_map,twist_map_eq]

/-- Both trims use the same roots transported by the action on coefficients. -/
theorem lift_charts (c : Chord r g t B V F a w) (hc : h ≤ B.natDegree) (m : ℕ) :
    ∃ D : PoleData h, Nonempty (CRTLift D) ∧ (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      (∀ z ∈ t, MarkResidues D (z-w) (g z)) ∧
      ((∀ i, SplitAt (D.block i) (3*h) (h-m)) ∨ (∀ i, SplitAt (D.block i) (2*h+m) h)) := by
  let D := poles c
  obtain ⟨H,hm,hd,hv⟩ := K1_14.trim (extAt 0 B) h (hc.trans_eq (extdeg 0 B).symm)
  let φ := splitMap
  let T : Fin 2 → Polynomial L := fun i => H.map (φ i)
  have hv' (i) : T i ∣ D.block i := by
    change H.map (φ i) ∣ normalize (extAt i B)
    rw [dvd_normalize_iff,←extAt_lift i]
    exact Polynomial.map_dvd (φ i) hv
  let Q : PoleData h := {
    block := T, offset := D.offset, constant := D.constant, slope := D.slope
    monic := fun i => hm.map (φ i)
    degree := fun i => (natDegree_map_eq_of_injective (φ i).injective H).trans hd
    coprime := (D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
    determinant := fun i => (D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
  refine ⟨Q,P0_10_1.crt_lift Q,?_,?_,?_⟩
  · exact fun j i ht => nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht)
  · intro z hz j
    obtain ⟨ha,hb⟩ := pair c hz j
    exact ⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
  · have hs := both_splits H hm m
    rw [hd] at hs
    exact hs.imp (fun l i => l (φ i)) (fun l i => l (φ i))

end Atlas71.Lift
end

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Lift
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)

def HasLift (g : Decoders) (w : K) (t : Finset K) (h τ C : ℕ) : Prop :=
  6 ≤ C ∧ C ≤ τ ∧
    ∃ D : PoleData h, Nonempty (CRTLift D) ∧ (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      (∀ z ∈ t, MarkResidues D (z-w) (g z)) ∧
      ∃ b, 178363+2*b+2 ≤ 131071+h+τ ∧ ∀ i, SplitAt (D.block i) C b

end Atlas71.Lift
end
end

section
set_option autoImplicit false
namespace GoalPacket7101
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit

def ExcludeSea (budget lower upper : ℕ) : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
    {F : Decoders} {a : ℕ} {w : K},
    Chord r g t B V F a w →
    budget = t.card →
    (∀ z ∈ t, 178363 ≤ (marks r (g z)).card) →
    a + lower ≤ B.natDegree →
    B.natDegree ≤ a + upper →
    Atlas71.Lift.HasLift g w t (B.natDegree-a) (45478+(B.natDegree-a)) (3*(B.natDegree-a)) → False

def ExcludeHill (budget lower upper : ℕ) : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
    {F : Decoders} {a : ℕ} {w : K},
    Chord r g t B V F a w →
    budget = t.card →
    (∀ z ∈ t, 178363 ≤ (marks r (g z)).card) →
    a + lower ≤ B.natDegree →
    B.natDegree ≤ a + upper →
    Atlas71.Lift.HasLift g w t (B.natDegree-a) (47294+(B.natDegree-a)) (3*((B.natDegree-a)-19)) → False

end GoalPacket7101
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDelta71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
abbrev Table := ℕ → ℕ → ℤ
def row (F : Table) : Table := fun i j => F (i+1) j - F i j
def col (F : Table) : Table := fun i j => F i (j+1) - F i j
def delta (u v : ℕ) (F : Table) : Table := row^[u] (col^[v] F)
theorem commute : Function.Commute row col := by
  intro F
  funext i j
  simp only [row,col]
  omega
theorem delta_row (u v : ℕ) (F : Table) : delta (u+1) v F = delta u v (row F) := by
  unfold delta
  rw [Function.iterate_succ_apply,commute.iterate_right v F]
theorem delta_col (u v : ℕ) (F : Table) : delta u (v+1) F = delta u v (col F) := rfl
theorem delta_succ (u v : ℕ) (F : Table) : delta (u+1) v F = row (delta u v F) := by
  unfold delta
  rw [Function.iterate_succ_apply']
theorem delta_zero_succ (v : ℕ) (F : Table) : delta 0 (v+1) F = col (delta 0 v F) := by
  unfold delta
  rw [Function.iterate_succ_apply' col]
  rfl
theorem delta_shift {F G : Table} {a b c d : ℕ}
    (h : ∀ i j, a ≤ i → b ≤ j → F i j = G (i+c) (j+d))
    (u v : ℕ) (i j : ℕ) (hi : a ≤ i) (hj : b ≤ j) :
    delta u v F i j = delta u v G (i+c) (j+d) := by
  induction u generalizing i j with
  | zero =>
    induction v generalizing j with
    | zero => exact h i j hi hj
    | succ v ih =>
      rw [delta_zero_succ,delta_zero_succ, col,col,ih (j+1) (by omega),ih j hj,
        show j+1+d = j+d+1 by omega]
  | succ u ih =>
    rw [delta_succ,delta_succ,row,row,ih (i+1) j (by omega) hj,ih i j hi hj,
      show i+1+c = i+c+1 by omega]
def Degree (F : Table) (u v r : ℕ) : Prop :=
  ∃ k, ∀ i j : ℕ, k ≤ i+j → (0 < u → k ≤ i) → (0 < v → k ≤ j) → delta u v F i j = r
variable {F G : Table} {u v r s : ℕ}
theorem Degree.unique (h : Degree F u v r) (h' : Degree F u v s) : r = s := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,h'⟩ := h'
  have h1 := h (k+l) (k+l) (by omega) (by omega) (by omega)
  have h2 := h' (k+l) (k+l) (by omega) (by omega) (by omega)
  omega
theorem Degree.up_left {t : ℕ} (h : Degree G u v r)
    (step : ∀ i j, t ≤ i → row F i j = G (i+1) j) :
    Degree F (u+1) v r := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+t,?_⟩
  intro i j _ hi hj
  specialize hi (Nat.succ_pos u)
  rw [delta_row]
  exact (delta_shift (a:=t) (b:=0) (c:=1) (d:=0)
    (fun i j h _ => step i j h) u v i j (by omega) (Nat.zero_le _)).trans
    (h _ _ (by omega) (by omega) (by omega))
theorem Degree.up_right {t : ℕ} (h : Degree G u v r)
    (step : ∀ i j, t ≤ j → col F i j = G i (j+1)) :
    Degree F u (v+1) r := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+t,?_⟩
  intro i j _ hi hj
  specialize hj (Nat.succ_pos v)
  rw [delta_col]
  exact (delta_shift (a:=0) (b:=t) (c:=0) (d:=1)
    (fun i j _ h => step i j h) u v i j (Nat.zero_le _) (by omega)).trans
    (h _ _ (by omega) (by omega) (by omega))
universe uK
variable {K L : Type uK} [Field K] [Field L] [Algebra K L]
def H (A B : Submodule K L) : Table := fun i j => Hilb A B i j
variable {A B : Submodule K L} [Module.Finite K A] [Module.Finite K B]
variable {z : L} {t : ℕ}
theorem SectionAt.left (sec : SectionAt B A z t) (ha : (1:L) ∈ A)
    (h : Degree (H («over» (IntermediateField.adjoin K {z}) A)
      («over» (IntermediateField.adjoin K {z}) B)) u v r) :
    Degree (H A B) (u+1) v r := by
  apply h.up_left (t:=t)
  intro i j hi
  have h' := sec.step ha j i hi
  rw [hilb_swap,hilb_swap B A j i,hilb_swap B A j (i+1)] at h'
  simp only [row,H]
  omega
theorem SectionAt.right (sec : SectionAt A B z t) (hb : (1:L) ∈ B)
    (h : Degree (H («over» (IntermediateField.adjoin K {z}) A)
      («over» (IntermediateField.adjoin K {z}) B)) u v r) :
    Degree (H A B) u (v+1) r := by
  apply h.up_right (t:=t)
  intro i j hj
  have h' := sec.step hb i j hj
  simp only [col,H]
  omega
theorem degree_exists [Infinite K] (ha : (1:L) ∈ A) (hb : (1:L) ∈ B)
    (ca : Cover A) (cb : Cover B) (u v : ℕ)
    (h : Growth (Rk A) (u+v)) : ∃ r, 0 < r ∧ Degree (H A B) u v r := by
  induction u generalizing K with
  | zero =>
    induction v generalizing K with
    | zero =>
      obtain ⟨r,k,hr,hs⟩ := constant_cells ha hb ca cb h
      refine ⟨r,hr,k,fun i j hij _ _ => ?_⟩
      change (Hilb A B i j : ℤ) = _
      rw [hs i j hij]
    | succ v ih =>
      rw [zero_add] at h
      have hB := h.transport ha hb ca cb
      obtain ⟨g,_,t,sec⟩ := has_section A B hB.transcendent
        (fun i : Empty => nomatch i) (fun i => nomatch i)
      let E := IntermediateField.adjoin K {g.val}
      have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
      have h' := (hB.section hb sec).transport (over_mem E hb) (over_mem E ha)
        (cb.extend E) (ca.extend E)
      obtain ⟨r,hr,hd⟩ := ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb) (ca.extend E) (cb.extend E)
        (by rw [zero_add]; exact h')
      exact ⟨r,hr,sec.right hb hd⟩
  | succ u ih =>
    rw [Nat.succ_add] at h
    obtain ⟨g,_,t,sec⟩ := has_section B A h.transcendent
      (fun i : Empty => nomatch i) (fun i => nomatch i)
    let E := IntermediateField.adjoin K {g.val}
    have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
    obtain ⟨r,hr,hd⟩ := ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb) (ca.extend E) (cb.extend E)
      (h.section ha sec)
    exact ⟨r,hr,sec.left ha hd⟩
end Atlas71
end
end

/- AtlasDegrees71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Module
universe uK
variable {K L : Type uK} [Field K] [Field L] [Algebra K L]
variable {A B : Submodule K L} {r s t : ℕ}
theorem degree_curve (p : Degree (H A B) 1 0 s)
    (q : Degree (H A B) 0 1 t) : Curve A B s t := by
  obtain ⟨k,h⟩ := p
  obtain ⟨l,u⟩ := q
  refine ⟨k+l,?_⟩
  intro a b ha hb m n
  have hp (i : ℕ) (hi : k ≤ i) : Hilb A B (i+1) b = Hilb A B i b + s := by
    have he := h i b (by omega) (by omega) (by omega)
    change (Hilb A B (i+1) b : ℤ) - Hilb A B i b = _ at he
    omega
  have hq (j : ℕ) (hj : l ≤ j) : Hilb A B a (j+1) = Hilb A B a j + t := by
    have he := u a j (by omega) (by omega) (by omega)
    change (Hilb A B a (j+1) : ℤ) - Hilb A B a j = _ at he
    omega
  have hm : Hilb A B (m+a) b = Hilb A B a b + m*s := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add,Nat.succ_mul,hp _ (by omega),ih]
      omega
  have hn : Hilb A B a (b+n) = Hilb A B a b + n*t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, Nat.succ_mul,hq _ (by omega),ih]
      omega
  omega
theorem quadratic_sum (f : ℕ → ℕ) (k r : ℕ) (h0 : f k ≤ f (k+1))
    (hr : ∀ i ≥ k, (f (i+1+1) : ℤ) - f (i+1) - (f (i+1) - f i) = r) :
    ∀ m ≥ k, r*m^2 ≤ 2*f m + ((2*k+1)*r)*(m+1) := by
  have step (x : ℕ) : r*x + f (k+x) ≤ f (k+x+1) := by
    induction x with
    | zero => simpa using h0
    | succ x ih =>
      have := hr (k+x) (by omega)
      rw [← Nat.add_assoc k, Nat.mul_succ]
      omega
  have sq (x : ℕ) : r*x^2 ≤ 2*f (k+x) + r*x := by
    induction x with
    | zero => simp
    | succ x ih =>
      rw [← Nat.add_assoc k]
      nlinarith only [ih,step x]
  intro m hm
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hm
  nlinarith [sq x, Nat.zero_le (k*k*r),Nat.zero_le (k*r)]
theorem degree_quad [Module.Finite K A] (ha : (1:L) ∈ A) (p : Degree (H A B) 2 0 r) :
    Quadratic A B r := by
  obtain ⟨k,h⟩ := p
  refine ⟨(2*k+1)*r,k,quadratic_sum _ k r ?_ ?_⟩
  · rw [hilb_zero_right,hilb_zero_right]
    exact rk_inc ha (Nat.le_succ _)
  · intro i hi
    exact h i 0 (by omega) (by omega) (by omega)
variable [Infinite K] [Module.Finite K A] [Module.Finite K B] {z : L} {k u v : ℕ}
theorem SectionAt.restrict_left (sec : SectionAt B A z k)
    (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A) (cb : Cover B)
    (h : Growth (Rk A) (u+v+1)) (p : Degree (H A B) (u+1) v r) :
    Degree (H («over» (IntermediateField.adjoin K {z}) A)
      («over» (IntermediateField.adjoin K {z}) B)) u v r := by
  let E := IntermediateField.adjoin K {z}
  have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨m,_,d⟩ := degree_exists (over_mem E ha) (over_mem E hb)
    (ca.extend E) (cb.extend E) u v (h.section ha sec)
  rw [p.unique (sec.left ha d)]
  exact d
omit [Infinite K] in
theorem SectionAt.right_growth (sec : SectionAt A B z k)
    (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A) (cb : Cover B)
    {n : ℕ} (h : Growth (Rk A) (n+1)) :
    Growth (Rk («over» (IntermediateField.adjoin K {z}) A)) n := by
  let E := IntermediateField.adjoin K {z}
  exact ((h.transport ha hb ca cb).section hb sec).transport (over_mem E hb) (over_mem E ha)
    (cb.extend E) (ca.extend E)
theorem SectionAt.restrict_right (sec : SectionAt A B z k)
    (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A) (cb : Cover B)
    (h : Growth (Rk A) (u+v+1)) (p : Degree (H A B) u (v+1) r) :
    Degree (H («over» (IntermediateField.adjoin K {z}) A)
      («over» (IntermediateField.adjoin K {z}) B)) u v r := by
  let E := IntermediateField.adjoin K {z}
  have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨m,_,d⟩ := degree_exists (over_mem E ha) (over_mem E hb)
    (ca.extend E) (cb.extend E) u v (sec.right_growth ha hb ca cb h)
  rw [p.unique (sec.right hb d)]
  exact d
theorem index_two (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A) (cb : Cover B)
    (h : Growth (Rk A) 2) (p : Degree (H A B) 2 0 r)
    (q : Degree (H A B) 1 1 s) (w : Degree (H A B) 0 2 t) :
    r*t ≤ s^2 := by
  obtain ⟨g,_,k,sec⟩ := has_section A B (h.transport ha hb ca cb).transcendent
    (fun i : Empty => nomatch i) (fun i => nomatch i)
  let E := IntermediateField.adjoin K {g.val}
  have h' := sec.right_growth ha hb ca cb h
  obtain ⟨e,he⟩ := h'.constants (over_mem E ha) (ca.extend E)
  exact affine_index ha hb sec he (degree_quad ha p)
    (degree_curve (sec.restrict_right ha hb ca cb h q) (sec.restrict_right ha hb ca cb h w))
theorem mixed_index (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A) (cb : Cover B)
    (u v : ℕ) (h : Growth (Rk A) (u+v+2)) (p : Degree (H A B) (u+2) v r)
    (q : Degree (H A B) (u+1) (v+1) s) (w : Degree (H A B) u (v+2) t) :
    r*t ≤ s^2 := by
  induction u generalizing K with
  | zero =>
    induction v generalizing K with
    | zero => exact index_two ha hb ca cb h p q w
    | succ v ih =>
      obtain ⟨g,_,k,sec⟩ := has_section A B (h.transport ha hb ca cb).transcendent
        (fun i : Empty => nomatch i) (fun i => nomatch i)
      let E := IntermediateField.adjoin K {g.val}
      have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
      apply ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb)
        (ca.extend E) (cb.extend E) (sec.right_growth ha hb ca cb h)
      · exact sec.restrict_right ha hb ca cb (by convert h using 1; omega) p
      · exact sec.restrict_right ha hb ca cb (by convert h using 1; omega) q
      · exact sec.restrict_right ha hb ca cb h w
  | succ u ih =>
    obtain ⟨g,_,k,sec⟩ := has_section B A h.transcendent
      (fun i : Empty => nomatch i) (fun i => nomatch i)
    let E := IntermediateField.adjoin K {g.val}
    have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
    apply ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb)
      (ca.extend E) (cb.extend E) (by simpa only [Nat.succ_add] using h.section ha sec)
    · exact sec.restrict_left ha hb ca cb (by convert h using 1; omega) p
    · exact sec.restrict_left ha hb ca cb h q
    · exact sec.restrict_left ha hb ca cb (by convert h using 1; omega) w
end Atlas71
end
end

/- AtlasContain71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
universe uK
variable {K L : Type uK} [Field K] [Field L] [Algebra K L]
def Dominates (A B : Submodule K L) : Prop := ∃ c : L, c ≠ 0 ∧ ∀ b ∈ B, c*b ∈ A
variable {A B : Submodule K L}
theorem Dominates.extend (h : Dominates A B) (E : Type uK) [Field E] [Algebra E L] :
    Dominates («over» E A) («over» E B) := by
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨c,hc,?_⟩
  have le : «over» E B ≤ («over» E A).comap (LinearMap.mulLeft E c) := by
    apply Submodule.span_le.mpr
    exact fun x hx => over_mem E (hs x hx)
  exact fun x hx => le hx
theorem Dominates.rk_le [Module.Finite K A] (h : Dominates A B) (n : ℕ) :
    Rk B n ≤ Rk A n := by
  obtain ⟨c,hc,hs⟩ := h
  have le : (B^n : Submodule K L).map (LinearMap.mulLeft K (c^n)) ≤ A^n := by
    rintro _ ⟨x,hx,rfl⟩
    change c^n*x ∈ A^n
    refine Submodule.pow_induction_on_left' B
      (C:=fun j y _ => c^j*y ∈ A^j) ?_ ?_ ?_ hx
    · intro r
      simp
    · intro x y i _ _ h1 h2
      rw [mul_add]
      exact Submodule.add_mem _ h1 h2
    · intro x h1 i y _ h2
      rw [pow_succ' c i,pow_succ' A i,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (hs x h1) h2
  have := finite_pow A n
  have bound := Submodule.finrank_mono le
  rw [scale_rank _ (pow_ne_zero _ hc)] at bound
  exact bound
def diff (f : ℕ → ℤ) (m : ℕ) := f (m+1)-f m
def term (A : Submodule K L) (m : ℕ) : ℤ := Rk A m
def Coeff (f : ℕ → ℤ) (d : ℕ) (c : ℤ) : Prop := ∃ k : ℕ, ∀ m ≥ k, (diff^[d] f) m = c
theorem Degree.pure_left {d c : ℕ} (h : Degree (H A B) d 0 c) : Coeff (term A) d c := by
  obtain ⟨k,h⟩ := h
  have eq (n i : ℕ) : diff^[n] (term A) i = delta n 0 (H A B) i 0 := by
    induction n generalizing i with
    | zero => simp [delta,term,H,hilb_zero_right]
    | succ n ih =>
      rw [delta_succ,Function.iterate_succ_apply' diff]
      simp only [row,diff,ih]
  refine ⟨k,?_⟩
  intro m hm
  rw [eq]
  exact h _ _ (by omega) (by omega) (by omega)
theorem Degree.pure_right {d c : ℕ} (h : Degree (H A B) 0 d c) : Coeff (term B) d c := by
  obtain ⟨k,h⟩ := h
  have eq (n i : ℕ) : diff^[n] (term B) i = delta 0 n (H A B) 0 i := by
    induction n generalizing i with
    | zero => simp [delta,term,H,hilb_zero_left]
    | succ n ih =>
      rw [delta_zero_succ,Function.iterate_succ_apply' diff]
      simp only [col,diff,ih]
  refine ⟨k,?_⟩
  intro m hm
  rw [eq]
  exact h _ _ (by omega) (by omega) (by omega)
theorem eventually_positive {f : ℕ → ℤ} {d : ℕ} (h : ∃ k : ℕ, ∀ n ≥ k, 0 < diff^[d] f n) :
    ∃ k : ℕ, ∀ n ≥ k, 0 < f n := by
  induction d with
  | zero => exact h
  | succ d ih =>
    apply ih
    obtain ⟨k,h⟩ := h
    let g := diff^[d] f
    have aux (n : ℕ) : g k + n ≤ g (k+n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hn := h (k+n) (by omega)
        rw [Function.iterate_succ_apply'] at hn
        change 0 < g (k+n+1) - g (k+n) at hn
        rw [← Nat.add_assoc]
        omega
    refine ⟨k+(g k).natAbs+1,?_⟩
    intro n hn
    change 0 < g n
    have h' := aux (n-k)
    rw [Nat.add_sub_of_le (by omega)] at h'
    omega
theorem Coeff.compare {f g : ℕ → ℤ} {d : ℕ} {r s : ℤ}
    (p : Coeff f d r) (q : Coeff g d s) (h : ∃ k : ℕ, ∀ n ≥ k, f n ≤ g n) : r ≤ s := by
  by_contra! hn
  obtain ⟨a,p⟩ := p
  obtain ⟨b,q⟩ := q
  obtain ⟨c,h⟩ := h
  have he (m n : ℕ) : diff^[m] (fun i => f i - g i) n = diff^[m] f n - diff^[m] g n := by
    induction m generalizing n with
    | zero => rfl
    | succ m ih =>
      simp only [Function.iterate_succ_apply',diff,ih]
      omega
  have hp : ∃ k : ℕ, ∀ n ≥ k, 0 < diff^[d] (fun i => f i - g i) n := by
    refine ⟨a+b,?_⟩
    intro n hn'
    rw [he,p _ (by omega),q _ (by omega)]
    omega
  obtain ⟨k,hk⟩ := eventually_positive hp
  specialize hk (k+c) (by omega)
  specialize h (k+c) (by omega)
  omega
theorem degree_step_one [Infinite K] [Module.Finite K A] [Module.Finite K B]
    (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A) (cb : Cover B)
    (inc : Dominates A B) (n : ℕ) (h : Growth (Rk A) (n+1))
    {r s : ℕ} (p : Degree (H A B) (n+1) 0 r) (q : Degree (H A B) n 1 s) : s ≤ r := by
  induction n generalizing K with
  | zero =>
    have hn := q.pure_right.compare p.pure_left
      ⟨0,fun i _ => Int.ofNat_le.mpr (inc.rk_le i)⟩
    exact Int.ofNat_le.mp hn
  | succ n ih =>
    obtain ⟨g,_,k,sec⟩ := has_section B A h.transcendent
      (fun i : Empty => nomatch i) (fun i => nomatch i)
    let E := IntermediateField.adjoin K {g.val}
    have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
    exact ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb)
      (ca.extend E) (cb.extend E) (inc.extend E) (h.section ha sec)
      (sec.restrict_left ha hb ca cb h p) (sec.restrict_left ha hb ca cb h q)
end Atlas71
end
end

/- AtlasProfile71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Module
universe uK
variable {K L : Type uK} [Field K] [Field L] [Algebra K L]
structure Systems (A B : Submodule K L) (n : ℕ) : Prop where
  oneA : (1:L) ∈ A
  oneB : (1:L) ∈ B
  covA : Cover A
  covB : Cover B
  inc : Dominates A B
  growth : Growth (Rk A) n
structure Profile (A B : Submodule K L) (n : ℕ) where
  sys : Systems A B n
  d : ℕ → ℕ
  pos : ∀ i ≤ n, 0 < d i
  degree : ∀ i j, i+j = n → Degree (H A B) i j (d j)
variable {A B : Submodule K L} {n : ℕ}
def Profile.val (p : Profile A B n) (i : ℕ) : ℚ := (p.d i : ℚ) / (p.d 0 : ℚ)
theorem Profile.val_zero (p : Profile A B n) : p.val 0 = 1 :=
  div_self (by exact_mod_cast (p.pos 0 (Nat.zero_le _)).ne')
theorem Profile.val_pos (p : Profile A B n) {i : ℕ} (hi : i ≤ n) : 0 < p.val i :=
  div_pos (by exact_mod_cast p.pos i hi) (by exact_mod_cast p.pos 0 (Nat.zero_le _))
theorem Profile.left (p : Profile A B n) : Coeff (term A) n (p.d 0) :=
  (p.degree n 0 rfl).pure_left
theorem Profile.right (p : Profile A B n) : Coeff (term B) n (p.d n) :=
  (p.degree 0 n (Nat.zero_add n)).pure_right
variable [Infinite K] [Module.Finite K A] [Module.Finite K B]
def Systems.profile (sys : Systems A B n) : Profile A B n := by
  classical
  have ex (i : ℕ) (hi : i ≤ n) : ∃ r, 0 < r ∧ Degree (H A B) (n-i) i r := by
    exact degree_exists sys.oneA sys.oneB sys.covA sys.covB _ _
      (by rw [Nat.sub_add_cancel hi]; exact sys.growth)
  choose! d hd he using ex
  refine ⟨sys,d,hd,?_⟩
  intro i j hij
  simpa only [show n-j = i by omega] using he j (by omega)
theorem Profile.index (p : Profile A B n) (i : ℕ) (hi : i+2 ≤ n) :
    p.d i * p.d (i+2) ≤ p.d (i+1)^2 := by
  let s := p.sys
  let j := n - (i+2)
  exact mixed_index s.oneA s.oneB s.covA s.covB j i
    (by rw [show j+i+2=n by unfold j; omega]; exact s.growth)
    (p.degree _ _ (by unfold j; omega)) (p.degree _ _ (by unfold j; omega))
    (p.degree _ _ (by unfold j; omega))
theorem Profile.norm_index (p : Profile A B n) (i : ℕ) (hi : i+2 ≤ n) :
    p.val i * p.val (i+2) ≤ p.val (i+1)^2 := by
  unfold val
  rw [div_mul_div_comm,div_pow,pow_two (p.d 0 : ℚ)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast p.index i hi) (by positivity)
theorem Profile.step (p : Profile A B n) (i : ℕ) (hi : i+1 ≤ n) :
    p.val (i+1) ≤ p.val i := by
  induction i with
  | zero =>
    let s := p.sys
    have aux := degree_step_one s.oneA s.oneB s.covA s.covB s.inc (n-1)
      (by rw [Nat.sub_add_cancel hi]; exact s.growth)
      (p.degree _ _ (by omega)) (p.degree _ _ (by omega))
    exact div_le_div_of_nonneg_right (by exact_mod_cast aux) (by positivity)
  | succ i ih =>
    have hx := p.norm_index i hi
    have hy := ih (by omega)
    apply le_of_mul_le_mul_left _ (p.val_pos (i:=i) (by omega))
    exact hx.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hy (p.val_pos (by omega)).le)
def Profile.three (p : Profile A B n) (hn : 3 ≤ n) {R : ℚ}
    (hR : R ≤ p.val 3) : Iris71.Residual3 R where
  r₁ := p.val 1
  r₂ := p.val 2
  r₃ := p.val 3
  bound := (p.step 0 (by omega)).trans_eq p.val_zero
  step₂ := p.step 1 (by omega)
  step₃ := p.step 2 hn
  rank := hR
  hodge₁ := by simpa [p.val_zero] using p.norm_index 0 (by omega)
  hodge₂ := p.norm_index 1 hn
def Profile.four (p : Profile A B 4) {R : ℚ} (hR : R ≤ p.val 4) : Iris71.Residual4 R where
  toResidual3 := p.three (by decide) (hR.trans (p.step 3 le_rfl))
  r₄ := p.val 4
  step₄ := p.step 3 le_rfl
  rank₄ := hR
  hodge₃ := p.norm_index 2 le_rfl
omit [Infinite K] [Module.Finite K A] [Module.Finite K B] in
theorem Profile.rank_bound (p : Profile A B n) {N : ℕ} {f : ℕ → ℤ}
    (hf : Coeff f n N) (le : ∀ m : ℕ, f m ≤ term B m) :
    (N : ℚ)/(p.d 0 : ℚ) ≤ p.val n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Int.ofNat_le.mp (hf.compare p.right ⟨0,fun i _ => le i⟩))
theorem cubic_monomial (a : ℕ) :
    Coeff (fun m => (a:ℤ) * m^3) 3 (6*(a:ℤ)) := by
  refine ⟨0,fun m _ => ?_⟩
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
  ring
theorem quartic_monomial (a : ℕ) :
    Coeff (fun m => (a:ℤ) * m^4) 4 (24*(a:ℤ)) := by
  refine ⟨0,fun m _ => ?_⟩
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
  ring
omit [Infinite K] [Module.Finite K A] [Module.Finite K B] in
theorem Profile.rank_three (p : Profile A B 3) {a : ℕ} (h : ∀ m : ℕ, a*m^3 ≤ Rk B m) :
    6*(a:ℚ)/p.d 0 ≤ p.val 3 := by
  have hc : Coeff (fun m => (a:ℤ)*m^3) 3 ((6*a:ℕ):ℤ) := by
    push_cast
    exact cubic_monomial a
  simpa using p.rank_bound hc (fun m => by unfold term; exact_mod_cast h m)
omit [Infinite K] [Module.Finite K A] [Module.Finite K B] in
theorem Profile.rank_four (p : Profile A B 4) {a : ℕ} (h : ∀ m : ℕ, a*m^4 ≤ Rk B m) :
    24*(a:ℚ)/p.d 0 ≤ p.val 4 := by
  have hc : Coeff (fun m => (a:ℤ)*m^4) 4 ((24*a:ℕ):ℤ) := by
    push_cast
    exact quartic_monomial a
  simpa using p.rank_bound hc (fun m => by unfold term; exact_mod_cast h m)
end Atlas71
end
end

/- AtlasPolynomial71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Module MvPolynomial
universe uK
variable {σ K L : Type uK} [Field K] [Field L] [Algebra K L]
variable {A B : Submodule K L} {φ : MvPolynomial σ K →ₐ[K] L}
structure RationalModel (φ : MvPolynomial σ K →ₐ[K] L) : Prop where
  injective : Function.Injective φ
  generate : ∀ x : L, ∃ p q, φ q ≠ 0 ∧ φ p / φ q = x
theorem fraction_model (K σ : Type uK) [Field K] :
    RationalModel (IsScalarTower.toAlgHom K (MvPolynomial σ K)
      (FractionRing (MvPolynomial σ K))) := by
  let R := MvPolynomial σ K
  constructor
  · exact IsFractionRing.injective R _
  · intro x
    obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective R x
    exact ⟨p,q,(map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hq),he⟩
theorem RationalModel.cover (h : RationalModel φ)
    (hA : (1:L) ∈ A) (vars : ∀ i, φ («X» i) ∈ A) : Cover A := by
  have hp (f : MvPolynomial σ K) : ∃ m : ℕ, φ f ∈ A^m := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0,?_⟩
      rw [show C a = algebraMap K (MvPolynomial σ K) a from rfl, φ.commutes]
      simp
    | add p q h1 h2 =>
      obtain ⟨m,hm⟩ := h1
      obtain ⟨n,hn⟩ := h2
      refine ⟨max m n,?_⟩
      rw [map_add]
      exact Submodule.add_mem _ (pow_inc hA (le_max_left _ _) hm) (pow_inc hA (le_max_right _ _) hn)
    | mul_X p i h1 =>
      obtain ⟨m,hm⟩ := h1
      refine ⟨m+1,?_⟩
      rw [map_mul,pow_succ]
      exact Submodule.mul_mem_mul hm (vars i)
  apply cover_from_ratios
  intro x
  obtain ⟨p,q,hq,rfl⟩ := h.generate x
  obtain ⟨m,hm⟩ := hp p
  obtain ⟨n,hn⟩ := hp q
  refine ⟨max m n,φ q,hq,pow_inc hA (le_max_right _ _) hn,?_⟩
  rw [mul_div_cancel₀ _ hq]
  exact pow_inc hA (le_max_left _ _) hm
def scaled (φ : MvPolynomial σ K →ₐ[K] L) (V : Submodule K (MvPolynomial σ K))
    (c : L) : Submodule K L :=
  (V.map φ.toLinearMap).map (LinearMap.mulLeft K c)
theorem scaled_rank (hφ : Function.Injective φ) (V : Submodule K (MvPolynomial σ K))
    {c : L} (hc : c ≠ 0) :
    finrank K (scaled φ V c) = finrank K V := by
  unfold scaled
  rw [scale_rank _ hc]
  exact (Submodule.equivMapOfInjective φ.toLinearMap hφ V).symm.finrank_eq
theorem scaled_mem {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
    (hf : f ∈ V) (c : L) : c * φ f ∈ scaled φ V c := ⟨_,⟨_,hf,rfl⟩,rfl⟩
theorem scaled_dominates {M V : Submodule K (MvPolynomial σ K)} {c : L}
    (hc : c ≠ 0) (h : V ≤ M) : Dominates (M.map φ.toLinearMap) (scaled φ V c) := by
  refine ⟨c⁻¹,inv_ne_zero hc,?_⟩
  rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
  change c⁻¹ * (c * φ f) ∈ _
  rw [inv_mul_cancel_left₀ hc]
  exact Submodule.mem_map_of_mem (h hf)
theorem map_rank (hφ : Function.Injective φ) (V : Submodule K (MvPolynomial σ K)) (m : ℕ) :
    Rk (V.map φ.toLinearMap) m = finrank K (V^m : Submodule K (MvPolynomial σ K)) := by
  unfold Rk
  rw [← Submodule.map_pow]
  exact (Submodule.equivMapOfInjective φ.toLinearMap hφ _).symm.finrank_eq
def enlarge (V : Submodule K (MvPolynomial σ K)) : Submodule K (MvPolynomial σ K) :=
  Submodule.span K {p | ∃ f ∈ V, ∃ e : σ →₀ ℕ, (∀ i, e i ≤ 1) ∧ p = f * monomial e 1}
theorem enlarged {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
    (hf : f ∈ V) {e : σ →₀ ℕ} (he : ∀ i, e i ≤ 1) :
    f * monomial e 1 ∈ enlarge V := Submodule.subset_span ⟨f,hf,e,he,rfl⟩
theorem enlarge_le {V M : Submodule K (MvPolynomial σ K)}
    (h : ∀ f ∈ V, ∀ e : σ →₀ ℕ, (∀ i, e i ≤ 1) → f * monomial e 1 ∈ M) :
    enlarge V ≤ M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,e,he,rfl⟩
  exact h f hf e he
theorem normalized {V : Submodule K (MvPolynomial σ K)}
    (mod : RationalModel φ) {f : MvPolynomial σ K} (hf : f ∈ V) (hn : f ≠ 0) :
    1 ∈ scaled φ (enlarge V) (φ f)⁻¹ ∧ Cover (scaled φ (enlarge V) (φ f)⁻¹) := by
  classical
  have hφ := (map_ne_zero_iff _ mod.injective).mpr hn
  have padded (e : σ →₀ ℕ) (he : ∀ i, e i ≤ 1) :
      φ (monomial e 1) ∈ scaled φ (enlarge V) (φ f)⁻¹ := by
    have hh := scaled_mem (φ:=φ) (enlarged hf he) (φ f)⁻¹
    rwa [map_mul, inv_mul_cancel_left₀ hφ] at hh
  have h0 := padded 0 (by simp)
  rw [monomial_zero',map_one,map_one] at h0
  refine ⟨h0,mod.cover h0 ?_⟩
  intro i
  apply padded (Finsupp.single i 1)
  intro j
  by_cases h : i = j <;> simp [h]
variable [Infinite K] [Fintype σ]
theorem polynomial_profile (ord : MonomialOrder σ) (mod : RationalModel φ)
    (M V : Submodule K (MvPolynomial σ K)) [Module.Finite K M] [Module.Finite K V]
    (one : (1:MvPolynomial σ K) ∈ M) (vars : ∀ i, «X» i ∈ M)
    (hv : V ≠ ⊥) (en : enlarge V ≤ M)
    (growth : Growth (Rk (M.map φ.toLinearMap)) (Fintype.card σ)) :
    ∃ (c : L) (p : Profile (M.map φ.toLinearMap) (scaled φ (enlarge V) c) (Fintype.card σ)),
      c ≠ 0 ∧ (∀ q : ℕ, finrank K V * q ^ Fintype.card σ ≤ Rk (scaled φ (enlarge V) c) q) ∧
      (∀ q : ℕ, Rk (M.map φ.toLinearMap) q = finrank K (M^q : Submodule K (MvPolynomial σ K))) ∧
      (∀ i ≤ Fintype.card σ, 0 < p.val i) := by
  obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  let c := (φ f)⁻¹
  have hc : c ≠ 0 := inv_ne_zero ((map_ne_zero_iff _ mod.injective).mpr hn)
  have h1 : (1:L) ∈ M.map φ.toLinearMap := ⟨1,one,map_one φ⟩
  have cv := mod.cover h1 (fun i => Submodule.mem_map_of_mem (vars i))
  obtain ⟨h2,hc2⟩ := normalized mod hf hn
  have : Module.Finite K (enlarge V) :=
    Submodule.finiteDimensional_of_le (K:=K) (V:=MvPolynomial σ K) en
  have : Module.Finite K (scaled φ (enlarge V) c) := by unfold scaled; infer_instance
  let s : Systems (M.map φ.toLinearMap) (scaled φ (enlarge V) c) (Fintype.card σ) :=
    ⟨h1,h2,cv,hc2,scaled_dominates hc en,growth⟩
  refine ⟨c,s.profile,hc,?_,map_rank mod.injective M,fun _ hi => s.profile.val_pos hi⟩
  exact rank_padding ord mod.injective hc V
    (fun _ h e he => scaled_mem (enlarged h he) _)
end Atlas71
end
end

/- AtlasBox71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Finset MvPolynomial
open scoped Pointwise
def Triangle (D m : ℕ) :=
  Σ z : Fin (m+1), Σ y : Fin (2*(m-z.val)+1), Fin (D-z.val-y.val+1)
instance (D m : ℕ) : Fintype (Triangle D m) := by unfold Triangle; infer_instance
theorem triangle_row {D m z : ℕ} (hd : 2*m ≤ D) (hz : z ≤ m) :
    ∑ y ∈ range (2*(m-z)+1), (D-z-y+1) = (2*(m-z)+1)*(D-m+1) := by
  let n := 2*(m-z)+1
  have hsum : ∑ y ∈ range n, (D-z-y+1) + ∑ y ∈ range n, y = n*(D-z+1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range n, (D-z+1) := by
        apply sum_congr rfl
        intro y hy
        have hy' := mem_range.mp hy
        unfold n at hy'
        omega
      _ = _ := by simp
  have hlast : ∑ y ∈ range n, y = n*(m-z) := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [sum_range_id_mul_two,mul_assoc]
    congr 1
    unfold n
    omega
  rw [hlast,show D-z+1 = D-m+1+(m-z) by omega,mul_add] at hsum
  exact Nat.add_right_cancel hsum
theorem triangle_sum (m : ℕ) :
    ∑ z ∈ range (m+1), (2*(m-z)+1) = (m+1)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
    ring
theorem triangle_card {D m : ℕ} (hd : 2*m ≤ D) :
    Fintype.card (Triangle D m) = (m+1)^2*(D-m+1) := by
  unfold Triangle
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun z => ∑ y : Fin (2*(m-z)+1), (D-z-y.val+1))]
  calc
    _ = ∑ z ∈ range (m+1), (2*(m-z)+1)*(D-m+1) := by
      apply sum_congr rfl
      intro z hz
      rw [Fin.sum_univ_eq_sum_range (fun y => D-z-y+1)]
      exact triangle_row hd (by simpa using hz)
    _ = _ := by rw [← sum_mul,triangle_sum]
variable {σ ι : Type*} [Fintype σ] (E : (Fin 3 ⊕ ι) ≃ σ)
def xSlot (i : Fin 3) := E (.inl i)
def seedSlot (i : ι) := E (.inr i)
def packExp (x y z : ℕ) (a : ι → ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => Sum.elim ![x,y,z] a (E.symm i)
@[simp] theorem pack_jet (x y z : ℕ) (a : ι → ℕ) (i : Fin 3) :
    packExp E x y z a (xSlot E i) = ![x,y,z] i := by
  change Sum.elim ![x,y,z] a (E.symm (E _)) = _
  simp
@[simp] theorem pack_seed (x y z : ℕ) (a : ι → ℕ) (i : ι) :
    packExp E x y z a (seedSlot E i) = a i := by
  change Sum.elim ![x,y,z] a (E.symm (E _)) = _
  simp
omit [Fintype σ] in
theorem exp_ext {p q : σ →₀ ℕ} (h : ∀ i, p (xSlot E i) = q (xSlot E i))
    (k : ∀ i, p (seedSlot E i) = q (seedSlot E i)) : p = q := by
  ext j
  obtain ⟨i,rfl⟩ := E.surjective j
  cases i with
  | inl i => exact h i
  | inr i => exact k i
def box (D w : ℕ) (A : ι → ℕ) : Set (σ →₀ ℕ) :=
  {e | e (xSlot E 0) + e (xSlot E 1) + e (xSlot E 2) ≤ D ∧
    e (xSlot E 1) + 2*e (xSlot E 2) ≤ w ∧ ∀ i, e (seedSlot E i) ≤ A i}
def depack {D m : ℕ} {A : ι → ℕ} (e : box E D (2*m) A) :
    Triangle D m × (∀ i, Fin (A i+1)) := by
  let a := e.val (xSlot E 0)
  let b := e.val (xSlot E 1)
  let c := e.val (xSlot E 2)
  have h : a+b+c ≤ D ∧ b+2*c ≤ 2*m := ⟨e.property.1,e.property.2.1⟩
  exact ⟨⟨⟨c,by omega⟩,⟨b,by dsimp; omega⟩,⟨a,by dsimp; omega⟩⟩,
    fun i => ⟨_,Nat.lt_succ_of_le (e.property.2.2 i)⟩⟩
theorem tri_ext {D m : ℕ} {a b : Triangle D m} (hz : a.fst.val = b.fst.val)
    (hy : a.snd.fst.val = b.snd.fst.val) (hx : a.snd.snd.val = b.snd.snd.val) : a = b := by
  rcases a with ⟨⟨z,_⟩,⟨y,_⟩,⟨x,_⟩⟩
  rcases b with ⟨⟨z',_⟩,⟨y',_⟩,⟨x',_⟩⟩
  dsimp only at hz hy hx
  subst z' y' x'
  rfl
def boxEquiv {D m : ℕ} (hd : 2*m ≤ D) (A : ι → ℕ) :
    ↥(box E D (2*m) A) ≃ (Triangle D m × (∀ i, Fin (A i+1))) where
  toFun := depack E
  invFun := by
    rintro ⟨⟨z,y,x⟩,a⟩
    refine ⟨packExp E x.val y.val z.val (fun i => (a i).val),?_⟩
    have hz := z.isLt
    have hy := y.isLt
    have hx := x.isLt
    simp only [box,Set.mem_ofPred_eq,pack_jet,pack_seed,Matrix.cons_val_zero,Matrix.cons_val_one]
    change x.val+y.val+z.val ≤ D ∧ y.val+2*z.val ≤ 2*m ∧ ∀ i, (a i).val ≤ A i
    exact ⟨by omega,by omega,fun i => Nat.le_of_lt_succ (a i).isLt⟩
  left_inv := by
    intro e
    apply Subtype.ext
    apply exp_ext E
    · intro i
      fin_cases i <;> simp [depack]
    · intro i
      simp [depack]
  right_inv := by
    rintro ⟨⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩⟩,a⟩
    apply Prod.ext
    · apply tri_ext <;> simp [depack]
    · funext i
      simp [depack]
section
variable [Fintype ι] [DecidableEq ι]
theorem box_card {D m : ℕ} (hd : 2*m ≤ D) (A : ι → ℕ)
    [Fintype (box E D (2*m) A)] :
    Fintype.card (box E D (2*m) A) = (m+1)^2*(D-m+1) * ∏ i, (A i+1) := by
  rw [Fintype.card_congr (boxEquiv E hd A),Fintype.card_prod,triangle_card hd,Fintype.card_pi]
  simp
end
omit [Fintype σ] in
theorem box_zero :
    box E 0 0 (fun _ => 0) = 0 := by
  ext p
  rw [Set.mem_zero]
  constructor
  · rintro ⟨h,_,k⟩
    apply exp_ext E
    · intro i
      fin_cases i <;> simp <;> omega
    · intro i
      simpa using k i
  · rintro rfl
    simp [box]
theorem split_cap {q x y z m D : ℕ} (hd : 2*m ≤ D)
    (ht : x+y+z ≤ q*D+D) (hw : y+2*z ≤ 2*(q*m+m)) :
    ∃ x' y' z' : ℕ, x' ≤ x ∧ y' ≤ y ∧ z' ≤ z ∧
      x'+y'+z' ≤ D ∧ y'+2*z' ≤ 2*m ∧
      (x-x')+(y-y')+(z-z') ≤ q*D ∧ y-y'+2*(z-z') ≤ 2*(q*m) := by
  have hD := Nat.mul_le_mul_left q hd
  rw [← mul_assoc,mul_comm q 2,mul_assoc] at hD
  let a := min z m
  let b := min y (2*(m-a))
  have ha : a ≤ z ∧ a ≤ m ∧ z-a ≤ q*m := by unfold a; omega
  have hb : b ≤ y ∧ b+2*a ≤ 2*m ∧ y-b+2*(z-a) ≤ 2*(q*m) := by
    unfold b a; omega
  refine ⟨min x (D-b-a),b,a,?_⟩
  omega
theorem box_powers {D m : ℕ} (hd : 2*m ≤ D) (A : ι → ℕ) (q : ℕ) :
    q • box E D (2*m) A = box E (q*D) (2*(q*m)) (fun i => q*A i) := by
  induction q with
  | zero => simp [box_zero]
  | succ q ih =>
    rw [succ_nsmul,ih]
    simp only [Nat.succ_mul q]
    ext e
    rw [Set.mem_add]
    constructor
    · rintro ⟨a,⟨ha,hb,hc⟩,b,⟨hd,he,hf⟩,rfl⟩
      simp only [box,Set.mem_ofPred_eq,Finsupp.add_apply]
      exact ⟨by omega,by omega,fun i => Nat.add_le_add (hc i) (hf i)⟩
    · rintro ⟨ht,hw,hseed⟩
      obtain ⟨x,y,z,hx,hy,hz,hm,hn,hu,hv⟩ := split_cap hd ht hw
      let b := packExp E x y z (fun i => min (e (seedSlot E i)) (A i))
      have hb : b ≤ e := by
        intro j
        obtain ⟨i,rfl⟩ := E.surjective j
        cases i with
        | inl i =>
          change b (xSlot E i) ≤ e (xSlot E i)
          fin_cases i <;> simp [b] <;> assumption
        | inr i =>
          change b (seedSlot E i) ≤ e (seedSlot E i)
          simp [b]
      refine ⟨e-b,?_,b,?_,tsub_add_cancel_of_le hb⟩
      · simp only [b,box,Set.mem_ofPred_eq,Finsupp.tsub_apply,pack_jet,pack_seed]
        refine ⟨hu,hv,?_⟩
        intro i
        have : e (seedSlot E i) ≤ q*A i + A i := hseed i
        omega
      · simp only [b,box,Set.mem_ofPred_eq,pack_jet,pack_seed]
        exact ⟨hm,hn,fun i => min_le_right _ _⟩
def boxSpace (K : Type*) [Field K] (D w : ℕ) (A : ι → ℕ) :=
  restrictSupport K (box E D w A)
variable (K : Type*) [Field K] [Fintype ι]
theorem finite_boxSpace {D m : ℕ} (hd : 2*m ≤ D) (A : ι → ℕ) :
    Module.Finite K (boxSpace E K D (2*m) A) := by
  classical
  letI := Fintype.ofEquiv _ (boxEquiv E hd A).symm
  exact Module.Finite.of_basis (basisRestrictSupport K _)
theorem boxSpace_rank {D m : ℕ} (hd : 2*m ≤ D) (A : ι → ℕ) (q : ℕ) :
    Module.finrank K ((boxSpace E K D (2*m) A)^q : Submodule K (MvPolynomial σ K)) =
      (q*m+1)^2 * (q*(D-m)+1) * ∏ i, (q*A i+1) := by
  classical
  unfold boxSpace
  rw [← restrictSupport_nsmul,box_powers E hd]
  have hD := Nat.mul_le_mul_left q hd
  rw [← mul_assoc,mul_comm q 2,mul_assoc] at hD
  letI := Fintype.ofEquiv _ (boxEquiv E hD (fun i => q*A i)).symm
  rw [Module.finrank_eq_card_basis (basisRestrictSupport K _),box_card E hD,Nat.mul_sub]
end Atlas71
end
end

/- AtlasVolume71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Finset MvPolynomial Module
theorem diff_mul_linear (f : ℕ → ℤ) (a : ℤ) (d m : ℕ) :
    (diff^[d+1] fun i : ℕ => ((i:ℤ)*a+1)*f i) m =
      ((m:ℤ)*a+1)*(diff^[d+1] f m) + (d+1:ℤ)*a*(diff^[d] f (m+1)) := by
  induction d generalizing m with
  | zero =>
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
    ring
  | succ d ih =>
    rw [Function.iterate_succ_apply',diff,ih,ih]
    simp only [Function.iterate_succ_apply',diff,Nat.cast_succ]
    ring
structure VolumeLaw (f : ℕ → ℕ) (d c : ℕ) : Prop where
  lower : ∀ q, q^d ≤ f q
  upper : Upper f d
  lead : Coeff (fun q => (f q:ℤ)) d ((d.factorial*c : ℕ) : ℤ)
variable {f : ℕ → ℕ} {d c : ℕ}
theorem VolumeLaw.growth (h : VolumeLaw f d c) : Growth f d := by
  refine ⟨h.upper,?_⟩
  rintro j rfl ⟨k,b,hb⟩
  let n := k+b+1
  have hn : b < n := by unfold n; omega
  have hp : 0 < n := by omega
  have h1 := (h.lower n).trans (hb n (by unfold n; omega))
  rw [pow_succ,mul_comm (n^j)] at h1
  exact (Nat.not_le_of_gt hn) (Nat.le_of_mul_le_mul_right h1 (pow_pos hp j))
theorem VolumeLaw.one : VolumeLaw (fun _ => 1) 0 1 := by
  exact ⟨by simp,⟨0,1,by simp⟩,⟨0,by simp⟩⟩
theorem VolumeLaw.mul (h : VolumeLaw f d c) {a : ℕ} (ha : 0 < a) :
    VolumeLaw (fun q => (q*a+1)*f q) (d+1) (a*c) := by
  constructor
  · intro q
    rw [pow_succ',← one_mul q]
    apply Nat.mul_le_mul _ (by simpa using h.lower q)
    simp only [one_mul]
    exact le_trans (Nat.le_mul_of_pos_right q ha) (Nat.le_succ _)
  · obtain ⟨k,b,hb⟩ := h.upper
    refine ⟨k+1,(a+1)*b,?_⟩
    intro q hq
    have h0 : q*a+1 ≤ (a+1)*q := by rw [add_mul,one_mul,mul_comm a q]; omega
    exact (Nat.mul_le_mul h0 (hb _ (by omega))).trans (by rw [pow_succ]; exact le_of_eq (by ring))
  · obtain ⟨k,hk⟩ := h.lead
    refine ⟨k,?_⟩
    intro q hq
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.factorial_succ]
    rw [diff_mul_linear,Function.iterate_succ_apply',diff,hk _ (by omega),hk q hq]
    push_cast
    ring
theorem VolumeLaw.prod {ι : Type*} (A : ι → ℕ) (ha : ∀ i, 0 < A i) (s : Finset ι) :
    VolumeLaw (fun q => ∏ i ∈ s, (q*A i+1)) s.card (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using VolumeLaw.one
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi] using ih.mul (ha i)
theorem VolumeLaw.box {ι : Type*} [Fintype ι] {D m : ℕ} (A : ι → ℕ)
    (ha : ∀ i, 0 < A i) (hd : 2*m ≤ D) (hm : 0 < m) :
    VolumeLaw (fun q => (q*m+1)^2 * (q*(D-m)+1) * ∏ i, (q*A i+1))
      (3 + Fintype.card ι) (m^2*(D-m)*∏ i, A i) := by
  have h : 0 < D-m := by omega
  have hh := (((VolumeLaw.prod A ha univ).mul h).mul hm).mul hm
  rw [add_comm 3]
  simpa only [pow_two,mul_assoc,Finset.card_univ,show 3 = 1+1+1 from rfl,← Nat.add_assoc] using hh
theorem Coeff.unique {f : ℕ → ℤ} {r s : ℤ} (h : Coeff f d r) (h' : Coeff f d s) : r = s := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact (hk (k+l) (by omega)).symm.trans (hl _ (by omega))
theorem quintic_monomial (a : ℕ) :
    Coeff (fun m => (a:ℤ) * m^5) 5 (120*(a:ℤ)) := by
  refine ⟨0,fun m _ => ?_⟩
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
  ring
universe uK
variable {σ ι K L : Type uK} [Field K] [Field L] [Algebra K L]
variable {A B : Submodule K L}
theorem Profile.rank_five (p : Profile A B 5) {a : ℕ} (h : ∀ m : ℕ, a*m^5 ≤ Rk B m) :
    120*(a:ℚ)/p.d 0 ≤ p.val 5 := by
  have hc : Coeff (fun m => (a:ℤ)*m^5) 5 ((120*a:ℕ):ℤ) := by
    push_cast
    exact quintic_monomial a
  simpa using p.rank_bound hc (fun m => by unfold term; exact_mod_cast h m)
variable [Fintype σ] [Fintype ι] {φ : MvPolynomial σ K →ₐ[K] L}
theorem box_law (E : (Fin 3 ⊕ ι) ≃ σ)
    (hp : Function.Injective φ) {D m : ℕ} (A : ι → ℕ)
    (ha : ∀ i, 0 < A i) (hd : 2*m ≤ D) (hm : 0 < m) :
    VolumeLaw (Rk ((boxSpace E K D (2*m) A).map φ.toLinearMap))
      (Fintype.card σ) (m^2*(D-m)*∏ i, A i) := by
  have he : Fintype.card σ = 3 + Fintype.card ι := by
    rw [← Fintype.card_congr E,Fintype.card_sum,Fintype.card_fin]
  rw [he,show Rk ((boxSpace E K D (2*m) A).map φ.toLinearMap) = _ from
    funext fun q => (map_rank hp _ q).trans (boxSpace_rank E K hd A q)]
  exact VolumeLaw.box A ha hd hm
end Atlas71
end
end

/- AtlasOrdinary71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
def standard (σ K : Type*) [Field K] := restrictTotalDegree σ K 1
theorem standard_good (σ K : Type*) [Field K] [Finite σ] : Good (standard σ K) :=
  ⟨by simp [standard,mem_restrictTotalDegree],by unfold standard;infer_instance⟩
omit [Finite σ] in
theorem standard_monomial (d : σ →₀ ℕ) (a : K) (h : d.degree ≤ n) :
    monomial d a ∈ (standard σ K)^n := by
  have hu : (1:R) ∈ standard σ K := by simp [standard,mem_restrictTotalDegree]
  induction n generalizing d with
  | zero =>
    have he := (Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero h)
    rw [he,monomial_zero',pow_zero]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  | succ n ih =>
    by_cases hx : d = 0
    · rw [hx,monomial_zero']
      exact power_inc hu (Nat.zero_le _) (by change C a ∈ standard σ K ^ 0
                                             rw [pow_zero]
                                             exact Submodule.mem_one.mpr ⟨a,rfl⟩)
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    have hl : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hg := congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
    rw [map_add,Finsupp.degree_single] at hg
    have hp := ih (d-Finsupp.single i 1) (by omega)
    have hm := Submodule.mul_mem_mul hp
      (show MvPolynomial.X i ∈ standard σ K by simp [standard,mem_restrictTotalDegree])
    rw [pow_succ]
    simpa only [MvPolynomial.X,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le hl] using hm
omit [Finite σ] in
theorem standard_pow (σ K : Type*) [Field K] (n : ℕ) :
    (standard σ K)^n = restrictTotalDegree σ K n := by
  refine le_antisymm ?_ ?_
  · simpa using power_cap (A:=standard σ K) (n:=1) le_rfl n
  · intro p hp
    rw [mem_restrictTotalDegree] at hp
    rw [as_sum p]
    apply Submodule.sum_mem
    intro d hd
    exact standard_monomial _ _ ((le_totalDegree hd).trans hp)
theorem pure_moves (I : Ideal L) (B : Submodule K L) (n m : ℕ) :
    moves (List.replicate n B) (col I) (B^m) =
      diff^[n] (fun m : ℕ => col I (B^m)) m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,moves_cons,← pow_succ,ih,ih,Function.iterate_succ_apply',diff]
variable [Infinite K]
theorem pure_symbol (I : Ideal R) (hD : Good D) (ha : Ample D) (hd : dim I ≤ n) :
    Coeff (fun m => col I (D^m)) n (symbol I (List.replicate n D)) := by
  let V : Unit → Submodule K R := fun _ => D
  have hv : Valid V := by
    refine ⟨fun _ => hD,?_⟩
    simpa [product,piece,V] using ha
  have he : ∀ A ∈ List.replicate n D, ∃ i, V i = A := by
    intro A hA
    exact ⟨(),(List.mem_replicate.mp hA).2.symm⟩
  obtain ⟨t,ht⟩ := High.uniform (symbol_fixed hv he (I:=I) (by simpa using hd))
  refine ⟨t,fun m hm => ?_⟩
  rw [← pure_moves]
  simpa [piece,V] using ht (fun _ => m) (fun _ => hm)
end Atlas71.Multi
end
end

/- AtlasAgreement71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
open Filter
theorem difference_coeff {P : Polynomial ℚ} (hd : P.natDegree ≤ n+1) :
    (Polynomial.backwardDifference 1 P).coeff n = (n+1:ℚ)*P.coeff (n+1) := by
  rcases hd.lt_or_eq with hl|he
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl,mul_zero]
    by_cases hn : n = 0
    · rw [hn] at hl
      rw [Polynomial.eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega),
        Polynomial.backwardDifference_C,Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Polynomial.natDegree_backwardDifference_le _ _).trans_lt (by omega))
  · have h := Polynomial.coeff_backwardDifference_natDegree_sub_one 1 P
    rwa [Polynomial.leadingCoeff,he,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,one_mul] at h
theorem coeff_agree {f : ℕ → ℤ} {P : Polynomial ℚ} {v : ℤ} (hd : P.natDegree ≤ n)
    (he : ∀ᶠ m : ℕ in atTop, P.eval (m:ℚ) = (f m:ℚ)) (hc : Coeff f n v) :
    (v:ℚ) = n.factorial * P.coeff n := by
  induction n generalizing P f with
  | zero =>
    obtain ⟨t,ht⟩ := hc
    obtain ⟨m,hm,h⟩ := (he.and (eventually_ge_atTop t)).exists
    have hx : f m = v := ht _ h
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),Polynomial.eval_C,hx] at hm
    simpa using hm.symm
  | succ n ih =>
    let Q := Polynomial.backwardDifference 1 P
    have hq : Q.natDegree ≤ n :=
      (Polynomial.natDegree_backwardDifference_le _ _).trans (by omega)
    have hd' : (Polynomial.taylor 1 Q).natDegree ≤ n := by rwa [Polynomial.natDegree_taylor]
    have he' : ∀ᶠ m : ℕ in atTop, (Polynomial.taylor 1 Q).eval (m:ℚ) = (diff f m:ℚ) := by
      obtain ⟨s,hs⟩ := eventually_atTop.mp he
      filter_upwards [eventually_ge_atTop s] with m hm
      rw [Polynomial.taylor_eval,Polynomial.eval_backwardDifference,add_sub_cancel_right,
        ← Nat.cast_succ,hs _ (by omega),hs m hm,diff,Int.cast_sub]
    have hv : Coeff (diff f) n v := by
      obtain ⟨k,hk⟩ := hc
      refine ⟨k,fun m hm => ?_⟩
      exact (Function.iterate_succ_apply diff n f) ▸ hk m hm
    rw [ih hd' he' hv,Polynomial.coeff_taylor_of_natDegree_le _ hq,
      show Q.coeff n = _ from difference_coeff hd,Nat.factorial_succ]
    push_cast
    ring
theorem standard_ample (σ K : Type*) [Field K] [Finite σ] :
    Ample (standard σ K) := ample_coords (standard_good _ _).1
      (fun i => by simp [standard,mem_restrictTotalDegree])
variable [Infinite K]
theorem ordinary (I : Ideal R) (hd : dim I ≤ n) :
    mixed I (List.replicate n (standard σ K)) = cost I n := by
  have h := pure_symbol I (standard_good σ K) (standard_ample σ K) hd
  apply coeff_agree hd _ h
  filter_upwards [eventually_eval_affineHilbertPolynomial I] with m hm
  rw [standard_pow,hm]
  unfold col
  rw [Int.cast_natCast]
  rfl
theorem ordinary_deg (I : Ideal R) : deg I (standard σ K) = affineDegree I :=
  (ordinary I le_rfl).trans (cost_at_dim I)
theorem replicate_mono (hl : ProperList l) (hd : dim I ≤ n + l.length)
    (hD : Good D) (hE : Good E) (hle : D ≤ E) :
    mixed I (List.replicate n D ++ l) ≤ mixed I (List.replicate n E ++ l) := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    have hh : ProperList (List.replicate n D ++ l) := by
      intro «X» h
      exact (List.mem_append.mp h).elim (ProperList.replicate hD n «X») (hl «X»)
    simp only [List.replicate_succ,List.cons_append]
    refine (mixed_mono hh (by simp;omega) hD hE hle).trans ?_
    have h' : ProperList (List.replicate n E ++ l) := by
      intro «X» h
      exact (List.mem_append.mp h).elim (ProperList.replicate hE n «X») (hl «X»)
    rw [mixed_perm (hh.cons hE) (by simp;omega) List.perm_middle.symm,
      mixed_perm (h'.cons hE) (by simp;omega) List.perm_middle.symm]
    exact ih (hl.cons hE) (by simp;omega)
theorem deg_mono (I : Ideal R) (hD : Good D) (hE : Good E) (hle : D ≤ E) :
    deg I D ≤ deg I E := by
  simpa only [deg,List.append_nil] using replicate_mono (l:=[]) (I:=I) (n:=dim I)
    (by simp [ProperList]) (by simp) hD hE hle
theorem deg_positive (hI : I ≠ ⊤) (hD : Good D) (ha : Ample D) : 0 < deg I D := by
  obtain ⟨m,hm⟩ := ha _ (standard_good σ K).2
  have h := deg_mono I (standard_good σ K) (hD.pow m) hm
  rw [ordinary_deg,deg_pow hD] at h
  by_contra! hh
  exact (not_le_of_gt (affineDegree_pos hI))
    (h.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh))
theorem coeff_up {f : ℕ → ℤ} {v : ℤ} {a : ℕ} (h : Coeff f n v) (ha : n < a) :
    Coeff f a 0 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ha
  rw [hr]
  clear hr
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  induction r with
  | zero =>
    intro m hm
    rw [Nat.add_zero,Function.iterate_succ_apply',diff,hk m hm,hk _ (by omega),sub_self]
  | succ r ih =>
    intro m hm
    rw [← Nat.add_assoc,Function.iterate_succ_apply',diff,ih m hm,ih _ (by omega),sub_self]
theorem pure_identify (hI : I ≠ ⊤) (hD : Good D) (ha : Ample D)
    {r : ℕ} (hr : 0 < r) (hc : Coeff (fun m => col I (D^m)) n r) :
    dim I = n ∧ deg I D = r := by
  rcases lt_trichotomy (dim I) n with hl|he|hg
  · have h := hc.unique (pure_symbol I hD ha hl.le)
    rw [symbol_drop (ProperList.replicate hD n) (by simpa using hl)] at h
    omega
  · refine ⟨he,?_⟩
    rw [deg,he,mixed,← hc.unique (pure_symbol I hD ha he.le),Int.cast_natCast]
  · have he := (pure_symbol I hD ha le_rfl).unique (coeff_up hc hg)
    have hp := deg_positive hI hD ha
    rw [deg,mixed,he,Int.cast_zero] at hp
    exact (lt_irrefl _ hp).elim
end Atlas71.Multi
end
end

/- IrisGeo -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (rename pderiv aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
abbrev BaseField := FractionRing (Polynomial L)
abbrev p7000 : ℕ := 2130706433
abbrev Ω := AlgebraicClosure BaseField
abbrev R := MvPolynomial (Fin 5) Ω
abbrev System := Submodule Ω R
def physicalPoint (g : Decoders) (w z : K) : Fin 5 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let U := liftPoly (g z)
  let s := ι (Polynomial.C (algebraMap K L (z-w)))
  ![ι U,ι U.derivative,ι (Polynomial.hasseDeriv 2 U),s,s^p7000]
def point (g : Decoders) (w z : K) : Fin 5 → Ω :=
  fun i => algebraMap BaseField Ω (physicalPoint g w z i)
def On (g : Decoders) (w : K) (P : Ideal R) (U : Finset K) : Prop :=
  ∀ z ∈ U, ∀ f ∈ P, aeval (point g w z) f = 0
def Packet (g : Decoders) (w : K) (U : Finset K) (h : ℕ) : Prop :=
  ∃ (r : I → K) (B V : Polynomial K) (F : Decoders) (a : ℕ),
    Chord r g U B V F a w ∧ (∀ z ∈ U, 178363 ≤ (marks r (g z)).card) ∧
    a+h = B.natDegree ∧ 250500000000000000 = U.card ∧
    Atlas71.Lift.HasLift g w U h (45478+h) (3*h)
theorem Packet.lift {g : Decoders} {w : K} {U : Finset K} {h : ℕ}
    (p : Packet g w U h) : Atlas71.Lift.HasLift g w U h (45478+h) (3*h) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hl⟩ := p
  exact hl
def slots : (Fin 3 ⊕ Fin 2) ≃ Fin 5 := finSumFinEquiv
abbrev Generic (d : ℕ) := FractionRing (MvPolynomial (Fin d) Ω)
def slotsT : (Fin 4 ⊕ Fin 1) ≃ Fin 5 := finSumFinEquiv
def slotsS : (Fin 4 ⊕ Fin 1) ≃ Fin 5 := slotsT.trans (Equiv.swap 3 4)
def «Y» : System := boxSpace slots Ω 88024 28896 ![0,0]
def S : System := boxSpace slots Ω 0 0 ![1,0]
def T : System := boxSpace slots Ω 0 0 ![0,1]
def jetIdeal (P : Ideal R) : Ideal (MvPolynomial (Fin 3) Ω) :=
  P.comap (rename (xSlot slots) : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
def seedIdeal (P : Ideal R) : Ideal (MvPolynomial (Fin 2) Ω) :=
  P.comap (rename (seedSlot slots) : MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
def Nonconstant (P : Ideal R) (i : Fin 5) : Prop := ∀ a : Ω, MvPolynomial.X i - MvPolynomial.C a ∉ P
def OneLight (P : Ideal R) : Prop :=
  ∃ f ∈ P, pderiv 3 f ∉ P ∨ pderiv 4 f ∉ P
def TwoLight (P : Ideal R) : Prop :=
  ∃ f ∈ P, ∃ g ∈ P, pderiv 3 f*pderiv 4 g-pderiv 4 f*pderiv 3 g ∉ P
structure Parent (P : Ideal R) (axis : Bool) : Prop where
  prime : P.IsPrime
  size : dim P = 3
  seeds : seedIdeal P = ⊥
  value : Nonconstant P 0
  jets : dim (jetIdeal P) = if axis then 3 else 2
  light : if axis then TwoLight P else OneLight P
structure Surface (C : Ideal R) : Prop where
  prime : C.IsPrime
  size : dim C = 2
  seeds : seedIdeal C = ⊥
  value : Nonconstant C 0
  light : TwoLight C
structure Line (L : Ideal R) : Prop where
  prime : L.IsPrime
  size : dim L = 1
  value : Nonconstant L 0
  seed : Nonconstant L 3
  other : Nonconstant L 4
  light : TwoLight L
def degreeG (P : Ideal R) := mixed P [«Y»,S,T] / 88024
def degreeI (P : Ideal R) := mixed P [«Y»,«Y»,S] / 88024^2
def degreeJ (P : Ideal R) := mixed P [«Y»,«Y»,T] / 88024^2
def surfaceN (C : Ideal R) := mixed C [S,T]
def surfaceH (C : Ideal R) := mixed C [«Y»,S] / 88024
def surfaceJ (C : Ideal R) := mixed C [«Y»,T] / 88024
def lineN (L : Ideal R) := mixed L [S]
def lineR (L : Ideal R) := mixed L [T]
def lineH (L : Ideal R) := mixed L [«Y»] / 88024
end Iris71.Geo
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGeneral71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {W : Type*} [AddCommGroup W] [Module K W]
def General (K : Type*) [Field K] {W : Type*} [AddCommGroup W] [Module K W] (p : W → Prop) :=
  ∃ s : Set (Submodule K W), s.Finite ∧ (∀ t ∈ s, t ≠ ⊤) ∧ ∀ x, (∀ t ∈ s, x ∉ t) → p x
variable {p q : W → Prop}
theorem General.and (hp : General K p) (hq : General K q) : General K (fun x => p x ∧ q x) := by
  obtain ⟨s,hs,hu,h⟩ := hp
  obtain ⟨t,ht,hv,g⟩ := hq
  refine ⟨s∪t,hs.union ht,fun a ha => ha.elim (hu _) (hv _),fun x hx => ?_⟩
  exact ⟨h x (fun t ht => hx t (.inl ht)),g x (fun t ht => hx t (.inr ht))⟩
theorem General.imp (hp : General K p) (h : ∀ x, p x → q x) : General K q := by
  obtain ⟨s,hs,hu,g⟩ := hp
  exact ⟨s,hs,hu,fun x hx => h x (g x hx)⟩
theorem General.choose [Infinite K] (hp : General K p) : ∃ x, p x := by
  obtain ⟨s,hs,hu,g⟩ := hp
  have : Finite s := hs.to_subtype
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun a : s => a.val) (fun a => hu _ a.property)
  exact ⟨x,g x (fun t ht => hx ⟨t,ht⟩)⟩
theorem General.avoid (U : Submodule K W) (hu : U ≠ ⊤) :
    General K (fun x => x ∉ U) :=
  ⟨{U},Set.finite_singleton _,by simpa,fun x hx => hx _ rfl⟩
section
variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
theorem general_avoid (ρ : W →ₗ[K] R) (h : ∀ m : M, (∀ b, ρ b • m = 0) → m = 0) :
    General K (fun b => ∀ m : M, ρ b • m = 0 → m = 0) := by
  let T := associatedPrimes R M
  have : Finite T := (associatedPrimes.finite R M).to_subtype
  let bad : T → Submodule K W := fun P => (P.val.restrictScalars K).comap ρ
  refine ⟨Set.range bad,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨P,rfl⟩ hp
    obtain ⟨prime,x,hx⟩ := isAssociatedPrime_iff.mp P.property
    have hx0 : x = 0 := by
      apply h
      intro b
      have h1 : ρ b ∈ P.val := show b ∈ bad P by simp [hp]
      simpa [hx,Submodule.mem_colon_singleton] using h1
    exact prime.ne_top (by simp [hx,hx0])
  · intro b hb m hm
    by_contra hne
    have h1 : ρ b ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      exact ⟨m,hne,hm⟩
    obtain ⟨P,hP,h'⟩ := Set.mem_iUnion₂.mp h1
    exact hb _ ⟨⟨P,hP⟩,rfl⟩ h'
theorem general_sub (ρ : W →ₗ[K] R) (S : Submodule R M)
    (h : ∀ m : M, (∀ b, ρ b • m ∈ S) → m ∈ S) :
    General K (fun b => ∀ m : M, ρ b • m ∈ S → m ∈ S) := by
  have ht : ∀ m : M ⧸ S, (∀ b, ρ b • m = 0) → m = 0 := by
    intro m hm
    obtain ⟨f,rfl⟩ := S.mkQ_surjective m
    simp only [Submodule.mkQ_apply,← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero] at hm ⊢
    exact h f hm
  apply (general_avoid ρ ht).imp
  intro b reg m hm
  have h0 := reg (Submodule.Quotient.mk m)
  simpa only [Submodule.Quotient.mk_eq_zero] using
    h0 (by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hm)
theorem general_inside {K R W M : Type*} [Field K]
    [CommRing R] [IsNoetherianRing R] [Algebra K R]
    [AddCommGroup W] [Module K W] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (ρ : W →ₗ[K] R) (T S : Submodule R M)
    (h : ∀ m ∈ T, (∀ b, ρ b • m ∈ S) → m ∈ S) :
    General K (fun b : W => ∀ m ∈ T, ρ b • m ∈ S → m ∈ S) := by
  let U := S.submoduleOf T
  have ht : ∀ m : T, (∀ b, ρ b • m ∈ U) → m ∈ U := fun m => h m.val m.property
  exact (general_sub ρ U ht).imp (fun _ reg m hm => reg ⟨m,hm⟩)
set_option backward.isDefEq.respectTransparency false in
theorem Family.general (S : Family V B) [∀ i, Module.Finite K (V i)] [Module.Finite K B] (i : ι) :
    General K (fun b : V i => ∃ n : ℕ, ∀ d : G ι, n ≤ d i → ∀ x ∈ sheet V B d,
      b.val*x ∈ S.sub (d+unitAt i) → x ∈ S.sub d) := by
  have := noetherian_rees V
  have := moduleM_finite V B
  have := isNoetherian_of_fg_of_noetherian (moduleM V B) (Submodule.FG.of_finite)
  obtain ⟨n,hc⟩ := S.saturation i
  let T := high V B i (n+1)
  have ht : ∀ m ∈ T, (∀ b, lin V i b • m ∈ S.lift) → m ∈ S.lift := by
    intro f hf h d
    by_cases hd : d i < n+1
    · have hz : f.val.coeff d ∈ tailSpace K L i (n+1) d := hf d
      simp [tailSpace,hd] at hz
      rw [hz]
      exact Submodule.zero_mem _
    apply hc d (by omega) _ (sheet_coeff f d)
    intro b hb
    have H : (lin V i ⟨b,hb⟩ • f).val.coeff (unitAt i+d) ∈ S.sub (unitAt i+d) :=
      h ⟨b,hb⟩ (unitAt i+d)
    rw [lin_at,mul_comm,add_comm] at H
    exact H
  apply (general_inside (M:=↥(moduleM V B)) (lin V i) T S.lift ht).imp
  intro b reg
  refine ⟨n+1,?_⟩
  intro d hd x hx hbx
  let f : moduleM V B := ⟨single d x,sheet_mem hx⟩
  have hf : f ∈ T := by
    apply single_system (U:=tailSpace K L i (n+1))
    simp [tailSpace,not_lt_of_ge hd]
  have h0 : lin V i b • f ∈ S.lift := by
    change ∀ u, (single (unitAt i) b.val * single d x : RingM ι L).coeff u ∈ S.sub u
    rw [single_mul_single]
    apply single_system
    rwa [add_comm]
  have h1 := reg f hf h0
  have h2 : (single d x : RingM ι L).coeff d ∈ S.sub d := h1 d
  rwa [coeff_single,Finsupp.single_eq_same] at h2
end
end Atlas71.Multi
end
end

/- AtlasPencil71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def pencil (A B : Submodule K L) (t : Bool) := if t then B else A
def pair (i j : ℕ) (t : Bool) := if t then j else i
def cell (A B : Submodule K L) (i j : ℕ) := A^i * B^j
instance (A B : Submodule K L) [hA : Module.Finite K A] [hB : Module.Finite K B] (t : Bool) :
    Module.Finite K (pencil A B t) := by cases t; exact hA; exact hB
instance (A B : Submodule K L) [hA : Module.Finite K A] [hB : Module.Finite K B] (i j : ℕ) :
    Module.Finite K (cell A B i j) := by
  exact Module.Finite.iff_fg.mpr (((Module.Finite.iff_fg.mp hA).pow i).mul
    ((Module.Finite.iff_fg.mp hB).pow j))
theorem piece_pair (A B : Submodule K L) (d : G Bool) :
    piece (pencil A B) d = cell A B (d false) (d true) := by
  simp [piece,pencil,cell,mul_comm]
theorem cell_inc (ha : 1 ∈ A) (h : i ≤ n) : cell A B i j ≤ cell A B n j := by
  apply Submodule.mul_le.mpr
  exact fun _ hx _ hy => Submodule.mul_mem_mul (power_inc ha h hx) hy
theorem cell_mul_left (hx : x ∈ A^n) (hy : y ∈ cell A B i j) :
    x*y ∈ cell A B (n+i) j := by
  rw [cell,pow_add,mul_assoc]
  exact Submodule.mul_mem_mul hx hy
theorem cell_mul_right (hx : x ∈ B) (hy : y ∈ cell A B i j) :
    x*y ∈ cell A B i (j+1) := by
  rw [cell,pow_succ,← mul_assoc,mul_comm x]
  exact Submodule.mul_mem_mul hy hx
theorem sheet_pair (A B : Submodule K L) (d : G Bool) :
    sheet (pencil A B) A d = cell A B (d false+1) (d true) := by
  rw [sheet,piece_pair,cell,cell,pow_succ,mul_right_comm]
def hull (B : Submodule K L) := Ideal.span (B : Set L)
theorem hull_prod (A B : Submodule K L) : hull (A*B) = hull A * hull B := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    change A*B ≤ (hull A * hull B).restrictScalars K
    exact Submodule.mul_le.mpr fun _ hx _ hy =>
      Ideal.mul_mem_mul (Ideal.subset_span hx) (Ideal.subset_span hy)
  · rw [hull,hull,Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Ideal.subset_span (Submodule.mul_mem_mul hx hy : x*y ∈ A*B)
theorem hull_pow (B : Submodule K L) (j : ℕ) : hull (B^j) = hull B ^ j := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top,Ideal.eq_top_iff_one]
    exact Ideal.subset_span (Submodule.one_le.mp (le_refl (1:Submodule K L)))
  | succ j ih => rw [pow_succ,pow_succ,hull_prod,ih]
theorem cell_mem (hx : x ∈ cell A B i j) : x ∈ hull B ^ j := by
  have hs : x ∈ hull (A^i * B^j) := Ideal.subset_span hx
  rw [hull_prod,hull_pow B] at hs
  exact Ideal.mul_le_right hs
theorem Ample.elem (ha : Ample A) (x : L) : ∃ i : ℕ, x ∈ A^i := by
  obtain ⟨i,hi⟩ := ha (Submodule.span K {x}) (Module.Finite.iff_fg.mpr ⟨{x},by simp⟩)
  exact ⟨i,hi (Submodule.subset_span rfl)⟩
theorem cell_all (ha : Ample A) (hu : 1 ∈ A) (hx : x ∈ hull B ^ j) :
    ∃ i : ℕ, x ∈ cell A B i j := by
  rw [← hull_pow] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨0,by rw [cell,pow_zero,one_mul];exact hx⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add x y _ _ h g =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨k,hk⟩ := g
    exact ⟨max i k,Submodule.add_mem _ (cell_inc hu (le_max_left _ _) hi)
      (cell_inc hu (le_max_right _ _) hk)⟩
  | smul a x _ h =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨k,hk⟩ := ha.elem a
    exact ⟨k+i,cell_mul_left hk hi⟩
end Atlas71.Multi
end
end

/- AtlasSuperficial71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def NZ (I : Ideal L) (b : L) := ∀ x, b*x ∈ I → x ∈ I
theorem NZ.colon (hb : NZ I b) : I.colon {b} = I := by
  refine le_antisymm (fun x hx => hb x ?_) Ideal.le_colon
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.mp hx
theorem NZ.pow (hb : NZ I b) (n : ℕ) : NZ I (b^n) := by
  induction n with
  | zero => intro x hx;simpa using hx
  | succ n ih =>
    intro x hx
    rw [pow_succ',mul_assoc] at hx
    exact ih _ (hb _ hx)
theorem general_NZ [IsNoetherianRing L] (h : ∃ b ∈ B, NZ I b) :
    General K (fun b : B => NZ I b.val) := by
  obtain ⟨x,hx,h⟩ := h
  exact general_sub B.subtype I (fun m hm => h _ (hm ⟨x,hx⟩))
def adic (A B : Submodule K L) (I : Ideal L) : Family (pencil A B) 1 where
  sub := fun d => sheet (pencil A B) 1 d ⊓ (I ⊔ hull B ^ (d true + 1)).restrictScalars K
  le := fun _ => inf_le_left
  mul := by
    intro d e x y hx hy
    refine ⟨sheet_mul hx hy.1,?_⟩
    have hh : y ∈ I ⊔ hull B ^ (e true + 1) := hy.2
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hh
    rw [mul_add]
    apply Submodule.add_mem_sup (Ideal.mul_mem_left I x hu)
    rw [piece_pair] at hx
    rw [Pi.add_apply,add_assoc,pow_add]
    exact Ideal.mul_mem_mul (cell_mem hx) hv
def border (A B : Submodule K L) (I : Ideal L) : Family (pencil A B) A where
  sub := fun d => sheet (pencil A B) A d ⊓ (I.restrictScalars K ⊔ piece (pencil A B) d)
  le := fun _ => inf_le_left
  mul := by
    intro d e x y hx hy
    refine ⟨sheet_mul hx hy.1,?_⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy.2
    rw [mul_add]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left I x hu) (cell_mul hx hv)
def TailAdic (I H : Ideal L) (b : L) :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ x ∈ H ^ j, b*x ∈ I ⊔ H ^ (j+2) → x ∈ I ⊔ H ^ (j+1)
def TailBorder (A B : Submodule K L) (I : Ideal L) (b : L) :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ i : ℕ, ∀ x ∈ cell A B (i+1) j,
    b*x ∈ I.restrictScalars K ⊔ cell A B i (j+1) → x ∈ I.restrictScalars K ⊔ cell A B i j
theorem pair_succ (i j : ℕ) : pair i j + unitAt true = pair i (j+1) := by
  funext t;cases t <;> simp [pair,unitAt]
variable [Module.Finite K A] [Module.Finite K B]
theorem general_adic (I : Ideal L) (ha : Ample A) (hu : 1 ∈ A) :
    General K (fun b : B => TailAdic I (hull B) b.val) := by
  have := (Good.one (K:=K) (L:=L)).2
  apply ((adic A B I).general true).imp
  rintro b ⟨n,hn⟩
  refine ⟨n,?_⟩
  intro j hj x hx hb
  obtain ⟨i,hi⟩ := cell_all ha hu hx
  have hm : x ∈ sheet (pencil A B) 1 (pair i j) := by
    rw [sheet,mul_one,piece_pair];exact hi
  have hc : b.val*x ∈ (adic A B I).sub (pair i j + unitAt true) := by
    rw [pair_succ]
    constructor
    · rw [sheet,mul_one,piece_pair]
      exact cell_mul_right (A:=A) (B:=B) (i:=i) (j:=j) b.property hi
    · change b.val*x ∈ I ⊔ hull B ^ (j+1+1)
      exact hb
  exact (hn (pair i j) hj x hm hc).2
theorem general_border (I : Ideal L) (A B : Submodule K L)
    [Module.Finite K A] [Module.Finite K B] :
    General K (fun b : B => TailBorder A B I b.val) := by
  apply ((border A B I).general true).imp
  rintro b ⟨n,hn⟩
  refine ⟨n,?_⟩
  intro j hj i x hx hb
  have hm : x ∈ sheet (pencil A B) A (pair i j) := by rw [sheet_pair];exact hx
  have hc : b.val*x ∈ (border A B I).sub (pair i j + unitAt true) := by
    rw [pair_succ]
    constructor
    · rw [sheet_pair]
      exact cell_mul_right (A:=A) (B:=B) (i:=i+1) (j:=j) b.property hx
    · rw [piece_pair]
      exact hb
  have hh := (hn (pair i j) hj x hm hc).2
  rw [piece_pair] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasAdic71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
theorem NZ.artin [IsNoetherianRing L] (hb : NZ I b) (H : Ideal L) :
    ∃ c : ℕ, ∀ m ≥ c, ∀ x, b*x ∈ I ⊔ H^m → x ∈ I ⊔ H^(m-c) := by
  let J := I ⊔ Ideal.span {b}
  obtain ⟨c,hc⟩ := Ideal.exists_pow_inf_eq_pow_smul H J
  refine ⟨c,?_⟩
  intro m hm x hx
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
  have h₁ : v ∈ J := by
    rw [show v = b*x-u by rw [← he,add_sub_cancel_left]]
    exact J.sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm _ _⟩))
      (Ideal.mem_sup_left hu)
  have h₂ : v ∈ H^m ⊓ J := ⟨hv,h₁⟩
  have hc' := hc m hm
  simp only [Ideal.smul_eq_mul,Ideal.mul_top] at hc'
  rw [hc'] at h₂
  have h₃ : v ∈ H^(m-c)*J := by
    apply (Ideal.mul_le (I:=H^(m-c)) (J:=H^c ⊓ J)).mpr
      (fun a ha y hy => Ideal.mul_mem_mul ha hy.2)
    exact h₂
  rw [show J = I ⊔ Ideal.span {b} from rfl,Ideal.mul_sup] at h₃
  obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp h₃
  obtain ⟨y,hy,rfl⟩ := Ideal.mem_mul_span_singleton.mp ht
  have h₄ : b*(x-y) ∈ I := by
    rw [mul_sub,← he,← add_assoc,mul_comm y b,add_sub_cancel_right]
    exact I.add_mem hu (Ideal.mul_le_right hw)
  simpa only [sub_add_cancel] using Submodule.add_mem_sup (hb _ h₄) hy
theorem NZ.lift_adic [IsNoetherianRing L] (hb : NZ I b) (h : TailAdic I H b) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ x, b*x ∈ I ⊔ H^(j+1) → x ∈ I ⊔ H^j := by
  obtain ⟨c,hc⟩ := hb.artin H
  obtain ⟨n,hn⟩ := h
  refine ⟨n+c,?_⟩
  intro j hj x hx
  have h₀ := hc (j+1) (by omega) x hx
  suffices ∀ k, n ≤ k → k ≤ j → x ∈ I ⊔ H^k → x ∈ I ⊔ H^j from
    this n le_rfl (by omega) ((sup_le_sup_left (Ideal.pow_le_pow_right (by omega : n ≤ j+1-c)) I) h₀)
  intro k hk hkj
  induction hkj using Nat.decreasingInduction with
  | self => exact id
  | of_succ k hkj ih =>
    intro hh
    apply ih (by omega)
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hh
    have h₁ : b*v ∈ I ⊔ H^(k+2) := by
      rw [mul_add] at hx
      rw [show b*v = (b*u+b*v) - b*u by rw [add_sub_cancel_left]]
      exact Submodule.sub_mem _ ((sup_le_sup_left (Ideal.pow_le_pow_right (by omega : k+2 ≤ j+1)) I) hx)
        (Ideal.mem_sup_left (I.mul_mem_left _ hu))
    exact Submodule.add_mem _ (Ideal.mem_sup_left hu) (hn k hk v hv h₁)
def Filtered (A B : Submodule K L) (I : Ideal L) (b : L) :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ i : ℕ, ∀ x, b*x ∈ I.restrictScalars K ⊔ cell A B i (j+1) →
    x ∈ I.restrictScalars K ⊔ cell A B i j
theorem NZ.filtered [IsNoetherianRing L] (ha : Ample A) (hu : 1 ∈ A)
    (hb : NZ I b) (h : TailAdic I (hull B) b) (ht : TailBorder A B I b) : Filtered A B I b := by
  obtain ⟨n,hn⟩ := hb.lift_adic h
  obtain ⟨r,hr⟩ := ht
  refine ⟨max n r,?_⟩
  intro j hj i x hx
  have h₀ : b*x ∈ I ⊔ hull B ^ (j+1) := by
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨u,hu,v,cell_mem hv,he⟩
  obtain ⟨u,hui,v,hv,rfl⟩ := Submodule.mem_sup.mp (hn j (by omega) x h₀)
  obtain ⟨k,hk⟩ := cell_all ha hu hv
  have hh : u+v ∈ I.restrictScalars K ⊔ cell A B (max i k) j :=
    Submodule.add_mem_sup hui (cell_inc hu (le_max_right _ _) hk)
  generalize he : max i k = m at hh
  have hle : i ≤ m := by omega
  clear he hk hv
  induction m,hle using Nat.le_induction with
  | base => exact hh
  | succ k hk ih =>
    apply ih
    obtain ⟨z,hz,w,hw,he⟩ := Submodule.mem_sup.mp hh
    rw [← he] at hx ⊢
    rw [mul_add] at hx
    have ht' : b*w ∈ I.restrictScalars K ⊔ cell A B k (j+1) := by
      rw [show b*w = (b*z+b*w) - b*z by rw [add_sub_cancel_left]]
      exact Submodule.sub_mem _ ((sup_le_sup_left (cell_inc hu hk) (I.restrictScalars K)) hx)
        (Submodule.mem_sup_left (I.mul_mem_left _ hz))
    exact Submodule.add_mem _ (Submodule.mem_sup_left hz) (hr j (by omega) k w hw ht')
theorem general_filtered [IsNoetherianRing L] (ha : Ample A) (hA : Good A)
    [Module.Finite K B] (h : ∃ b ∈ B, NZ I b) :
    General K (fun b : B => NZ I b.val ∧ Filtered A B I b.val) := by
  have := hA.2
  apply ((general_NZ h).and ((general_adic (B:=B) I ha hA.1).and (general_border I A B))).imp
  exact fun _ hh => ⟨hh.1,hh.1.filtered ha hA.1 hh.2.1 hh.2.2⟩
end Atlas71.Multi
end
end

/- AtlasResidualRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
theorem col_inj [Module.Finite K A] [Module.Finite K B]
    (hb : NZ I b) (h : ∀ x ∈ A, b*x ∈ B) :
    col I A ≤ col I B := by
  let C := B ⊓ I.restrictScalars K
  let f := LinearMap.mulLeft K b
  have he : A ⊓ C.comap f = A ⊓ I.restrictScalars K := by
    ext x
    exact ⟨fun hh => ⟨hh.1,hb x hh.2.2⟩,fun hh => ⟨hh.1,h _ hh.1,I.mul_mem_left _ hh.2⟩⟩
  have h0 := add_rank A _ C f he
  have h1 : C ⊔ A.map f ≤ B := sup_le inf_le_left (by rintro _ ⟨x,hx,rfl⟩;exact h _ hx)
  have h2 := Submodule.finrank_mono h1
  rw [col_eq,col_eq]
  unfold C at *
  omega
theorem col_diff [Module.Finite K A] [Module.Finite K B] (hb : NZ I b)
    (h : ∀ x ∈ A, b*x ∈ B) (hn : ∀ x, b*x ∈ I.restrictScalars K ⊔ B →
      x ∈ I.restrictScalars K ⊔ A) :
    col (I ⊔ Ideal.span {b}) B = col I B - col I A := by
  let C := B ⊓ I.restrictScalars K
  let f := LinearMap.mulLeft K b
  have he : A ⊓ C.comap f = A ⊓ I.restrictScalars K := by
    ext x
    exact ⟨fun hh => ⟨hh.1,hb x hh.2.2⟩,fun hh => ⟨hh.1,h _ hh.1,I.mul_mem_left _ hh.2⟩⟩
  have hq : B ⊓ (I ⊔ Ideal.span {b}).restrictScalars K = C ⊔ A.map f := by
    refine le_antisymm ?_ (sup_le (fun x hx => ⟨hx.1,Ideal.mem_sup_left hx.2⟩) ?_)
    · intro x hx
      have ht : x ∈ I ⊔ Ideal.span {b} := hx.2
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp ht
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hv
      rw [mul_comm] at eq
      have hy : b*y ∈ I.restrictScalars K ⊔ B :=
        Submodule.mem_sup.mpr ⟨-u,I.neg_mem hu,x,hx.1,by rw [← eq,neg_add_cancel_left]⟩
      obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp (hn y hy)
      rw [mul_add,← add_assoc] at eq
      refine Submodule.mem_sup.mpr ⟨u+b*w,⟨?_,I.add_mem hu (I.mul_mem_left _ hw)⟩,b*z,⟨z,hz,rfl⟩,eq⟩
      rw [show u+b*w = x-b*z by rw [← eq,add_sub_cancel_right]]
      exact B.sub_mem hx.1 (h _ hz)
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨h _ hx,Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm x b⟩)⟩
  have h0 := add_rank A _ C f he
  rw [col_eq,hq,h0,col_eq,col_eq]
  unfold C
  omega
def RankStep (A B : Submodule K L) (I J : Ideal L) :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ i, col J (cell A B i (j+1)) =
    col I (cell A B i (j+1)) - col I (cell A B i j)
theorem Filtered.rank [Module.Finite K A] [Module.Finite K B]
    (h : Filtered A B I b) (hb : NZ I b) (hm : b ∈ B) :
    RankStep A B I (I ⊔ Ideal.span {b}) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,fun j hj i => col_diff hb (fun _ hx => cell_mul_right hm hx) (hn j hj i)⟩
end Atlas71.Multi
end
end

/- AtlasSaturation71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def satChain (J : Ideal L) (b : L) : ℕ →o Ideal L where
  toFun := fun n => J.colon {b^n}
  monotone' := by
    rintro n m h x hx
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    change x ∈ J.colon {b^(n+k)}
    rw [pow_add]
    apply Submodule.mem_colon_singleton.mpr
    change x*(b^n*b^k) ∈ J
    rw [← mul_assoc]
    exact J.mul_mem_right _ (Submodule.mem_colon_singleton.mp hx : x*b^n ∈ J)
theorem sat_nz [IsNoetherianRing L] (J : Ideal L) (b : L) :
    ∃ n : ℕ, NZ (J.colon {b^n}) b := by
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian L L) (satChain J b)
  refine ⟨n,?_⟩
  intro x hx
  change x ∈ satChain J b n
  rw [hn (n+1) (by omega)]
  change x ∈ J.colon {b^(n+1)}
  apply Submodule.mem_colon_singleton.mpr
  change x*b^(n+1) ∈ J
  rw [pow_succ',← mul_assoc,mul_comm x]
  exact Submodule.mem_colon_singleton.mp hx
def HighAgree (A B : Submodule K L) (J I : Ideal L) : Prop :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ i, ∀ x ∈ cell A B i j, x ∈ I → x ∈ J
theorem HighAgree.col_eqn (h : HighAgree A B J I) (hj : J ≤ I)
    [Module.Finite K A] [Module.Finite K B] :
    ∃ n : ℕ, ∀ j ≥ n, ∀ i, col I (cell A B i j) = col J (cell A B i j) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  intro j h i
  have he : cell A B i j ⊓ I.restrictScalars K = cell A B i j ⊓ J.restrictScalars K := by
    ext x
    exact ⟨fun hx => ⟨hx.1,hn j h i _ hx.1 hx.2⟩,fun hx => ⟨hx.1,hj hx.2⟩⟩
  rw [col_eq,col_eq,he]
theorem HighAgree.avoid (h : HighAgree A B J I) (ha : Ample A)
    (hJ : J ≤ H) (hp : H.IsPrime) (hb : b ∈ B) (hn : b ∉ H) : I ≤ H := by
  obtain ⟨n,hr⟩ := h
  intro x hx
  obtain ⟨i,hi⟩ := ha.elem x
  have h₀ := hJ (hr n le_rfl i _ (Submodule.mul_mem_mul hi (B.pow_mem_pow hb n))
    (I.mul_mem_right _ hx))
  exact (hp.mem_or_mem h₀).resolve_right (fun h => hn (hp.mem_of_pow_mem n h))
theorem saturation [Infinite K] [IsNoetherianRing L] (J : Ideal L) (A B : Submodule K L)
    [Module.Finite K A] [Module.Finite K B] :
    ∃ b ∈ B, ∃ n : ℕ, NZ (J.colon {b^n}) b ∧ HighAgree A B J (J.colon {b^n}) := by
  have := (Good.one (K:=K) (L:=L)).2
  obtain ⟨b,hb,r,hr⟩ := (kernel (pencil A B) 1 J).regular true
  have hb' : b ∈ B := hb
  obtain ⟨n,hn⟩ := sat_nz J b
  refine ⟨b,hb',n,hn,r,?_⟩
  intro j hj i x hx hh
  have hm : x*b^n ∈ J := Submodule.mem_colon_singleton.mp hh
  clear hh hn
  induction n generalizing x j with
  | zero => simpa using hm
  | succ n ih =>
    have hc : b*x ∈ cell A B i (j+1) := cell_mul_right hb' hx
    have ht := ih (j+1) (by omega : r ≤ j+1) (b*x) hc (by
      rw [pow_succ',← mul_assoc,mul_comm x] at hm
      exact hm)
    have h₁ : x ∈ sheet (pencil A B) 1 (pair i j) := by
      rw [sheet,mul_one,piece_pair];exact hx
    have h₂ : b*x ∈ (kernel (pencil A B) 1 J).sub (pair i j + unitAt true) := by
      rw [pair_succ]
      refine ⟨?_,ht⟩
      rw [sheet,mul_one,piece_pair];exact hc
    exact (hr (pair i j) hj x h₁ h₂).2
end Atlas71.Multi
end
end

/- AtlasRegularCut71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
theorem NZ.dim_lt (hg : NZ I g) (hi : I ≤ J) (h : g ∈ J) (hp : J ≠ ⊤) : dim J < dim I := by
  let A := standard σ K
  let P := I ⊔ Ideal.span {g}
  have hj : P ≤ J := sup_le hi (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
  have hd := dim_anti (show I ≤ P from le_sup_left)
  suffices dim P < dim I from (dim_anti hj).trans_lt this
  by_contra! hh
  have hD : Good A := standard_good σ K
  have hs := symbol_split (ProperList.replicate hD (dim P)) (I:=I) (by simpa using hh) g
  rw [hg.colon] at hs
  have h₀ : symbol P (List.replicate (dim P) A) ≤ 0 := by unfold P at *;omega
  have hu := deg_positive (ne_top_of_le_ne_top hp hj) hD (standard_ample σ K)
  unfold deg mixed at hu
  exact (not_le_of_gt hu) (by exact_mod_cast h₀)
theorem NZ.cut_dim (hg : NZ I g) (hd : dim I ≤ n+1) : dim (I ⊔ Ideal.span {g}) ≤ n := by
  by_cases he : I ⊔ Ideal.span {g} = ⊤
  · rw [he];simp [dim]
  · have h := hg.dim_lt le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) he
    omega
theorem NZ.symbol_cut (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (hn : NZ I g) (hg : g ∈ D) :
    symbol (I ⊔ Ideal.span {g}) l ≤ symbol I (D::l) := by
  have hv := canon_valid (hl.cons hD)
  have he : ∀ A ∈ D::l, ∃ i, canon (D::l) i = A := fun _ h => canon_mem h
  have hf : ∀ A ∈ l, ∃ i, canon (D::l) i = A := fun A h => he A (by simp [h])
  let J := I ⊔ Ideal.span {g}
  have hj : I ≤ J := le_sup_left
  have h₀ := gap_moves hv hf hD hj (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)) hg
  have hh : dim J ≤ l.length := hn.cut_dim hd
  have h₁ := eval_symbol hv hf hh hD
  have h₂ := symbol_fixed hv he (I:=I) hd
  obtain ⟨d,ha,hb,hc⟩ := (h₀.both (h₁.both h₂)).use
  rw [hn.colon,hb] at ha
  rw [moves_cons] at hc
  rw [← hc]
  exact le_sub_iff_add_le.mpr ha
theorem NZ.mixed_cut (hn : NZ I g) (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (hg : g ∈ D) : mixed (I ⊔ Ideal.span {g}) l ≤ mixed I (D::l) := by
  simp only [mixed]
  exact_mod_cast hn.symbol_cut hl hd hD hg
theorem NZ.mass_zero (hn : NZ I g) (T : JetTest σ K) (hg : g ∈ T.center)
    (hi : dim I ≤ n) (ht : n ≤ dim T.center) : T.mass n I = 0 :=
  T.away (fun he => not_le_of_gt (hn.dim_lt he hg T.prime.ne_top) (hi.trans ht))
end Atlas71.Multi
end
end

/- AtlasOrbit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
structure OrbitStep (A B : Submodule K R) (I J : Ideal R) (n : ℕ) (S : List (Ideal R)) : Prop where
  dim_le : dim J ≤ n
  free : ∃ z ∈ B, NZ J z
  mono : I ≤ J
  rank : RankStep A B I J
  has : ∀ P ∈ S, P.IsPrime ∧ I ≤ P ∧ hull B ≤ P ∧ dim P = n
  globals : ∀ l : List (Submodule K R), ProperList l → l.length = n →
    ∀ D : Submodule K R, Good D → B ≤ D →
    (S.map (fun P => mixed P l)).sum + mixed J l ≤ mixed I (D::l)
  germs : ∀ (T : JetTest σ K) (t : ℕ), (∀ b ∈ B, T.order b t) →
    t * T.mass (n+1) I ≤ (S.map (T.mass n)).sum + T.mass n J
theorem orbit_step (hD : Good D) (ha : Ample D) [Module.Finite K E]
    (hd : dim I ≤ n+1) (hf : ∃ z ∈ E, NZ I z) :
    ∃ J S, OrbitStep D E I J n S := by
  have := hD.2
  obtain ⟨⟨b,hb⟩,hn,ht⟩ := (general_filtered ha hD hf).choose
  let P := I ⊔ Ideal.span {b}
  have hp : dim P ≤ n := hn.cut_dim hd
  obtain ⟨z,hz,m,hnz,hq⟩ := saturation P D E
  let J := P.colon {z^m}
  have hpj : P ≤ J := Ideal.le_colon
  have hj := (dim_anti hpj).trans hp
  let Q := P ⊔ Ideal.span {z^m}
  have hpq : P ≤ Q := le_sup_left
  obtain ⟨S,hS⟩ := weighted_cycle Q ((dim_anti hpq).trans hp)
  refine ⟨J,S,hj,⟨z,hz,hnz⟩,le_trans le_sup_left hpj,?_,?_,?_,?_⟩
  · obtain ⟨u,hu⟩ := ht.rank hn hb
    obtain ⟨v,hv⟩ := hq.col_eqn hpj
    refine ⟨u+v,fun j h i => ?_⟩
    rw [hv (j+1) (by omega),hu j (by omega)]
  · intro L hL
    obtain ⟨prime,hle,he⟩ := hS.has L hL
    have hl := hpq.trans hle
    refine ⟨prime,le_trans le_sup_left hl,Ideal.span_le.mpr ?_,he⟩
    intro x hx
    by_contra h
    have h₁ := hq.avoid ha hl prime hx h
    have h₂ : z^m ∈ L := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have h₃ := (hnz.pow m).dim_lt h₁ h₂ prime.ne_top
    exact (not_lt.mpr (hj.trans he.ge)) h₃
  · intro l hl he A hA hle
    rw [mixed_list,mixed,mixed,← Int.cast_add]
    apply Int.cast_le.mpr
    exact (add_le_add_left (hS.budget l hl he) _).trans
      ((symbol_split hl (I:=P) (by omega) (z^m)).trans
        (hn.symbol_cut hl (by omega) hA (hle hb)))
  · intro T t ho
    exact (T.cut_mass (ho b hb) hd hp).trans
      ((T.split_mass (z^m) hp).trans (add_le_add_left (hS.germs T) _))
theorem OrbitStep.end_germ {S : List (Ideal R)} (h : OrbitStep D E I J n S)
    (T : JetTest σ K) (he : hull E ≤ T.center) (ht : n ≤ dim T.center) :
    T.mass n J = 0 := by
  obtain ⟨b,hb,hn⟩ := h.free
  exact hn.mass_zero T (he (Ideal.subset_span hb)) h.dim_le ht
end Atlas71.Multi
end
end

/- AtlasMotion71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def ranks (A B : Submodule K L) (I : Ideal L) : Table := fun i j => col I (cell A B i j)
def Motion (A B : Submodule K L) (I : Ideal L) (n : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ u v : ℕ, u+v=n → ∃ k : ℕ, ∀ i j, k ≤ i → k ≤ j → delta u v (ranks A B I) i j = d v
variable {d : ℕ → ℕ}
theorem Motion.step (h : Motion A B I (n+1) d) (s : RankStep A B I J) :
    Motion A B J n (fun i => d (i+1)) := by
  intro u v he
  obtain ⟨k,hk⟩ := h u (v+1) (by omega)
  obtain ⟨r,hr⟩ := s
  have hm : ∀ i j, 0 ≤ i → r ≤ j → Atlas71.col (ranks A B I) i j = ranks A B J (i+0) (j+1) :=
    fun i j _ h => (hr j h i).symm
  refine ⟨k+r+1,?_⟩
  intro i j hi hj
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
  rw [Nat.add_comm 1 t]
  exact (delta_shift hm u v i t (Nat.zero_le _) (by omega)).symm.trans (hk i t (by omega) (by omega))
theorem Coeff_shift {f : ℕ → ℤ} {c : ℤ} (h : Coeff f n c) (a : ℕ) :
    Coeff (fun m => f (m+a)) n c := by
  obtain ⟨k,hk⟩ := h
  have hh (r m : ℕ) : diff^[r] (fun m => f (m+a)) m = diff^[r] f (m+a) := by
    induction r generalizing m with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',diff,diff,
        ih,ih,show m+1+a=m+a+1 by omega]
  exact ⟨k,fun m hm => (hh n m).trans (hk _ (by omega))⟩
theorem Motion.pure (h : Motion A B I n d) :
    ∃ j : ℕ, Coeff (fun m => col I (cell A B m j)) n (d 0) := by
  obtain ⟨k,hk⟩ := h n 0 rfl
  have hh (r m : ℕ) : diff^[r] (fun m => col I (cell A B m k)) m =
      delta r 0 (ranks A B I) m k := by
    induction r generalizing m with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply',diff,delta_succ,row,ih,ih]
  exact ⟨k,k,fun m hm => (hh n m).trans (hk _ _ hm le_rfl)⟩
theorem Motion.coefficient (h : Motion A B I n d)
    (hA : Good A) (ha : Ample A) [Module.Finite K B] (hf : ∃ z ∈ B, NZ I z)
    {r : ℤ} (hc : Coeff (fun m => col I (A^m)) n r) : r = d 0 := by
  obtain ⟨j,hj⟩ := h.pure
  obtain ⟨z,hz,hn⟩ := hf
  have := hA.2
  refine le_antisymm (hc.compare hj ⟨0,?_⟩) ?_
  · intro m _
    have := (hA.pow m).2
    exact col_inj (hn.pow j) (fun x hx => by rw [mul_comm]; exact Submodule.mul_mem_mul hx (B.pow_mem_pow hz j))
  · obtain ⟨a,ha'⟩ := ha (B^j) (Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=B)).pow _))
    refine hj.compare (Coeff_shift hc a) ⟨0,?_⟩
    intro m _
    have := (hA.pow (m+a)).2
    have ht : cell A B m j ≤ A^(m+a) := by
      rw [pow_add]
      exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul hx (ha' hy)
    unfold col
    exact_mod_cast Submodule.finrank_mono
      (Submodule.map_mono (f:=(Ideal.Quotient.mkₐ K I).toLinearMap) ht)
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
theorem Motion.identity (h : Motion D E I n d)
    (hD : Good D) (ha : Ample D) [Module.Finite K E] (hf : ∃ z ∈ E, NZ I z)
    (hd : dim I ≤ n) (hp : 0 < d 0) : dim I = n ∧ deg I D = d 0 := by
  have hc := pure_symbol I hD ha hd
  have he := h.coefficient hD ha hf hc
  rw [he] at hc
  have hi : I ≠ ⊤ := by
    rintro rfl
    have he' : Coeff (fun m => col (⊤ : Ideal R) (D^m)) n 0 := by
      have h0 (m : ℕ) : col (⊤ : Ideal R) (D^m) = 0 := by
        have := (hD.pow m).2
        rw [col_eq,Submodule.restrictScalars_top,inf_top_eq,sub_self]
      have hh (r m : ℕ) : diff^[r] (fun m => col (⊤ : Ideal R) (D^m)) m = 0 := by
        induction r generalizing m with
        | zero => exact h0 m
        | succ r ih => rw [Function.iterate_succ_apply',diff,ih,ih,sub_self]
      exact ⟨0,fun m _ => hh n m⟩
    have := hc.unique he'
    omega
  exact pure_identify hi hD ha hp hc
end Atlas71.Multi
end
end

/- AtlasInitial71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
universe uK
variable {σ K L : Type uK} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L} {c : L} {n : ℕ}
theorem scaled_prod (A B : Submodule K R) (φ : R →ₐ[K] L) (a b : L) :
    scaled φ A a * scaled φ B b = scaled φ (A*B) (a*b) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    change a*φ x*(b*φ y) ∈ _
    rw [mul_mul_mul_comm,← map_mul]
    exact scaled_mem (Submodule.mul_mem_mul hx hy) _
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    apply Submodule.mul_induction_on (C:=fun x => a*b*φ x ∈ scaled φ A a * scaled φ B b) hx
    · intro x hx y hy
      change a*b*φ (x*y) ∈ _
      rw [map_mul,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (scaled_mem hx _) (scaled_mem hy _)
    · intro x y hx hy
      rw [map_add,mul_add]; exact Submodule.add_mem _ hx hy
theorem scaled_zero (φ : R →ₐ[K] L) : scaled φ 1 1 = 1 := by
  refine le_antisymm ?_ (Submodule.one_le.mpr ?_)
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hx
    change 1*φ (algebraMap K R a) ∈ _
    rw [one_mul,AlgHom.commutes]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  · simpa only [map_one,one_mul] using
      (scaled_mem (φ:=φ) (Submodule.one_le.mp (le_refl (1:Submodule K R))) 1)
theorem scaled_pow (φ : R →ₐ[K] L) (A : Submodule K R) (c : L) (m : ℕ) :
    (scaled φ A c)^m = scaled φ (A^m) (c^m) := by
  induction m with
  | zero => simp only [pow_zero,scaled_zero]
  | succ m ih => rw [pow_succ,ih,scaled_prod,pow_succ,pow_succ]
theorem scaled_plain (φ : R →ₐ[K] L) (A : Submodule K R) :
    scaled φ A 1 = A.map φ.toLinearMap := by simp [scaled]
theorem scaled_table (hm : RationalModel φ) (hc : c ≠ 0)
    (A B : Submodule K R) [Module.Finite K A] [Module.Finite K B] :
    H (A.map φ.toLinearMap) (scaled φ B c) = ranks A B ⊥ := by
  funext i j
  have he : Atlas71.cell (A.map φ.toLinearMap) (scaled φ B c) (i,j) =
      scaled φ (cell A B i j) (c^j) := by
    change (A.map φ.toLinearMap)^i * (scaled φ B c)^j = _
    rw [← scaled_plain,scaled_pow,scaled_pow,scaled_prod,one_pow,one_mul,cell]
  rw [H,Hilb,he,scaled_rank hm.injective _ (pow_ne_zero _ hc),ranks,col_eq,
    Submodule.restrictScalars_bot,inf_bot_eq]
  simp
theorem scaled_motion (hm : RationalModel φ) (hc : c ≠ 0)
    [Module.Finite K A] [Module.Finite K B]
    (p : Atlas71.Profile (A.map φ.toLinearMap) (scaled φ B c) n) : Motion A B ⊥ n p.d := by
  intro u v h
  obtain ⟨k,hk⟩ := p.degree u v h
  rw [scaled_table hm hc A B] at hk
  exact ⟨k,fun i j hi hj => hk i j (by omega) (fun _ => hi) (fun _ => hj)⟩
end Atlas71.Multi
end
end

/- AtlasPowerCol71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
theorem col_div [Module.Finite K A] [Module.Finite K B]
    (h : ∀ x ∈ A, b*x ∈ B) (hn : ∀ x, b*x ∈ I.restrictScalars K ⊔ B →
      x ∈ (I.colon {b}).restrictScalars K ⊔ A) :
    col (I ⊔ Ideal.span {b}) B = col I B - col (I.colon {b}) A := by
  let C := B ⊓ I.restrictScalars K
  let f := LinearMap.mulLeft K b
  have hiff (x : L) : b*x ∈ I ↔ x ∈ I.colon {b} := by
    rw [mul_comm,Submodule.mem_colon_singleton];rfl
  have he : A ⊓ C.comap f = A ⊓ (I.colon {b}).restrictScalars K := by
    ext x
    exact ⟨fun hh => ⟨hh.1,(hiff x).mp hh.2.2⟩,fun hh => ⟨hh.1,h _ hh.1,(hiff x).mpr hh.2⟩⟩
  have hq : B ⊓ (I ⊔ Ideal.span {b}).restrictScalars K = C ⊔ A.map f := by
    refine le_antisymm ?_ (sup_le (fun x hx => ⟨hx.1,Ideal.mem_sup_left hx.2⟩) ?_)
    · intro x hx
      have ht : x ∈ I ⊔ Ideal.span {b} := hx.2
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp ht
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hv
      rw [mul_comm] at eq
      have hy : b*y ∈ I.restrictScalars K ⊔ B :=
        Submodule.mem_sup.mpr ⟨-u,I.neg_mem hu,x,hx.1,by rw [← eq,neg_add_cancel_left]⟩
      obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp (hn y hy)
      rw [mul_add,← add_assoc] at eq
      refine Submodule.mem_sup.mpr ⟨u+b*w,⟨?_,I.add_mem hu ((hiff w).mpr hw)⟩,b*z,⟨z,hz,rfl⟩,eq⟩
      rw [show u+b*w = x-b*z by rw [← eq,add_sub_cancel_right]]
      exact B.sub_mem hx.1 (h _ hz)
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨h _ hx,Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm x b⟩)⟩
  have h0 := add_rank A _ C f he
  rw [col_eq,hq,h0,col_eq,col_eq]
  unfold C
  omega
theorem col_mono [Module.Finite K B] (I : Ideal L) (h : A ≤ B) :
    col I A ≤ col I B := by
  unfold col
  exact_mod_cast Submodule.finrank_mono
    (Submodule.map_mono (f:=(Ideal.Quotient.mkₐ K I).toLinearMap) h)
theorem col_le [Module.Finite K A] (h : I ≤ J) : col J A ≤ col I A := by
  rw [col_eq,col_eq]
  have hp : A ⊓ I.restrictScalars K ≤ A ⊓ J.restrictScalars K :=
    inf_le_inf_left _ (fun _ hx => h hx)
  have := Submodule.finrank_mono hp
  omega
theorem col_power [Module.Finite K A] (b : L) (h : ∀ x, b*x ∈ A → x ∈ A) (r : ℕ) :
    col (Ideal.span {b^r}) A ≤ (r:ℤ) * col (Ideal.span {b}) A := by
  induction r with
  | zero =>
    rw [pow_zero,Ideal.span_singleton_one,col_eq,Submodule.restrictScalars_top,inf_top_eq]
    simp
  | succ r ih =>
    let I := Ideal.span {b^(r+1)}
    let D := A.comap (LinearMap.mulLeft K b)
    have hd : D ≤ A := fun x hx => h x hx
    have : Module.Finite K D := Submodule.finiteDimensional_of_le hd
    have hl : Ideal.span {b^r} ≤ I.colon {b} := by
      apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      apply Submodule.mem_colon_singleton.mpr
      change b^r*b ∈ I
      rw [← pow_succ]
      exact Ideal.mem_span_singleton_self _
    have hi : I ≤ Ideal.span {b} := by
      apply Ideal.span_le.mpr
      exact Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton'.mpr ⟨b^r,(pow_succ _ _).symm⟩)
    have hn : ∀ x, b*x ∈ I.restrictScalars K ⊔ A → x ∈ (I.colon {b}).restrictScalars K ⊔ D := by
      intro x hx
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp hx
      obtain ⟨y,hy⟩ := Ideal.mem_span_singleton'.mp (hi hu)
      refine Submodule.mem_sup.mpr ⟨y,Submodule.mem_colon_singleton.mpr (hy.symm ▸ hu : y*b ∈ I),
        x-y,?_,add_sub_cancel _ _⟩
      change b*(x-y) ∈ A
      rw [mul_sub,mul_comm b y,hy,← eq,add_sub_cancel_left]
      exact hv
    have he := col_div (b:=b) (I:=I) (B:=A) (A:=D) (fun _ hx => hx) hn
    rw [sup_eq_right.mpr hi] at he
    have hh := ((col_mono (I.colon {b}) hd).trans (col_le hl)).trans ih
    rw [Nat.cast_succ,add_mul,one_mul]
    change col I A ≤ _
    omega
end Atlas71.Multi
end
end

/- AtlasTower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
theorem Ample.inc (ha : Ample A) (h : A ≤ B) : Ample B := by
  intro D hd
  obtain ⟨n,hn⟩ := ha D hd
  refine ⟨n,hn.trans ?_⟩
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (ih hx) (h hy)
theorem le_prod (hB : 1 ∈ B) : A ≤ A*B := fun _ hx => by
  simpa only [mul_one] using Submodule.mul_mem_mul hx hB
theorem pencil_good (ha : Ample A) (hA : Good A) (hB : Good B) : Valid (pencil A B) := by
  refine ⟨?_,ha.inc ?_⟩
  · intro t;cases t; exact hA;exact hB
  · rw [product,piece_pair,cell,pow_one,pow_one]
    exact le_prod hB.1
theorem cell_moves (A B : Submodule K L) (I : Ideal L) (u v i j : ℕ) :
    moves (List.replicate v B ++ List.replicate u A) (col I) (cell A B i j) =
    delta u v (ranks A B I) i j := by
  induction v generalizing i j with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    induction u generalizing i with
    | zero => rfl
    | succ u ih =>
      rw [List.replicate_succ,moves_cons,show cell A B i j * A = cell A B (i+1) j
        by rw [cell,cell,pow_succ,mul_right_comm],ih,ih,delta_succ,row]
  | succ v ih =>
    rw [List.replicate_succ,List.cons_append,moves_cons,
      show cell A B i j * B = cell A B i (j+1) by rw [cell,cell,pow_succ,mul_assoc],ih,ih]
    unfold delta
    rw [Function.iterate_succ_apply' Atlas71.col,commute.iterate_left u]
    rfl
theorem diff_cell (A B : Submodule K L) (I : Ideal L) (n i j : ℕ) :
    moves (List.replicate n A) (col I) (cell A B i j) =
    diff^[n] (fun m => col I (cell A B m j)) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,moves_cons,show cell A B i j * A = cell A B (i+1) j
      by rw [cell,cell,pow_succ,mul_right_comm],ih,ih,Function.iterate_succ_apply',diff]
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
theorem on_pair (ha : Ample D) (hD : Good D) (hE : Good E)
    (hl : ∀ A ∈ l, A = D ∨ A = E) (hd : dim I ≤ l.length) :
    ∃ k : ℕ, ∀ i j, k ≤ i → k ≤ j → moves l (col I) (cell D E i j) = symbol I l := by
  have he : ∀ A ∈ l, ∃ t, pencil D E t = A := by
    intro A h
    exact (hl _ h).elim (fun h' => ⟨false,h'.symm⟩) (fun h' => ⟨true,h'.symm⟩)
  obtain ⟨k,hk⟩ := High.uniform (symbol_fixed (pencil_good ha hD hE) he hd)
  refine ⟨k,fun i j hi hj => ?_⟩
  have hh := hk (pair i j) (by intro t;cases t;exact hi;exact hj)
  rw [piece_pair] at hh
  exact hh
theorem symbol_pair (ha : Ample D) (hD : Good D) (hE : Good E)
    {u v : ℕ} (hd : dim I ≤ u+v) :
    ∃ k : ℕ, ∀ i j, k ≤ i → k ≤ j →
      delta u v (ranks D E I) i j =
      symbol I (List.replicate v E ++ List.replicate u D) := by
  simp_rw [← cell_moves]
  apply on_pair ha hD hE _ (by simp;omega)
  intro A h
  rcases List.mem_append.mp h with hl|hr
  · exact .inr (List.mem_replicate.mp hl).2
  · exact .inl (List.mem_replicate.mp hr).2
end Atlas71.Multi
end
end

/- AtlasCapSymbol71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def Sharp (A B : Submodule K L) (b : L) :=
  b ∈ B ∧ b ≠ 0 ∧ ∀ i j x, b^j*x ∈ cell A B i j → x ∈ A^i
theorem Sharp.trim (hs : Sharp A B b) (hu : 1 ∈ B) (i : ℕ)
    (x : L) (hx : b*x ∈ A^i) : x ∈ A^i := by
  apply hs.2.2 i 1 x
  rw [pow_one,cell,pow_one]
  exact le_prod hu hx
theorem Sharp.cap (hs : Sharp A B b) [IsDomain L] (ha : Ample A) (hA : Good A)
    (hB : Good B) (j : ℕ) :
    ∃ c : ℕ, ∀ i, col (⊥ : Ideal L) (cell A B i j) - col ⊥ (A^i) ≤
      (j:ℤ)*col (Ideal.span {b}) (A^(i+c)) := by
  have := hA.2
  have := hB.2
  obtain ⟨c,hc⟩ := ha _ (hB.pow j).2
  refine ⟨c,fun i => ?_⟩
  have := (hA.pow i).2
  have := (hA.pow (i+c)).2
  have hn : NZ ⊥ (b^j) := fun x h => (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hs.2.1)
  have ht : ∀ x ∈ A^i, b^j*x ∈ cell A B i j := by
    intro x hx;rw [mul_comm]
    exact Submodule.mul_mem_mul hx (B.pow_mem_pow hs.1 j)
  have he := col_diff hn ht (by
    simp only [Submodule.restrictScalars_bot,bot_sup_eq]
    exact hs.2.2 i j)
  rw [bot_sup_eq] at he
  rw [← he]
  refine (col_mono _ ?_).trans (col_power b (hs.trim hB.1 (i+c)) j)
  rw [pow_add]
  exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul hx (hc hy)
theorem scale_coeff {f : ℕ → ℤ} {r : ℤ} (h : Coeff f n r) (a : ℤ) :
    Coeff (fun m => a*f m) n (a*r) := by
  obtain ⟨k,hk⟩ := h
  have he (u m : ℕ) : diff^[u] (fun m => a*f m) m = a*diff^[u] f m := by
    induction u generalizing m with
    | zero => rfl
    | succ u ih => rw [Function.iterate_succ_apply',diff,ih,ih,
        Function.iterate_succ_apply',diff,mul_sub]
  exact ⟨k,fun m hm => (he _ _).trans (congrArg _ (hk _ hm))⟩
theorem cell_jump (A B : Submodule K L) (I : Ideal L) (n k r : ℕ) {s : ℤ}
    (h : ∀ i j, k ≤ i → k ≤ j → moves (B::List.replicate n A) (col I) (cell A B i j) = s) :
    Coeff (fun m => col I (cell A B m (k+r)) - col I (cell A B m k)) n (r*s) := by
  have aux (a u i : ℕ) : diff^[u] (fun m => col I (cell A B m a) - col I (cell A B m k)) i =
      moves (List.replicate u A) (col I) (cell A B i a) -
      moves (List.replicate u A) (col I) (cell A B i k) := by
    rw [diff_cell,diff_cell]
    induction u generalizing i with
    | zero => rfl
    | succ u ih => simp only [Function.iterate_succ_apply',diff,ih];omega
  refine ⟨k,?_⟩
  intro i hi
  rw [aux]
  induction r with
  | zero => simp
  | succ r ih =>
    have hr := h i (k+r) hi (by omega)
    rw [moves_cons,show cell A B i (k+r) * B = cell A B i (k+r+1)
      by rw [cell,cell,pow_succ,mul_assoc]] at hr
    rw [← add_assoc,Nat.cast_succ,add_mul,one_mul]
    omega
theorem NZ.bot [IsDomain L] (h : b ≠ 0) : NZ ⊥ b :=
  fun _ hx => (mul_eq_zero.mp hx).resolve_left h
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
theorem Sharp.symbol (hs : Sharp D E g) (ha : Ample D) (hD : Good D) (hE : Good E)
    (hd : dim (⊥ : Ideal R) ≤ n+1) :
    symbol ⊥ (E::List.replicate n D) = symbol (Ideal.span {g}) (List.replicate n D) := by
  have hz := NZ.bot hs.2.1
  have hp := hz.cut_dim hd
  rw [bot_sup_eq] at hp
  refine le_antisymm ?_ ?_
  · let s := Multi.symbol (⊥ : Ideal R) (E::List.replicate n D)
    let t := Multi.symbol (Ideal.span {g}) (List.replicate n D)
    obtain ⟨k,hk⟩ := on_pair (I:=⊥) (l:=E::List.replicate n D) ha hD hE (by
      intro A h;rcases List.mem_cons.mp h with h|h
      · exact .inr h
      · exact .inl (List.mem_replicate.mp h).2) (by simpa using hd)
    have h (r : ℕ) : (r:ℤ)*s ≤ ((k+r : ℕ):ℤ)*t := by
      obtain ⟨a,ha'⟩ := hs.cap ha hD hE (k+r)
      have h₀ := cell_jump D E ⊥ n k r hk
      have h₁ := scale_coeff (Coeff_shift (pure_symbol _ hD ha hp) a) ((k+r : ℕ):ℤ)
      refine h₀.compare h₁ ⟨0,fun i _ => ?_⟩
      have := hD.2
      have := hE.2
      have hi : D^i ≤ cell D E i k := le_prod (hE.pow k).1
      exact (sub_le_sub_left (col_mono ⊥ hi) _).trans (ha' i)
    suffices s ≤ t from this
    have hq := h (((k:ℤ)*t).toNat+1)
    rw [Nat.cast_add k,add_mul (k:ℤ)] at hq
    by_contra! ht
    have h₂ := mul_le_mul_of_nonneg_left (show t+1 ≤ s by omega)
      (Nat.cast_nonneg (α:=ℤ) (((k:ℤ)*t).toNat+1))
    rw [mul_add,mul_one] at h₂
    omega
  · have hc := hz.symbol_cut (ProperList.replicate hD n) (by simpa using hd) hE hs.1
    simpa only [bot_sup_eq] using hc
end Atlas71.Multi
end
end

/- AtlasMonge71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
universe uK
variable {σ K L : Type uK} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L} {c : L} {n : ℕ}
variable [Finite σ] [Infinite K]
theorem pair_degree (hm : RationalModel φ) (ha : Ample A) (hA : Good A)
    (hB : Good B) (hx : ∀ i, MvPolynomial.X i ∈ A) (hy : ∀ i, MvPolynomial.X i ∈ B)
    {u v : ℕ} (hg : Growth (Rk (A.map φ.toLinearMap)) (u+v))
    (hd : dim (⊥ : Ideal R) ≤ u+v) :
    ∃ r : ℕ, Degree (H (A.map φ.toLinearMap) (B.map φ.toLinearMap)) u v r ∧
      mixed (⊥ : Ideal R) (List.replicate v B ++ List.replicate u A) = r := by
  have h₁ : (1:L) ∈ A.map φ.toLinearMap := ⟨1,hA.1,map_one φ⟩
  have h₂ : (1:L) ∈ B.map φ.toLinearMap := ⟨1,hB.1,map_one φ⟩
  have := hA.2
  have := hB.2
  obtain ⟨r,_,hr⟩ := degree_exists h₁ h₂
    (hm.cover h₁ (fun i => Submodule.mem_map_of_mem (hx i)))
    (hm.cover h₂ (fun i => Submodule.mem_map_of_mem (hy i))) u v hg
  refine ⟨r,hr,?_⟩
  obtain ⟨k,hk⟩ := symbol_pair ha hA hB hd
  obtain ⟨t,ht⟩ := hr
  have he := scaled_table hm one_ne_zero A B
  rw [scaled_plain] at he
  rw [he] at ht
  have h := (hk (t+k) (t+k) (by omega) (by omega)).symm.trans
    (ht _ _ (by omega) (fun _ => by omega) (fun _ => by omega))
  rw [mixed,h,Int.cast_natCast]
theorem mixed_index_gen (hm : RationalModel φ) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hy : ∀ i, MvPolynomial.X i ∈ B)
    (hg : Growth (Rk (A.map φ.toLinearMap)) (n+2))
    (hd : dim (⊥ : Ideal R) ≤ n+2) :
    mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
      mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
      mixed (⊥ : Ideal R) (B::List.replicate (n+1) A) ^ 2 := by
  have h₁ : (1:L) ∈ A.map φ.toLinearMap := ⟨1,hA.1,map_one φ⟩
  have h₂ : (1:L) ∈ B.map φ.toLinearMap := ⟨1,hB.1,map_one φ⟩
  have := hA.2
  have := hB.2
  have hf (u v : ℕ) := pair_degree hm (ample_coords hA.1 hx) hA hB hx hy (u:=u) (v:=v)
  obtain ⟨r,hr,pr⟩ := hf (u:=n+2) (v:=0) hg hd
  obtain ⟨s,hs,ps⟩ := hf (u:=n+1) (v:=1) hg hd
  obtain ⟨t,ht,pt⟩ := hf (u:=n) (v:=2) hg hd
  have he := mixed_index h₁ h₂
    (hm.cover h₁ (fun i => Submodule.mem_map_of_mem (hx i)))
    (hm.cover h₂ (fun i => Submodule.mem_map_of_mem (hy i))) n 0 hg hr hs ht
  simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] at pr ps pt ⊢
  rw [pr,pt,ps]
  exact_mod_cast he
theorem mixed_index_any (hm : RationalModel φ) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hg : Growth (Rk (A.map φ.toLinearMap)) (n+2))
    (hd : dim (⊥ : Ideal R) ≤ n+2) :
    mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
      mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
      mixed (⊥ : Ideal R) (B::List.replicate (n+1) A) ^ 2 := by
  have hy : ∀ i, MvPolynomial.X i ∈ A*B := fun i => le_prod hB.1 (hx i)
  have h := mixed_index_gen hm hA (hA.mul hB) hx hy hg hd
  have hl := ProperList.replicate hA n
  have hs : dim (⊥ : Ideal R) ≤ (A::List.replicate n A).length+1 := by simpa using hd
  have hb : dim (⊥ : Ideal R) ≤ (B::List.replicate n A).length+1 := by simpa using hd
  have ht : dim (⊥ : Ideal R) ≤ (A*B::List.replicate n A).length+1 := by simpa using hd
  simp only [List.replicate_succ] at h ⊢
  rw [mixed_mul (hl.cons (hA.mul hB)) ht hA hB,
    mixed_perm ((hl.cons (hA.mul hB)).cons hA) (by simpa using hd) (List.Perm.swap _ _ _),
    mixed_perm ((hl.cons (hA.mul hB)).cons hB) (by simpa using hd) (List.Perm.swap _ _ _),
    mixed_mul (hl.cons hA) hs hA hB,mixed_mul (hl.cons hB) hb hA hB,
    mixed_perm ((hl.cons hB).cons hA) (by simpa using hd) (List.Perm.swap _ _ _)] at h
  linarith only [h]
end Atlas71.Multi
end
end

/- AtlasBill71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
def fee (A : Submodule K R) (S : List (Ideal R)) := (S.map (fun P => deg P A)).sum
omit [Infinite K] in
theorem fee_eq {S : List (Ideal R)} (h : ∀ P ∈ S, dim P = n) (D : Submodule K R) :
    fee D S = (S.map (fun P => mixed P (List.replicate n D))).sum := by
  unfold fee
  congr 1
  apply List.map_congr_left
  intro P hP
  rw [deg,h P hP]
structure Stage (A B : Submodule K R) (I : Ideal R) (n : ℕ) (d : ℕ → ℕ) : Prop where
  good : Good A
  ample : Ample A
  finite : Module.Finite K B
  free : ∃ z ∈ B, NZ I z
  dim_le : dim I ≤ n
  motion : Motion A B I n d
  positive : ∀ i ≤ n, 0 < d i
variable {d : ℕ → ℕ}
theorem Stage.dim_deg (p : Stage D E I n d) : dim I = n ∧ deg I D = d 0 :=
  have := p.finite
  p.motion.identity p.good p.ample p.free p.dim_le (p.positive _ (Nat.zero_le _))
omit [Infinite K] in
theorem Stage.advance (p : Stage D E I (n+1) d) (hf : ∃ z ∈ E, NZ J z)
    (hd : dim J ≤ n) (h : RankStep D E I J) :
    Stage D E J n (fun i => d (i+1)) :=
  ⟨p.good,p.ample,p.finite,hf,hd,p.motion.step h,fun i hi => p.positive _ (by omega)⟩
theorem Stage.next (p : Stage D E I (n+1) d) :
    ∃ J S, OrbitStep D E I J n S ∧ Stage D E J n (fun i => d (i+1)) := by
  have := p.finite
  obtain ⟨J,S,h⟩ := orbit_step p.good p.ample p.dim_le p.free
  exact ⟨J,S,h,p.advance h.free h.dim_le h.rank⟩
theorem Stage.bill (p : Stage D E I (n+1) d) {S : List (Ideal R)}
    (q : OrbitStep D E I J n S) {M : Submodule K R} (hM : Good M) (hE : E ≤ M) :
    fee D S + (d 1:ℚ) ≤ mixed I (M::List.replicate n D) := by
  have h := q.globals _ (ProperList.replicate p.good n) (by simp) _ hM hE
  obtain ⟨hd,hj⟩ := (p.advance q.free q.dim_le q.rank).dim_deg
  rw [deg,hd] at hj
  rw [fee_eq (fun P hP => (q.has P hP).2.2.2) D,← hj]
  exact h
theorem Stage.budget (p : Stage D E I (n+1) d) {S : List (Ideal R)}
    (q : OrbitStep D E I J n S) (hE : E ≤ D) :
    fee D S ≤ (d 0:ℚ) - (d 1:ℚ) := by
  obtain ⟨hd,hu⟩ := p.dim_deg
  rw [deg,hd,List.replicate_succ] at hu
  exact le_sub_iff_add_le.mpr ((p.bill q p.good hE).trans_eq hu)
theorem Stage.initial (hD : Good D) (ha : Ample D) (he : E ≠ ⊥) [Module.Finite K E]
    (hd : dim (⊥ : Ideal R) ≤ n) (h : Motion D E ⊥ n d)
    (hp : ∀ i ≤ n, 0 < d i) : Stage D E ⊥ n d := by
  obtain ⟨b,hb,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  exact ⟨hD,ha,inferInstance,⟨b,hb,NZ.bot hn⟩,hd,h,hp⟩
end Atlas71.Multi
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasTwo71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
def IndexTwo (A : Submodule K R) (n : ℕ) :=
  ∀ B : Submodule K R, Good B →
    mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
      mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
      mixed (⊥ : Ideal R) (B::List.replicate (n+1) A) ^ 2
structure Removed (E : Submodule K R) (n : ℕ) (S : List (Ideal R)) : Prop where
  has : ∀ P ∈ S, P.IsPrime ∧ hull E ≤ P ∧ dim P = n
  localTest : ∀ (T : JetTest σ K), n ≤ dim T.center → hull E ≤ T.center →
    ∀ t, (∀ b ∈ E, T.order b t) → (t:ℚ)^2 * T.mass (n+2) ⊥ ≤ (S.map (T.mass n)).sum
variable {d : ℕ → ℕ} {M : Submodule K (MvPolynomial σ K)}
theorem Stage.second (p : Stage D E ⊥ (n+2) d) (hI : IndexTwo D n)
    (hM : Good M) (hE : E ≤ M) (h : Sharp D M g) (hg : g ∈ E)
    (hr : RankStep D E ⊥ (Ideal.span {g})) (hf : ∃ z ∈ E, NZ (Ideal.span {g}) z) :
    ∃ S, Removed E n S ∧ (d 0:ℚ)*(fee D S + (d 2:ℚ)) ≤ (d 1:ℚ)^2 := by
  have hz := NZ.bot h.2.1
  have hd := hz.cut_dim p.dim_le
  rw [bot_sup_eq] at hd
  have q := p.advance hf hd hr
  obtain ⟨J,S,hs,_⟩ := q.next
  refine ⟨S,⟨fun P hP => ⟨(hs.has P hP).1,(hs.has P hP).2.2⟩,?_⟩,?_⟩
  · intro T ht he t ho
    have h₁ := T.cut_mass (ho g hg) p.dim_le (by rwa [bot_sup_eq])
    rw [bot_sup_eq] at h₁
    have h₂ := hs.germs T t ho
    rw [hs.end_germ T he ht,add_zero] at h₂
    rw [pow_two,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans h₂
  · have h₁ := q.bill hs hM hE
    have h₂ := hz.mixed_cut ((ProperList.replicate p.good n).cons hM)
      (by simpa using p.dim_le) hM (hE hg)
    rw [bot_sup_eq] at h₂
    have h₃ := hI M hM
    have h₄ : mixed ⊥ (M::List.replicate (n+1) D) = d 1 := by
      obtain ⟨hd',hv⟩ := q.dim_deg
      rw [deg,hd',mixed] at hv
      rw [mixed,h.symbol p.ample p.good hM p.dim_le]
      exact hv
    obtain ⟨hd',hv⟩ := p.dim_deg
    rw [deg,hd'] at hv
    rw [hv,h₄] at h₃
    exact (mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg _)).trans h₃
theorem Stage.two (p : Stage D E ⊥ (n+2) d) (hI : IndexTwo D n)
    (hM : Good M) (hE : E ≤ M) (h : General K (fun b : E => Sharp D M b.val))
    (hf : ∀ b ∈ E, b ≠ 0 → ∃ z ∈ E, NZ (Ideal.span {b}) z) :
    ∃ S, Removed E n S ∧ (d 0:ℚ)*(fee D S + (d 2:ℚ)) ≤ (d 1:ℚ)^2 := by
  have := p.finite
  have := p.good.2
  obtain ⟨⟨b,hb⟩,hs,hn,ht⟩ := (h.and (general_filtered p.ample p.good p.free)).choose
  have hr := ht.rank hn hb
  rw [bot_sup_eq] at hr
  exact p.second hI hM hE hs hb hr (hf b hb hs.2.1)
end Atlas71.Multi
end
end

/- AtlasEnlarged71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Finset MvPolynomial Module
open scoped Pointwise
universe uK
variable {σ ι K L : Type uK} [Field K] [Field L] [Algebra K L]
variable (E : (Fin 3 ⊕ ι) ≃ σ)
variable {D w D' w' : ℕ} {A A' : ι → ℕ} {f g : MvPolynomial σ K}
theorem box_incl (hd : D ≤ D') (hw : w ≤ w') (ha : ∀ i, A i ≤ A' i) :
    boxSpace E K D w A ≤ boxSpace E K D' w' A' := by
  intro p h e he
  have h₁ := ((mem_restrictSupport_iff K).mp h) he
  exact ⟨le_trans h₁.1 hd,le_trans h₁.2.1 hw, fun i => le_trans (h₁.2.2 i) (ha i)⟩
theorem box_mul (hf : f ∈ boxSpace E K D w A) (hg : g ∈ boxSpace E K D' w' A') :
    f*g ∈ boxSpace E K (D+D') (w+w') (fun i => A i + A' i) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold boxSpace at *
  rw [← restrictSupport_add] at h
  apply (mem_restrictSupport_iff K).mpr
  intro e he
  obtain ⟨a,⟨h₀,h₁,h₂⟩,b,⟨k₀,k₁,k₂⟩,rfl⟩ := Set.mem_add.mp ((mem_restrictSupport_iff K).mp h he)
  simp only [box,Set.mem_ofPred_eq,Finsupp.add_apply]
  exact ⟨by omega,by omega,fun i => add_le_add (h₂ i) (k₂ i)⟩
theorem box_one : (1 : MvPolynomial σ K) ∈ boxSpace E K D w A := by
  simp [boxSpace,mem_restrictSupport_iff,box]
theorem box_X (ha : ∀ i, 0 < A i) (hd : 1 ≤ D) (hw : 2 ≤ w) (j : σ) :
    («X» j : MvPolynomial σ K) ∈ boxSpace E K D w A := by
  classical
  apply (monomial_mem_restrictSupport K).mpr
  left
  obtain ⟨i,rfl⟩ := E.surjective j
  cases i with
  | inl i =>
    fin_cases i <;> simp [box,xSlot,seedSlot] <;> omega
  | inr i =>
    simp [box,xSlot,seedSlot,Finsupp.single_apply]
    intro k
    split <;> first | exact ha _ | omega
theorem box_enlarge {V : Submodule K (MvPolynomial σ K)} (hv : V ≤ boxSpace E K D w A)
    (hd : D+3 ≤ D') (hw : w+3 ≤ w') (ha : ∀ i, A i + 1 ≤ A' i) :
    enlarge V ≤ boxSpace E K D' w' A' := by
  apply enlarge_le
  intro f hf e he
  have hb : (monomial e 1 : MvPolynomial σ K) ∈ boxSpace E K 3 3 (fun _ => 1) := by
    have h0 := he (xSlot E 0)
    have h1 := he (xSlot E 1)
    have h2 := he (xSlot E 2)
    exact (monomial_mem_restrictSupport K).mpr (.inl ⟨by omega,by omega,fun _ => he _⟩)
  exact box_incl E hd hw ha (box_mul E (hv hf) hb)
variable [Fintype σ] [Fintype ι] [Infinite K] {φ : MvPolynomial σ K →ₐ[K] L}
variable {V : Submodule K (MvPolynomial σ K)}
abbrev ambient (φ : MvPolynomial σ K →ₐ[K] L) (A : ι → ℕ) :=
  (boxSpace E K 88024 28896 (fun i => A i+1)).map φ.toLinearMap
structure Geometry (φ : MvPolynomial σ K →ₐ[K] L) (A : ι → ℕ)
    (V : Submodule K (MvPolynomial σ K)) where
  c : L
  nc : c ≠ 0
  p : Profile (ambient E φ A) (scaled φ (enlarge V) c) (Fintype.card σ)
  rank : ∀ m, finrank K V * m ^ Fintype.card σ ≤ Rk (scaled φ (enlarge V) c) m
  volume : p.d 0 = (Fintype.card σ).factorial * (14448^2*73576*∏ i, (A i + 1))
def geometry (ord : MonomialOrder σ) (mod : RationalModel φ) (hv : V ≤ boxSpace E K 88021 28892 A)
    (hn : V ≠ ⊥) : Geometry E φ A V := by
  let M := boxSpace E K 88024 28896 (fun i => A i + 1)
  have hM : Module.Finite K M := finite_boxSpace E K (m:=14448) (by decide : 2*14448 ≤ 88024) _
  have hV : Module.Finite K V := Submodule.finiteDimensional_of_le
    (hv.trans (box_incl E (by decide : 88021 ≤ 88024) (by decide : 28892 ≤ 28896)
      (A':=fun i => A i + 1) (fun i => Nat.le_succ _)))
  have hv' : enlarge V ≤ M := box_enlarge E hv (by decide) (by decide) (fun i => le_rfl)
  have law := box_law E mod.injective (fun i => A i+1) (by simp)
    (by decide : 2*14448 ≤ 88024) (by decide)
  have hp := polynomial_profile ord mod M V (box_one E)
    (box_X E (fun i => Nat.succ_pos (A i)) (by decide) (by decide)) hn hv' law.growth
  let c := hp.choose
  let p := hp.choose_spec.choose
  have hd := hp.choose_spec.choose_spec
  refine ⟨c,hd.1,p,hd.2.1,?_⟩
  exact Int.ofNat_inj.mp (Coeff.unique p.left law.lead)
theorem diff_mul_scalar (f : ℕ → ℤ) (a : ℤ) (d m : ℕ) :
    (diff^[d+1] fun i : ℕ => ((i:ℤ)*a)*f i) m =
      ((m:ℤ)*a)*(diff^[d+1] f m) + (d+1:ℤ)*a*(diff^[d] f (m+1)) := by
  induction d generalizing m with
  | zero =>
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
    ring
  | succ d ih =>
    rw [Function.iterate_succ_apply',diff,ih,ih]
    simp only [Function.iterate_succ_apply',diff,Nat.cast_succ]
    ring
theorem general_monomial (a n : ℕ) :
    Coeff (fun m => (a:ℤ) * m^n) n ((n.factorial*a:ℕ):ℤ) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k,?_⟩
    intro q hq
    rw [show (fun m : ℕ => (a:ℤ) * m^(n+1)) =
      fun m : ℕ => (m:ℤ)*1*((a:ℤ)*m^n) from funext fun m => by ring,
      diff_mul_scalar,Function.iterate_succ_apply',diff,hk _ (by omega),hk q hq,Nat.factorial_succ]
    push_cast
    ring
variable {E}
omit [Infinite K]
theorem Geometry.bound (G : Geometry E φ A V) :
    6 * (finrank K V : ℚ) / (92151602049024*∏ i, ((A i:ℚ)+1)) ≤ G.p.val (Fintype.card σ) := by
  have h := G.p.rank_bound (general_monomial (finrank K V) _)
    (fun q => by unfold term; exact_mod_cast G.rank q)
  rw [G.volume] at h
  push_cast at h
  have hp : 0 < ((Fintype.card σ).factorial:ℚ) := by exact_mod_cast Nat.factorial_pos _
  rw [mul_div_mul_left _ _ (ne_of_gt hp)] at h
  exact le_trans (le_of_eq (by field_simp; ring)) h
theorem Geometry.bound_drop (G : Geometry E φ A V) {b r : ℕ}
    (hr : r ≤ b * finrank K V) (hb : 0 < b) :
    6 * (r:ℚ) / ((b:ℚ)*92151602049024*∏ i, ((A i:ℚ)+1)) ≤ G.p.val (Fintype.card σ) := by
  refine le_trans ?_ G.bound
  rw [mul_assoc,div_mul_eq_div_div]
  have hq : (r:ℚ) ≤ (b:ℚ) * finrank K V := by exact_mod_cast hr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ (by positivity : 0 < (b:ℚ))).mpr
  linarith only [hq]
end Atlas71
end
end

/- AtlasForms71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {σ ι K : Type*} [Field K]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable {w : (σ →₀ ℕ) → ℕ}
lemma sup_weight_mul_field {F σ : Type*} [Field F] (φ : (σ →₀ ℕ) → ℕ)
    (hφ : ∀ a b, φ (a + b) = φ a + φ b) {f g : MvPolynomial σ F} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).support.sup φ = f.support.sup φ + g.support.sup φ := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
    rw [hφ]
    exact Nat.add_le_add (Finset.le_sup (f := φ) ha) (Finset.le_sup (f := φ) hb)
  · let Mf := f.support.sup φ
    let Mg := g.support.sup φ
    let fTop : MvPolynomial σ F := ∑ a ∈ f.support.filter (fun a => φ a = Mf), MvPolynomial.monomial a (f.coeff a)
    let gTop : MvPolynomial σ F := ∑ b ∈ g.support.filter (fun b => φ b = Mg), MvPolynomial.monomial b (g.coeff b)
    have hfTop_c : ∀ a, fTop.coeff a = if φ a = Mf then f.coeff a else 0 := fun a => by
      dsimp only [fTop]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      by_cases h1 : φ a = Mf
      · rw [ite_eq_left h1]
        by_cases ha : a ∈ f.support
        · rw [ite_eq_left ⟨ha, h1⟩]
        · rw [ite_eq_right (fun h => ha h.1), MvPolynomial.notMem_support_iff.mp ha]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
    have hgTop_c : ∀ b, gTop.coeff b = if φ b = Mg then g.coeff b else 0 := fun b => by
      dsimp only [gTop]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      by_cases h1 : φ b = Mg
      · rw [ite_eq_left h1]
        by_cases hb : b ∈ g.support
        · rw [ite_eq_left ⟨hb, h1⟩]
        · rw [ite_eq_right (fun h => hb h.1), MvPolynomial.notMem_support_iff.mp hb]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
    have hfTop_ne : fTop ≠ 0 := by
      obtain ⟨a0, ha0, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hf) φ
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ F => p.coeff a0) h0
      rw [hfTop_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left (by dsimp only [Mf]; rw [← Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hf)]; exact hmax.symm)] at hc
      exact MvPolynomial.mem_support_iff.mp ha0 hc
    have hgTop_ne : gTop ≠ 0 := by
      obtain ⟨b0, hb0, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hg) φ
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ F => p.coeff b0) h0
      rw [hgTop_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left (by dsimp only [Mg]; rw [← Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hg)]; exact hmax.symm)] at hc
      exact MvPolynomial.mem_support_iff.mp hb0 hc
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hfTop_ne hgTop_ne)
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul fTop gTop hm)
    have hfa1 : φ a1 = Mf := by
      by_contra hne; have := MvPolynomial.mem_support_iff.mp ha1; rw [hfTop_c, ite_eq_right hne] at this; exact this rfl
    have hgb1 : φ b1 = Mg := by
      by_contra hne; have := MvPolynomial.mem_support_iff.mp hb1; rw [hgTop_c, ite_eq_right hne] at this; exact this rfl
    have hcoeff_eq : (f * g).coeff (a1 + b1) = (fTop * gTop).coeff (a1 + b1) := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [hfTop_c, hgTop_c]
      by_cases ha : xy.1 ∈ f.support
      · by_cases hb : xy.2 ∈ g.support
        · have hleA : φ xy.1 ≤ Mf := Finset.le_sup (f := φ) ha
          have hleB : φ xy.2 ≤ Mg := Finset.le_sup (f := φ) hb
          have hsum : φ xy.1 + φ xy.2 = Mf + Mg := by
            rw [← hφ, Finset.mem_antidiagonal.mp hxy, hφ, hfa1, hgb1]
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · rw [MvPolynomial.notMem_support_iff.mp hb]; split_ifs <;> simp
      · rw [MvPolynomial.notMem_support_iff.mp ha]; split_ifs <;> simp
    have hm_fg : a1 + b1 ∈ (f * g).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_eq]; exact MvPolynomial.mem_support_iff.mp hm
    calc Mf + Mg = φ (a1 + b1) := by rw [hφ, hfa1, hgb1]
      _ ≤ (f * g).support.sup φ := Finset.le_sup (f := φ) hm_fg
def wt (w : (σ →₀ ℕ) → ℕ) (f : MvPolynomial σ K) := f.support.sup w
theorem wt_pow (hw : ∀ a b, w (a+b) = w a+w b) (hf : f ≠ 0) (n : ℕ) :
    wt w (f^n) = n*wt w f := by
  induction n with
  | zero =>
    have h0 : w 0 = 0 := by have := hw 0 0;rw [add_zero] at this;omega
    simp [wt,h0]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,← ih]
    exact sup_weight_mul_field w hw (pow_ne_zero _ hf) hf
theorem wt_max (M : Submodule K R) [Module.Finite K M] (w : (σ →₀ ℕ) → ℕ) :
    ∃ f ∈ M, ∀ g ∈ M, wt w g ≤ wt w f := by
  obtain ⟨s,hs⟩ := (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K M))
  by_cases h : s.Nonempty
  · obtain ⟨f,hf,hm⟩ := s.exists_mem_eq_sup h (wt w)
    refine ⟨f,hs ▸ Submodule.subset_span hf,?_⟩
    have he : M ≤ restrictSupport K {x | w x ≤ wt w f} := by
      rw [← hs]
      apply Submodule.span_le.mpr
      intro g hg
      apply (mem_restrictSupport_iff K).mpr
      intro e he
      exact (le_sup (f:=w) he).trans (show wt w g ≤ wt w f from hm ▸ le_sup hg)
    exact fun g hg => Finset.sup_le fun e he' => (mem_restrictSupport_iff K).mp (he hg) he'
  · rw [not_nonempty_iff_eq_empty.mp h] at hs
    simp at hs
    simp [← hs]
theorem general_wt (M : Submodule K R) [Module.Finite K M] (w : (σ →₀ ℕ) → ℕ) :
    General K (fun f : M => ∀ g ∈ M, wt w g ≤ wt w f.val) := by
  obtain ⟨f,hf,hm⟩ := wt_max M w
  by_cases h0 : wt w f = 0
  · exact ⟨∅,Set.finite_empty,by simp,fun x _ g hg => (hm g hg).trans (by rw [h0];omega)⟩
  let U := (restrictSupport K {e | w e < wt w f}).comap M.subtype
  have hu : U ≠ ⊤ := by
    intro hh
    have he : f ∈ restrictSupport K {e | w e < wt w f} := show (⟨f,hf⟩ : M) ∈ U by simp [hh]
    obtain ⟨d,hd,hd'⟩ := f.support.exists_mem_eq_sup
      (support_nonempty.mpr (fun h => h0 (by simp [h,wt]))) w
    exact (ne_of_lt (show w d < f.support.sup w from (mem_restrictSupport_iff K).mp he hd)) hd'.symm
  apply (General.avoid U hu).imp
  intro x hx g hg
  by_contra! he
  apply hx
  exact (mem_restrictSupport_iff K).mpr (fun e h => (le_sup (f:=w) h).trans_lt (he.trans_le (hm g hg)))
theorem General.finite {W : Type*} [AddCommGroup W] [Module K W]
    {p : W → ι → Prop} [Finite ι] (h : ∀ i, General K (fun x => p x i)) :
    General K (fun x => ∀ i, p x i) := by
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, General K (fun x => ∀ i ∈ s, p x i) by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Set.finite_empty,by simp,by simp⟩
  | @insert i s hi ih =>
    apply ((h i).and ih).imp
    intro x hx j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hx.1
    · exact hx.2 j hj
theorem general_nz (h : M ≠ ⊥) : General K (fun x : M => x.val ≠ 0) := by
  have hh : (⊥ : Submodule K M) ≠ ⊤ := by
    obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    intro he
    have hh : (⟨f,hf⟩ : M) ∈ (⊥ : Submodule K M) := by rw [he];trivial
    exact hn (congrArg Subtype.val (show (⟨f,hf⟩ : M) = 0 from hh))
  exact (General.avoid _ hh).imp fun x hx hm => hx (show x = 0 from Subtype.ext hm)
end Atlas71.Multi
end
end

/- AtlasRanges71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {D w m : ℕ} {A : ι → ℕ}
def jetF (a : σ →₀ ℕ) := a (xSlot E 0) + a (xSlot E 1) + a (xSlot E 2)
def idxF (a : σ →₀ ℕ) := a (xSlot E 1) + 2*a (xSlot E 2)
def seedF (i : ι) (a : σ →₀ ℕ) := a (seedSlot E i)
theorem jetF_add (x y : σ →₀ ℕ) : jetF E (x+y) = jetF E x + jetF E y := by
  simp only [jetF,Finsupp.add_apply];omega
theorem idxF_add (x y : σ →₀ ℕ) : idxF E (x+y) = idxF E x + idxF E y := by
  simp only [idxF,Finsupp.add_apply];omega
theorem seedF_add (i : ι) (x y : σ →₀ ℕ) : seedF E i (x+y) = seedF E i x + seedF E i y := rfl
theorem box_mem : f ∈ boxSpace E K D w A ↔ wt (jetF E) f ≤ D ∧ wt (idxF E) f ≤ w ∧
    ∀ i, wt (seedF E i) f ≤ A i := by
  rw [boxSpace,mem_restrictSupport_iff]
  exact ⟨fun h => ⟨Finset.sup_le fun x hx => (h hx).1,Finset.sup_le fun x hx => (h hx).2.1,
    fun i => Finset.sup_le fun x hx => (h hx).2.2 i⟩,
    fun h x hx => ⟨(le_sup (f:=jetF E) hx).trans h.1,(le_sup (f:=idxF E) hx).trans h.2.1,
      fun i => (le_sup (f:=seedF E i) hx).trans (h.2.2 i)⟩⟩
theorem box_good [Fintype ι] (K : Type uK) [Field K] (D w : ℕ) (A : ι → ℕ) :
    Good (boxSpace E K D w A) := by
  have := finite_boxSpace E K (by omega : 2*w ≤ D+2*w) A
  exact ⟨box_one E,Submodule.finiteDimensional_of_le
    (box_incl E (by omega : D ≤ D+2*w) (by omega : w ≤ 2*w) (fun i => le_refl (A i)))⟩
theorem box_pow (h : f ∈ (boxSpace E K D w A)^m) :
    f ∈ boxSpace E K (m*D) (m*w) (fun i => m*A i) := by
  induction m generalizing f with
  | zero =>
    rw [pow_zero] at h
    exact Submodule.one_le.mpr (box_one E) h
  | succ m ih =>
    rw [pow_succ] at h
    simp only [Nat.succ_mul]
    exact (Submodule.mul_le (M:=(boxSpace E K D w A)^m) (N:=boxSpace E K D w A)).mpr
      (fun _ hx _ hy => box_mul E (ih hx) hy) h
theorem box_power_eq (hd : 2*m ≤ D) (A : ι → ℕ) (q : ℕ) :
    (boxSpace E K D (2*m) A)^q = boxSpace E K (q*D) (q*(2*m)) (fun i => q*A i) := by
  rw [boxSpace,← restrictSupport_nsmul,box_powers E hd,boxSpace,mul_left_comm q 2]
def envelope (f : MvPolynomial σ K) : Submodule K R :=
  boxSpace E K (wt (jetF E) f) (wt (idxF E) f) (fun i => wt (seedF E i) f)
theorem envelope_good [Fintype ι] (f : MvPolynomial σ K) : Good (envelope E f) := box_good _ _ _ _ _
theorem envelope_self (f : MvPolynomial σ K) : f ∈ envelope E f :=
  (box_mem E).mpr ⟨le_rfl,le_rfl,fun _ => le_rfl⟩
theorem envelope_le (h : f ∈ boxSpace E K D w A) : envelope E f ≤ boxSpace E K D w A :=
  box_incl E ((box_mem E).mp h).1 ((box_mem E).mp h).2.1 ((box_mem E).mp h).2.2
theorem cell_box {i j : ℕ} {D' w' : ℕ} {A' : ι → ℕ}
    (h : f ∈ cell (boxSpace E K D w A) (boxSpace E K D' w' A') i j) :
    f ∈ boxSpace E K (i*D+j*D') (i*w+j*w') (fun a => i*A a+j*A' a) :=
  (Submodule.mul_le (M:=(boxSpace E K D w A)^i) (N:=(boxSpace E K D' w' A')^j)).mpr
    (fun _ hx _ hy => box_mul E (box_pow E hx) (box_pow E hy)) h
theorem box_sharp (hd : 2*m ≤ D) (A : ι → ℕ) (hf : f ≠ 0) :
    Sharp (boxSpace E K D (2*m) A) (envelope E f) f := by
  refine ⟨envelope_self E _,hf,?_⟩
  intro i j x hx
  by_cases h0 : x = 0
  · rw [h0];exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₂⟩ := (box_mem E).mp (cell_box E hx)
  rw [box_power_eq E hd,box_mem E]
  rw [wt,sup_weight_mul_field _ (jetF_add E) (pow_ne_zero _ hf) h0] at h₀
  rw [wt,sup_weight_mul_field _ (idxF_add E) (pow_ne_zero _ hf) h0] at h₁
  have ht := wt_pow (jetF_add E) hf j
  have hu := wt_pow (idxF_add E) hf j
  refine ⟨?_,?_,fun a => ?_⟩
  · unfold wt at *;omega
  · unfold wt at *;omega
  · specialize h₂ a
    rw [wt,sup_weight_mul_field _ (seedF_add E a) (pow_ne_zero _ hf) h0] at h₂
    have hv := wt_pow (seedF_add E a) hf j
    unfold wt at *;omega
end Atlas71.Multi
end
end

/- AtlasEnvelope71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {D w m : ℕ} {A : ι → ℕ}
def Attains (M : Submodule K R) (f : R) : Prop :=
  f ≠ 0 ∧ M ≤ envelope E f
theorem general_attain [Finite ι] [Module.Finite K M] (h : M ≠ ⊥) :
    General K (fun x : M => Attains E M x.val) := by
  have hs : General K (fun x : M => ∀ i, ∀ g ∈ M, wt (seedF E i) g ≤ wt (seedF E i) x.val) :=
    General.finite (fun i => general_wt M (seedF E i))
  apply ((general_nz h).and ((general_wt M (jetF E)).and ((general_wt M (idxF E)).and hs))).imp
  rintro x ⟨hx,hj,hw,hs⟩
  refine ⟨hx,fun y hy => ?_⟩
  exact (box_mem E).mpr ⟨hj y hy,hw y hy,fun i => hs i y hy⟩
theorem Attains.eq {E : (Fin 3 ⊕ ι) ≃ σ} (h : Attains E M f) (hf : f ∈ M)
    (h' : Attains E M g) (hg : g ∈ M) : envelope E f = envelope E g :=
  le_antisymm (envelope_le E (h'.2 hf)) (envelope_le E (h.2 hg))
theorem uniform_sharp [Finite ι] [Module.Finite K M] (h : M ≠ ⊥)
    (hd : 2*m ≤ D) (A : ι → ℕ) (hf : Attains E M f) (hm : f ∈ M) :
    General K (fun x : M => Sharp (boxSpace E K D (2*m) A) (envelope E f) x.val) := by
  apply (general_attain E h).imp
  intro x hx
  rw [hf.eq hm hx x.property]
  exact box_sharp E hd _ hx.1
theorem envelope_mul_le (hf : f ≠ 0) (hg : g ≠ 0) :
    envelope E f * envelope E g ≤ envelope E (f*g) := by
  have eq : envelope E (f*g) = boxSpace E K
      (wt (jetF E) f+wt (jetF E) g) (wt (idxF E) f+wt (idxF E) g)
      (fun i => wt (seedF E i) f+wt (seedF E i) g) := by
    unfold envelope wt
    simp_rw [sup_weight_mul_field _ (jetF_add E) hf hg,
      sup_weight_mul_field _ (idxF_add E) hf hg,sup_weight_mul_field _ (seedF_add E _) hf hg]
  rw [eq]
  exact Submodule.mul_le.mpr (fun _ hx _ hy => box_mul E hx hy)
theorem envelope_dvd (h : f ∣ g) (hg : g ≠ 0) : envelope E f ≤ envelope E g := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hg
  exact (le_prod (box_one E (D:=wt (jetF E) q) (w:=wt (idxF E) q)
    (A:=fun i => wt (seedF E i) q))).trans (envelope_mul_le E h₁ h₂)
theorem divide_box (hf : f ≠ 0) (h : f*g ∈ boxSpace E K D w A) :
    g ∈ boxSpace E K D w A := by
  by_cases h0 : g = 0
  · rw [h0];exact Submodule.zero_mem _
  exact envelope_le E h (envelope_dvd E (dvd_mul_left g f) (mul_ne_zero hf h0) (envelope_self E g))
end Atlas71.Multi
end
end

/- AtlasContent71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {σ ι K : Type*} [Field K]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable {w : (σ →₀ ℕ) → ℕ}
def Primitive (M : Submodule K R) : Prop :=
  ∀ p : R, Prime p → ∃ f ∈ M, ¬p ∣ f
def discount (M : Submodule K R) (f : R) : Submodule K R :=
  M.comap (LinearMap.mulLeft K f)
theorem prime_deg (hp : Prime f) : 0 < f.totalDegree := by
  by_contra! he
  have h := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
  have hn : constantCoeff f ≠ 0 := by
    intro hf
    change f.coeff 0 = 0 at hf
    rw [hf,map_zero] at h
    exact hp.ne_zero h
  exact hp.not_isUnit (h.symm ▸ (isUnit_iff_ne_zero.mpr hn).map (C : K →+* R))
theorem split_content (h : M ≠ ⊥) :
    ∃ c : R, c ≠ 0 ∧ (∀ f ∈ M, c ∣ f) ∧ Primitive (discount M c) := by
  obtain ⟨f,hf,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  suffices ∀ u : R, u ≠ 0 → (∀ p ∈ M, u ∣ p) → ∀ v : R, f = u*v →
      ∃ c : R, c ≠ 0 ∧ (∀ p ∈ M, c ∣ p) ∧ Primitive (discount M c) from
    this _ one_ne_zero (fun p _ => one_dvd p) _ (one_mul f).symm
  intro u hu hd v he
  generalize hk : v.totalDegree = k
  induction k using Nat.strong_induction_on generalizing u v with
  | ind k ih =>
    by_cases ht : Primitive (discount M u)
    · exact ⟨u,hu,hd,ht⟩
    unfold Primitive at ht
    push Not at ht
    obtain ⟨p,hp,ht⟩ := ht
    have hh : v ∈ discount M u := show u*v ∈ M from he ▸ hf
    obtain ⟨q,rfl⟩ := ht v hh
    have hq : q ≠ 0 := by intro h;rw [h,mul_zero,mul_zero] at he;exact h0 he
    rw [totalDegree_mul_of_isDomain hp.ne_zero hq] at hk
    refine ih q.totalDegree (by have := prime_deg hp;omega)
      (u*p) (mul_ne_zero hu hp.ne_zero) ?_ q (by rw [mul_assoc];exact he) rfl
    intro g hg
    obtain ⟨a,rfl⟩ := hd g hg
    obtain ⟨b,rfl⟩ := ht a hg
    exact ⟨b,(mul_assoc _ _ _).symm⟩
theorem Primitive.div (h : Primitive M) (hf : f ≠ 0) (hh : ∀ y ∈ M, f ∣ y*g) : f ∣ g := by
  induction f using UniqueFactorizationMonoid.induction_on_prime generalizing g with
  | h₁ => exact (hf rfl).elim
  | h₂ u hu => exact hu.dvd
  | h₃ a p ha hp ih =>
    obtain ⟨y,hy,hn⟩ := h p hp
    obtain ⟨x,rfl⟩ := (hp.dvd_or_dvd ((dvd_mul_right p a).trans (hh y hy))).resolve_left hn
    suffices a ∣ x from mul_dvd_mul_left p this
    apply ih ha
    intro z hz
    have hc := hh z hz
    rw [mul_left_comm z p] at hc
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp hc
theorem Primitive.free [Infinite K] [Finite σ] (h : Primitive M) (hf : f ≠ 0) :
    ∃ z ∈ M, NZ (Ideal.span {f}) z := by
  have ht : General K (fun x : M => NZ (Ideal.span {f}) x.val) := by
    apply general_sub M.subtype (Ideal.span {f})
    intro m hm
    apply Ideal.mem_span_singleton.mpr
    exact h.div hf (fun x hx => Ideal.mem_span_singleton.mp (hm ⟨x,hx⟩))
  obtain ⟨z,hz⟩ := ht.choose
  exact ⟨z.val,z.property,hz⟩
end Atlas71.Multi
end
end

/- AtlasCancel71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {σ ι K : Type*} [Field K]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable {w : (σ →₀ ℕ) → ℕ}
def multiple (c : R) (V : Submodule K R) := V.map (LinearMap.mulLeft K c)
theorem multiple_mul (f g : R) (A B : Submodule K R) :
    multiple f A * multiple g B = multiple (f*g) (A*B) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,Submodule.mul_mem_mul hx hy,mul_mul_mul_comm f g x y⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply Submodule.mul_induction_on (C:=fun x => f*g*x ∈ multiple f A * multiple g B) hx
    · intro u hu v hv
      rw [mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (show f*u ∈ multiple f A from ⟨u,hu,rfl⟩)
        (show g*v ∈ multiple g B from ⟨v,hv,rfl⟩)
    · intro u v hu hv
      rw [mul_add];exact Submodule.add_mem _ hu hv
theorem multiple_one (A : Submodule K R) : multiple 1 A = A := by simp [multiple]
theorem multiple_pow (f : R) (A : Submodule K R) (j : ℕ) :
    (multiple f A)^j = multiple (f^j) (A^j) := by
  induction j with
  | zero => simp only [pow_zero,multiple_one]
  | succ j ih => rw [pow_succ,ih,multiple_mul,pow_succ,pow_succ]
theorem multiple_discount (M : Submodule K R) (h : ∀ g ∈ M, f ∣ g) :
    multiple f (discount M f) = M := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩;exact hx
  · intro x hx
    obtain ⟨u,rfl⟩ := h x hx
    exact ⟨u,hx,rfl⟩
theorem discount_ne (h : M ≠ ⊥) (hd : ∀ g ∈ M, f ∣ g) : discount M f ≠ ⊥ := by
  intro ht
  have he := multiple_discount M hd
  rw [ht,multiple,Submodule.map_bot] at he
  exact h he.symm
theorem col_bot (M : Submodule K R) [Module.Finite K M] : col ⊥ M = finrank K M := by
  rw [col_eq,Submodule.restrictScalars_bot,inf_bot_eq];simp
theorem ranks_multiple [Module.Finite K M] [Module.Finite K N] (hf : f ≠ 0) :
    ranks M (multiple f N) ⊥ = ranks M N ⊥ := by
  have : Module.Finite K (multiple f N) := by unfold multiple;infer_instance
  funext i j
  rw [ranks,ranks,col_bot,col_bot,cell,multiple_pow,← multiple_one (M^i),multiple_mul,one_mul]
  have hinj : Function.Injective (LinearMap.mulLeft K (f^j)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ hf) h
  rw [multiple,(Submodule.equivMapOfInjective _ hinj _).symm.finrank_eq,cell]
theorem Motion.discounted {d : ℕ → ℕ} {n : ℕ} (hm : Motion M N ⊥ n d)
    [Module.Finite K M] [Module.Finite K (discount N f)] (hf : f ≠ 0) (hd : ∀ g ∈ N, f ∣ g) :
    Motion M (discount N f) ⊥ n d := by
  unfold Motion
  rw [← ranks_multiple hf,multiple_discount N hd]
  exact hm
end Atlas71.Multi
end
end

/- AtlasSeparated71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {D w m : ℕ} {A : ι → ℕ}
variable [Fintype ι] [Infinite K] {n : ℕ} {d : ℕ → ℕ}
def price (B : Submodule K R) (n : ℕ) (f : R) :=
  mixed (⊥ : Ideal R) (envelope E f :: List.replicate n B)
theorem price_add (B : Submodule K R) (hB : Good B)
    (hd : dim (⊥ : Ideal R) ≤ n+1) (hf : f ≠ 0) (hg : g ≠ 0) :
    price E B n f + price E B n g ≤ price E B n (f*g) := by
  have h₁ := envelope_good E f
  have h₂ := envelope_good E g
  have h := ProperList.replicate hB n
  have ht : dim (⊥ : Ideal R) ≤ (List.replicate n B).length+1 := by simpa using hd
  unfold price
  rw [← mixed_mul h ht h₁ h₂]
  exact mixed_mono h ht (h₁.mul h₂) (envelope_good E _) (envelope_mul_le E hf hg)
theorem price_nonneg (hB : Good M) (hd : dim (⊥ : Ideal R) ≤ n+1) (f : R) :
    0 ≤ price E M n f :=
  mixed_nonneg ((ProperList.replicate hB n).cons (envelope_good E _)) (by simpa using hd)
theorem separated (hd : 2*m ≤ D)
    (p : Stage (boxSpace E K D (2*m) A) M ⊥ (n+2) d)
    (hM : M ≠ ⊥) (hinc : M ≤ boxSpace E K D (2*m) A)
    (hI : IndexTwo (boxSpace E K D (2*m) A) n) :
    ∃ c : R, c ≠ 0 ∧ (∀ g ∈ M, c ∣ g) ∧
      price E (boxSpace E K D (2*m) A) (n+1) c + (d 1:ℚ) ≤ d 0 ∧
      ∃ S, Removed (discount M c) n S ∧
        (d 0:ℚ)*(fee (boxSpace E K D (2*m) A) S + (d 2:ℚ)) ≤ (d 1:ℚ)^2 := by
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hM
  let B := boxSpace E K D (2*m) A
  let N := discount M c
  have hN : N ≠ ⊥ := discount_ne hM hdiv
  have hsub : N ≤ B := fun _ hx => divide_box E hc (hinc hx)
  have := p.good.2
  have : Module.Finite K N := Submodule.finiteDimensional_of_le hsub
  have q : Stage B N ⊥ (n+2) d :=
    Stage.initial p.good p.ample hN p.dim_le (p.motion.discounted hc hdiv) p.positive
  obtain ⟨⟨f,hf⟩,ht,hz,hu⟩ := ((general_attain E hN).and
    (general_filtered q.ample q.good q.free)).choose
  have hfree := hpr.free ht.1
  have hstep := hu.rank hz hf
  rw [bot_sup_eq] at hstep
  have hcap := box_sharp E hd A ht.1
  refine ⟨c,hc,hdiv,?_,q.second hI (envelope_good E _) ht.2 hcap hf hstep hfree⟩
  have hb := hz.cut_dim q.dim_le
  rw [bot_sup_eq] at hb
  obtain ⟨htd,hval⟩ := (q.advance hfree hb hstep).dim_deg
  have he : price E B (n+1) f = (d 1:ℚ) := by
    rw [deg,htd,mixed] at hval
    rw [price,mixed,hcap.symbol q.ample q.good (envelope_good E _) q.dim_le]
    exact hval
  change price E B (n+1) c + (d 1:ℚ) ≤ _
  rw [← he]
  refine (price_add E B q.good q.dim_le hc ht.1).trans ?_
  obtain ⟨h0,hm⟩ := q.dim_deg
  rw [deg,h0,List.replicate_succ] at hm
  exact (mixed_mono (ProperList.replicate q.good (n+1)) (by simpa using q.dim_le)
    (envelope_good E _) q.good (envelope_le E (hinc (show c*f ∈ M from hf)))).trans_eq hm
end Atlas71.Multi
end
end

/- AtlasPrepared71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {D w m : ℕ} {A : ι → ℕ}
variable [Fintype ι] [Infinite K] {L : Type uK} [Field L] [Algebra K L]
variable {φ : MvPolynomial σ K →ₐ[K] L} {n : ℕ}
abbrev paddedBox (K : Type uK) [Field K] (A : ι → ℕ) :=
  boxSpace E K 88024 28896 (fun i => A i+1)
theorem padded_good (K : Type uK) [Field K] (A : ι → ℕ) : Good (paddedBox E K A) :=
  box_good E K _ _ _
theorem padded_coords (K : Type uK) [Field K] (A : ι → ℕ) (i : σ) :
    («X» i : MvPolynomial σ K) ∈ paddedBox E K A :=
  box_X E (fun j => Nat.succ_pos (A j)) (by decide) (by decide) i
theorem padded_ample (K : Type uK) [Field K] (A : ι → ℕ) : Ample (paddedBox E K A) :=
  ample_coords (box_one E) (padded_coords E _ _)
omit [Infinite K] [Fintype ι] in
theorem dim_zero_ideal (K σ : Type*) [Field K] [Fintype σ] :
    dim (⊥ : Ideal (MvPolynomial σ K)) = Fintype.card σ := by
  rw [dim,natDegree_affineHilbertPolynomial_bot,Nat.card_eq_fintype_card]
theorem prepared (mod : RationalModel φ) (hv : M ≤ boxSpace E K 88021 28892 A)
    (G : Geometry E φ A M) (hn : Fintype.card σ = n) :
    Stage (paddedBox E K A) (enlarge M) ⊥ n G.p.d := by
  subst n
  have hD := padded_good E K A
  have he : enlarge M ≤ paddedBox E K A :=
    box_enlarge E hv (by decide) (by decide) (fun i => le_rfl)
  have := hD.2
  have : Module.Finite K (enlarge M) := Submodule.finiteDimensional_of_le he
  have hn : enlarge M ≠ ⊥ := by
    intro hh
    have hz := G.p.sys.oneB
    simp [scaled,hh] at hz
  exact Stage.initial hD (padded_ample E K A) hn (dim_zero_ideal K σ).le
    (scaled_motion (A:=paddedBox E K A) mod G.nc G.p) G.p.pos
theorem prepared_index (mod : RationalModel φ) (G : Geometry E φ A M)
    (hn : Fintype.card σ = n+2) : IndexTwo (paddedBox E K A) n := by
  intro B hB
  apply mixed_index_any mod (padded_good E _ _) hB (padded_coords E K A)
  · rw [← hn];exact G.p.sys.growth
  · rw [dim_zero_ideal,hn]
end Atlas71.Multi
end
end

/- AtlasCube71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable {K E L ι σ : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι]
variable {A B : Submodule K L} {d e : G ι}
def cubeSet (d : G ι) := {x : ι →₀ ℕ | ∀ i, x i ≤ d i}
def cube (K : Type*) [Field K] (d : G ι) := restrictSupport K (cubeSet d)
def cubeEquiv (d : G ι) : cubeSet d ≃ (∀ i, Fin (d i + 1)) where
  toFun := fun x i => ⟨x.val i,Nat.lt_succ_iff.mpr (x.property i)⟩
  invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val),
    fun i => Nat.le_of_lt_succ (f i).isLt⟩
  left_inv := fun x => Subtype.ext (by ext; rfl)
  right_inv := fun f => by ext; rfl
theorem cube_rank (K : Type*) [Field K] (d : G ι) :
    finrank K (cube K d) = ∏ i, (d i+1) := by
  let := Fintype.ofEquiv _ (cubeEquiv d).symm
  rw [cube,finrank_eq_card_basis (basisRestrictSupport K _),Fintype.card_congr (cubeEquiv d)]
  simp [Fintype.card_pi]
theorem cube_good (K : Type*) [Field K] (d : G ι) : Good (cube K d) := by
  let := Fintype.ofEquiv _ (cubeEquiv d).symm
  exact ⟨by simp [cube,mem_restrictSupport_iff,cubeSet],Module.Finite.of_basis (basisRestrictSupport K _)⟩
theorem cube_add (K : Type*) [Field K] (d e : G ι) :
    cube K (d+e) = cube K d * cube K e := by
  have he : cubeSet (d+e) = cubeSet d + cubeSet e := by
    ext x
    constructor
    · intro hx
      let y := Finsupp.equivFunOnFinite.symm (fun i => min (x i) (d i))
      have h : y ≤ x := fun i => min_le_left _ _
      refine Set.mem_add.mpr ⟨y,fun i => min_le_right _ _,x-y,?_,add_tsub_cancel_of_le h⟩
      intro i
      have hi : x i ≤ d i + e i := hx i
      change x i - min (x i) (d i) ≤ e i
      omega
    · intro hx
      obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hx
      exact fun i => add_le_add (hu i) (hv i)
  rw [cube,he,restrictSupport_add];rfl
theorem cube_zero (K ι : Type*) [Field K] [Fintype ι] : cube K (0 : G ι) = 1 := by
  have he : cubeSet (0 : G ι) = 0 := by
    ext x
    exact ⟨fun h => Finsupp.ext fun i => Nat.eq_zero_of_le_zero (h i),by rintro rfl i; exact le_rfl⟩
  rw [cube,he]
  simp
def cubeDirs (K : Type*) [Field K] (i : ι) := cube K (unitAt i)
theorem cube_piece (K : Type*) [Field K] (d : G ι) :
    piece (cubeDirs K) d = cube K d := by
  have hh (s : Finset ι) :
      piece (cubeDirs K) (∑ i ∈ s, d i • unitAt i) = cube K (∑ i ∈ s, d i • unitAt i) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,piece_zero,cube_zero]
    | @insert i s hi ih =>
      rw [sum_insert hi,piece_add,cube_add,ih]
      congr 1
      generalize d i = a
      induction a with
      | zero => rw [zero_smul,piece_zero,cube_zero]
      | succ a ih => rw [succ_nsmul,piece_add,cube_add,ih,piece_unit];rfl
  simpa only [unit_sum] using hh univ
omit [Fintype ι] in
theorem cube_exhaust (f : MvPolynomial ι K) : ∃ d : G ι, f ∈ cube K d := by
  refine ⟨fun i => f.support.sup (fun a => a i),?_⟩
  exact (mem_restrictSupport_iff K).mpr fun a ha i => le_sup (f:=fun e => e i) ha
theorem cube_unit (K : Type*) [Field K] (i : ι) :
    cubeDirs K i = Submodule.span K ({1,MvPolynomial.X i} : Set (MvPolynomial ι K)) := by
  apply le_antisymm
  · intro f hf
    rw [as_sum f]
    apply Submodule.sum_mem
    intro a ha
    have h : ∀ j, a j ≤ unitAt i j := (mem_restrictSupport_iff K).mp hf ha
    have he : a = 0 ∨ a = Finsupp.single i 1 := by
      have h₀ (j : ι) (hne : j ≠ i) : a j = 0 :=
        Nat.eq_zero_of_le_zero (by simpa [unitAt,hne] using h j)
      have hi : a i ≤ 1 := by simpa [unitAt] using h i
      rcases Nat.eq_zero_or_pos (a i) with hz|hp
      · left;ext j
        by_cases hj : j=i
        · simp [hj,hz]
        · simp [h₀ j hj]
      · right;ext j
        by_cases hj : j=i
        · simp [hj];omega
        · simp [h₀ j hj,Ne.symm hj]
    have hs : monomial a (1:K) ∈ ({1,MvPolynomial.X i} : Set (MvPolynomial ι K)) := by
      rcases he with rfl|rfl
      · simp
      · exact Set.mem_insert_of_mem _ rfl
    simpa only [MvPolynomial.smul_monomial,smul_eq_mul,mul_one] using
      Submodule.smul_mem _ (f.coeff a) (Submodule.subset_span hs)
  · refine Submodule.span_le.mpr ?_
    rintro f (rfl|h)
    · exact (cube_good K _).1
    · obtain rfl : f = MvPolynomial.X i := h
      refine (monomial_mem_restrictSupport K).mpr (.inl ?_)
      intro j
      by_cases hj : j=i
      · simp [hj,unitAt]
      · simp [unitAt,hj]
end Atlas71.Multi
end
end

/- AtlasTensor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable {K E L ι σ : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι]
variable {A B : Submodule K L} {d e : G ι}
variable {κ γ : Type*} [Fintype κ] [Fintype γ]
theorem map_piece {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (V : ι → Submodule K R) (f : R →ₐ[K] S) (d : G ι) :
    (piece V d).map f.toLinearMap = piece (fun i => (V i).map f.toLinearMap) d := by
  suffices ∀ t : Finset ι, (∏ i ∈ t, V i ^ d i : Submodule K R).map f.toLinearMap =
      ∏ i ∈ t, ((V i).map f.toLinearMap) ^ d i from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,Submodule.map_one]
  | @insert i t hi ih => rw [prod_insert hi,prod_insert hi,Submodule.map_mul,Submodule.map_pow,ih]
theorem tensor_indep {x : κ → E} {y : γ → L}
    (hx : LinearIndependent K x) (hy : LinearIndependent E y) :
    LinearIndependent K (fun a : γ × κ => algebraMap E L (x a.2) * y a.1) := by
  rw [Fintype.linearIndependent_iff]
  intro f h a
  let g := fun i => ∑ j, f (i,j) • x j
  have hg : ∑ i, g i • y i = 0 := by
    rw [Fintype.sum_prod_type] at h
    simp only [g,Algebra.smul_def,map_sum,Finset.sum_mul] at h ⊢
    simpa only [IsScalarTower.algebraMap_apply K E L,map_mul,mul_assoc] using h
  have hg' := Fintype.linearIndependent_iff.mp hy g hg a.1
  exact Fintype.linearIndependent_iff.mp hx (fun j => f (a.1,j)) hg' a.2
omit [Fintype κ] in
theorem basis_span (A : Submodule K L) (v : Module.Basis κ K A) :
    Submodule.span K (Set.range (fun i => (v i).val)) = A := by
  have h := congrArg (Submodule.map A.subtype) v.span_eq
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_subtype_top] at h
  exact h
theorem tensor_rank (M : Submodule K E) [Module.Finite K M]
    {y : γ → L} (hy : LinearIndependent E y) :
    finrank K (M.map (IsScalarTower.toAlgHom K E L).toLinearMap * Submodule.span K (Set.range y) :
      Submodule K L) = Fintype.card γ * finrank K M := by
  let v := Module.finBasis K M
  let x := fun i => (v i).val
  have hx : LinearIndependent K x := v.linearIndependent.map' M.subtype
    (LinearMap.ker_eq_bot.mpr M.injective_subtype)
  have hs := finrank_span_eq_card (tensor_indep hx hy)
  rw [Fintype.card_prod,Fintype.card_fin] at hs
  have he : Set.range (fun a : γ × Fin (finrank K M) =>
      algebraMap E L (x a.2) * y a.1) =
      (IsScalarTower.toAlgHom K E L).toLinearMap '' Set.range x * Set.range y := by
    ext z
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact Set.mem_mul.mpr ⟨_,⟨x j,⟨j,rfl⟩,rfl⟩,_,⟨i,rfl⟩,rfl⟩
    · intro hz
      obtain ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,_,⟨i,rfl⟩,rfl⟩ := Set.mem_mul.mp hz
      exact ⟨(i,j),rfl⟩
  rw [he,← Submodule.span_mul_span,← Submodule.map_span,show Submodule.span K (Set.range x) = M
    from basis_span M v] at hs
  exact hs
end Atlas71.Multi
end
end

/- AtlasFractions71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable {K E L ι σ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι]
variable {A B : Submodule K L} {d e : G ι}
variable {V : ι → Submodule K L} {θ : MvPolynomial ι K →ₐ[K] E} {x y : L}
def castTo (θ : MvPolynomial ι K →ₐ[K] E) (L : Type) [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L] := (IsScalarTower.toAlgHom K E L).comp θ
def seed (θ : MvPolynomial ι K →ₐ[K] E) (L : Type) [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L] (i : ι) :=
  (cubeDirs K i).map (castTo θ L).toLinearMap
theorem seed_good (θ : MvPolynomial ι K →ₐ[K] E) (i : ι) : Good (seed θ L i) := by
  have := (cube_good K (unitAt i)).2
  exact ⟨⟨1,(cube_good K (unitAt i)).1,map_one (castTo θ L)⟩,by unfold seed cubeDirs;infer_instance⟩
theorem seed_piece (θ : MvPolynomial ι K →ₐ[K] E) (d : G ι) :
    piece (seed θ L) d = (cube K d).map (castTo θ L).toLinearMap := by
  rw [← cube_piece,map_piece];rfl
theorem seed_mem (θ : MvPolynomial ι K →ₐ[K] E) (f : MvPolynomial ι K) :
    ∃ d : G ι, algebraMap E L (θ f) ∈ piece (seed θ L) d := by
  obtain ⟨d,hd⟩ := cube_exhaust f
  rw [show algebraMap E L (θ f) = castTo θ L f from rfl]
  exact ⟨d,by rw [seed_piece];exact Submodule.mem_map_of_mem hd⟩
def Clears (V : ι → Submodule K L) (B : Submodule K L) (x : L) :=
  ∃ d, ∃ a ∈ piece V d, a ≠ 0 ∧ a*x ∈ sheet V B d
theorem Clears.base (h : x ∈ B) : Clears V B x := by
  refine ⟨0,1,?_,one_ne_zero,?_⟩
  · rw [piece_zero];exact Submodule.one_le.mp le_rfl
  · rwa [sheet,piece_zero,one_mul,one_mul]
theorem Clears.add (hx : Clears V B x) (hy : Clears V B y) : Clears V B (x+y) := by
  obtain ⟨d,a,ha,ha0,hax⟩ := hx
  obtain ⟨e,b,hb,hb0,hby⟩ := hy
  refine ⟨d+e,a*b,cell_mul ha hb,mul_ne_zero ha0 hb0,?_⟩
  rw [mul_add,mul_assoc,mul_assoc,mul_left_comm a b x]
  exact Submodule.add_mem _ (add_comm e d ▸ sheet_mul hb hax) (sheet_mul ha hby)
theorem Clears.smul (hm : RationalModel θ) (hx : Clears (seed θ L) B x)
    (r : E) : Clears (seed θ L) B (r • x) := by
  obtain ⟨d,c,hc,hc0,hcx⟩ := hx
  obtain ⟨a,b,hb,rfl⟩ := hm.generate r
  obtain ⟨u,hu⟩ := seed_mem (L:=L) θ a
  obtain ⟨v,hv⟩ := seed_mem (L:=L) θ b
  have h0 : algebraMap E L (θ b) ≠ 0 := (map_ne_zero_iff _ (algebraMap E L).injective).mpr hb
  have ht := fun i => (seed_good (L:=L) θ i).1
  refine ⟨(u⊔v)+d,_,cell_mul (piece_mono ht (le_sup_right : v ≤ u ⊔ v) hv) hc,
    mul_ne_zero h0 hc0,?_⟩
  rw [Algebra.smul_def,map_div₀,mul_mul_mul_comm,mul_div_cancel₀ _ h0]
  exact sheet_mul (piece_mono ht (le_sup_left : u ≤ u ⊔ v) hu) hcx
theorem clear_mem (hm : RationalModel θ) (hx : x ∈ «over» E B) :
    Clears (seed θ L) B x := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Clears.base hy
  | zero => exact Clears.base (B.zero_mem)
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul r _ _ h => exact h.smul hm r
theorem clear_set (s : Set L) (hs : s.Finite) (h : ∀ x ∈ s, Clears V B x) :
    ∃ d, ∃ a ∈ piece V d, a ≠ 0 ∧ ∀ x ∈ s, a*x ∈ sheet V B d := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨0,1,by rw [piece_zero];exact Submodule.one_le.mp le_rfl,one_ne_zero,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨d,a,ha,ha0,hax⟩ := h x (by simp)
    obtain ⟨e,b,hb,hb0,hby⟩ := ih (fun y hy => h _ (Set.mem_insert_of_mem _ hy))
    refine ⟨d+e,a*b,cell_mul ha hb,mul_ne_zero ha0 hb0,?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|hh
    · rw [mul_comm a b,mul_assoc,add_comm d]
      exact sheet_mul hb hax
    · rw [mul_assoc]
      exact sheet_mul ha (hby y hh)
theorem clear_over (hm : RationalModel θ) [Module.Finite K A] (h : «over» E A ≤ «over» E B) :
    ∃ e, ∃ c : L, c ≠ 0 ∧ ∀ x ∈ A, c*x ∈ sheet (seed θ L) B e := by
  obtain ⟨s,hs,eq⟩ := Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A))
  obtain ⟨e,c,_,hc,hh⟩ := clear_set s hs (fun x hx =>
    clear_mem hm (h (over_mem E (show x ∈ A from eq ▸ Submodule.subset_span hx))))
  have hi : A ≤ (sheet (seed θ L) B e).comap (LinearMap.mulLeft K c) := by
    rw [← eq]
    exact Submodule.span_le.mpr (fun _ hx => hh _ hx)
  exact ⟨e,c,hc,fun _ hx => hi hx⟩
end Atlas71.Multi
end
end

/- AtlasSeedDegree71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable {K E L ι σ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι]
variable {A B : Submodule K L} {d e : G ι}
variable {V : ι → Submodule K L} {θ : MvPolynomial ι K →ₐ[K] E}
def size (V : ι → Submodule K L) (A : Submodule K L) (d : G ι) : ℤ :=
  finrank K (sheet V A d)
omit [Fintype ι] in
theorem steps_shift (l : List ι) (f : G ι → ℤ) (e d : G ι) :
    steps l (fun x => f (x+e)) d = steps l f (d+e) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [steps,steps,show step i (fun x => f (x+e)) = fun x => step i f (x+e) by
      funext x;rw [step,step,add_right_comm],ih]
theorem size_le [Infinite K] [∀ i, Module.Finite K (V i)] [Module.Finite K A]
    [Module.Finite K B] {c : L} (hc : c ≠ 0) (hh : ∀ x ∈ A, c*x ∈ sheet V B e)
    (l : List ι) : High (fun d => steps l (size V A) d ≤ steps l (size V B) (d+e)) := by
  have hp := gap_up V (bot_le : (⊥ : Ideal L) ≤ ⊤) (g:=c) (by trivial) hh l
  have ht (C : Submodule K L) [Module.Finite K C] : col (⊤ : Ideal L) C = 0 := by
    rw [col_eq,Submodule.restrictScalars_top,inf_top_eq,sub_self]
  have h₀ (C : Submodule K L) [Module.Finite K C] : col (⊥ : Ideal L) C = finrank K C := by
    rw [col_eq,Submodule.restrictScalars_bot,inf_bot_eq];simp
  have he : (fun d => col (⊥ : Ideal L) (sheet V (sheet V B e) d)) = fun d => size V B (d+e) := by
    funext d
    rw [h₀,size,sheet,sheet,sheet,piece_add,mul_assoc]
  have hq : (fun d => col (⊥ : Ideal L) (sheet V A d)) = size V A :=
    funext fun d => h₀ _
  simp only [ht,sub_zero,(NZ.bot hc).colon,steps_sub,sub_nonneg] at hp
  rw [he,hq] at hp
  simpa only [steps_shift] using hp
def counts (s : Finset ι) (n : ℕ) (d : G ι) : ℤ := n * ∏ i ∈ s, ((d i:ℤ)+1)
omit [Fintype ι] in
theorem counts_step (i : ι) (s : Finset ι) (hi : i ∉ s) (n : ℕ) :
    step i (counts (insert i s) n) = counts s n := by
  funext d
  simp only [step,counts,prod_insert hi,Pi.add_apply]
  have he : (∏ j ∈ s, ((↑(d j + unitAt i j):ℤ)+1)) = ∏ j ∈ s, ((d j:ℤ)+1) := by
    exact prod_congr rfl (fun j hj => by simp [unitAt,show j ≠ i by rintro rfl;contradiction])
  rw [he]
  simp [unitAt]
  ring
theorem counts_full (l : List ι) (hl : l.Nodup) (n : ℕ) (d : G ι) :
    steps l (counts l.toFinset n) d = n := by
  induction l with
  | nil => simp [steps,counts]
  | cons i l ih =>
    rw [List.toFinset_cons,steps,counts_step i l.toFinset (by simpa using (List.nodup_cons.mp hl).1)]
    exact ih (List.nodup_cons.mp hl).2
theorem free_size (hm : RationalModel θ) {γ : Type} [Fintype γ] {y : γ → L}
    (hy : LinearIndependent E y) :
    size (seed θ L) (Submodule.span K (Set.range y)) = counts univ (Fintype.card γ) := by
  funext d
  have h := (cube_good K d).2
  let M := (cube K d).map θ.toLinearMap
  have he : piece (seed θ L) d = M.map (IsScalarTower.toAlgHom K E L).toLinearMap := by
    rw [seed_piece]
    unfold M
    rw [← Submodule.map_comp]
    rfl
  have hh : finrank K M = ∏ i, (d i+1) :=
    (Submodule.equivMapOfInjective θ.toLinearMap hm.injective _).symm.finrank_eq.trans (cube_rank K d)
  have : Module.Finite K M := by unfold M;infer_instance
  rw [size,sheet,he,tensor_rank M hy,hh,counts]
  push_cast
  rfl
def enumeration (ι : Type) [Fintype ι] := (Finset.univ : Finset ι).toList
theorem scalar_size [Infinite K] (hm : RationalModel θ) (A : Submodule K L) [Module.Finite K A] :
    High (fun d => steps (enumeration ι) (size (seed θ L) A) d = finrank E («over» E A)) := by
  let b := Module.finBasis E («over» E A)
  let y := fun i => (b i).val
  let U := Submodule.span K (Set.range y)
  have hU : Module.Finite K U := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have hs : «over» E U = «over» E A := by
    unfold U
    rw [«over»,Submodule.span_span_of_tower]
    exact basis_span («over» E A) b
  have hy : LinearIndependent E y := b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr
    («over» E A).injective_subtype)
  have ht (d : G ι) : steps (enumeration ι) (size (seed θ L) U) d = finrank E («over» E A) := by
    unfold U
    rw [free_size hm hy,Fintype.card_fin]
    simpa [enumeration] using counts_full (enumeration ι) (Finset.nodup_toList _) (finrank E («over» E A)) d
  have : ∀ i, Module.Finite K (seed θ L i) := fun i => (seed_good _ i).2
  obtain ⟨e,c,hc,h⟩ := clear_over hm hs.le
  obtain ⟨g,x,hx,r⟩ := clear_over hm hs.ge
  obtain ⟨a,ha⟩ := size_le hc h (enumeration ι)
  obtain ⟨j,hj⟩ := size_le hx r (enumeration ι)
  refine ⟨(a+e) ⊔ j,?_⟩
  intro d hd
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hd
  have hh : a ≤ d-e := fun i => Nat.le_sub_of_add_le (h₁ i)
  have he : e ≤ d := fun i => (Nat.le_add_left _ _).trans (h₁ i)
  have h₀ : steps (enumeration ι) (size (seed θ L) U) (d-e) ≤
      steps (enumeration ι) (size (seed θ L) A) (d-e+e) := ha (d-e) hh
  rw [ht,show d-e+e=d from funext fun i => Nat.sub_add_cancel (he i)] at h₀
  exact le_antisymm ((hj _ h₂).trans_eq (ht (d+g))) h₀
end Atlas71.Multi
end
end

/- AtlasChange71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ τ R S : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [CommRing R] [CommRing S] [Algebra K R]
  [Algebra E S] [Algebra K S] [IsScalarTower K E S]
variable {A B : Submodule K R} {V : ι → Submodule K R}
def liftSystem (E : Type) [Field E] [Algebra K E] [Algebra E S] [IsScalarTower K E S]
    (π : R →ₐ[K] S) (A : Submodule K R) :=
  Submodule.span E (A.map π.toLinearMap : Set S)
variable (E) (π : R →ₐ[K] S)
theorem change_mul (A B : Submodule K R) :
    liftSystem E π (A*B) = liftSystem E π A * liftSystem E π B := by
  unfold liftSystem
  rw [Submodule.map_mul]
  conv_rhs => rw [Submodule.span_mul_span,← Submodule.span_span_of_tower K E,
    ← Submodule.span_mul_span, Submodule.span_eq, Submodule.span_eq]
theorem change_one : liftSystem E π 1 = 1 := by
  unfold liftSystem
  rw [Submodule.map_one,Submodule.one_eq_span,Submodule.span_span_of_tower,Submodule.one_eq_span]
theorem change_pow (A : Submodule K R) (n : ℕ) :
    liftSystem E π (A^n) = liftSystem E π A ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,change_one]
  | succ n ih => rw [pow_succ,change_mul,ih,pow_succ]
theorem change_piece (V : ι → Submodule K R) (d : G ι) :
    liftSystem E π (piece V d) = piece (fun i => liftSystem E π (V i)) d := by
  suffices ∀ t : Finset ι, liftSystem E π (∏ i ∈ t, V i ^ d i) =
      ∏ i ∈ t, (liftSystem E π (V i)) ^ d i from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,change_one]
  | @insert i t hi ih => rw [prod_insert hi,prod_insert hi,change_mul,change_pow,ih]
theorem change_mem {x : R} (hx : x ∈ A) : π x ∈ liftSystem E π A :=
  Submodule.subset_span (show π x ∈ A.map π.toLinearMap from Submodule.mem_map_of_mem hx)
instance change_finite [Module.Finite K A] : Module.Finite E (liftSystem E π A) := by
  obtain ⟨s,hs,eq⟩ := Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A.map π.toLinearMap))
  unfold liftSystem
  rw [← eq, Submodule.span_span_of_tower]
  exact Module.Finite.iff_fg.mpr (Submodule.fg_span hs)
theorem Good.change_system (h : Good A) : Good (liftSystem E π A) := by
  have := h.2
  exact ⟨by simpa only [map_one] using change_mem E π h.1,inferInstance⟩
theorem change_span (s : Set R) :
    liftSystem E π (Submodule.span K s) = Submodule.span E (π '' s) := by
  rw [liftSystem,Submodule.map_span,Submodule.span_span_of_tower];rfl
end Atlas71.Multi
end
end
end

section
/- Products of two-dimensional spaces control many sections in one step. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Koala29.Sections
open Module Submodule Finset
open scoped Classical
variable {K R T ι : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable [CommRing T] [Algebra K T]
variable {U V A B : Submodule K R} {s : Finset ι}

private theorem count_image (A : Submodule K R) [Module.Finite K A] (f : R →ₗ[K] T) :
    finrank K (A.map f) + finrank K (A ⊓ LinearMap.ker f : Submodule K R) = finrank K A := by
  have h := (f.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, (A.equivSubtypeMap _).finrank_eq] at h
  have he : (LinearMap.ker (f.domRestrict A)).map A.subtype = A ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨x,h₁⟩,h₂,rfl⟩
  rwa [he] at h

theorem step [Module.Finite K V] (g : R) (φ : R →ₐ[K] T)
    (hne : g ≠ 0) (h : φ g = 0) (f : U ≤ V) (j : ∀ x ∈ U, g*x ∈ V) :
    finrank K U + finrank K (U.map φ.toLinearMap) ≤ finrank K V := by
  have hu : U.map (LinearMap.mulLeft K g) ≤ V ⊓ LinearMap.ker φ.toLinearMap := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨j x hx,?_⟩
    change φ (g*x) = 0
    rw [map_mul,h,zero_mul]
  have hf : Function.Injective (LinearMap.mulLeft K g) := fun _ _ e => mul_left_cancel₀ hne e
  have hr := (U.equivMapOfInjective (LinearMap.mulLeft K g) hf).finrank_eq
  have hm := Submodule.finrank_mono hu
  have hl := Submodule.finrank_mono (Submodule.map_mono (f:=φ.toLinearMap) f)
  have hc := count_image V φ.toLinearMap
  omega

def two (K : Type*) [Field K] [Algebra K R] (x : R) : Submodule K R :=
  1 ⊔ span K {x}

theorem two_fin (x : R) : (two K x).FG :=
  (Submodule.fg_of_isUnit isUnit_one).sup (fg_span_singleton x)

theorem product (s : Finset ι) (g : ι → R) (φ : ι → R →ₐ[K] T)
    (hne : ∀ i ∈ s, g i ≠ 0) (h : ∀ i ∈ s, φ i (g i) = 0)
    [Module.Finite K U] :
    let M := (∏ i ∈ s, two K (g i)) * U
    U ≤ M ∧ M.FG ∧
      finrank K U + ∑ i ∈ s, finrank K (U.map (φ i).toLinearMap) ≤ finrank K M := by
  induction s using Finset.induction_on with
  | empty =>
    dsimp
    rw [one_mul]
    exact ⟨le_rfl,FG.of_finite,le_rfl⟩
  | @insert i s hi ih =>
    dsimp
    rw [prod_insert hi,sum_insert hi,mul_assoc]
    let N := (∏ j ∈ s, two K (g j))*U
    obtain ⟨hU,hN,hf⟩ := ih (fun j hj => hne j (mem_insert_of_mem hj))
      (fun j hj => h j (mem_insert_of_mem hj))
    have : Module.Finite K N := Module.Finite.iff_fg.mpr hN
    have hg : (two K (g i)*N).FG := (two_fin _).mul hN
    have : Module.Finite K ↥(two K (g i)*N) := Module.Finite.iff_fg.mpr hg
    have he : N ≤ two K (g i)*N := by
      intro x hx
      have hm : (1:R) ∈ two K (g i) := Submodule.one_le.mp le_sup_left
      simpa only [one_mul] using Submodule.mul_mem_mul hm hx
    have hin : span K {g i} ≤ two K (g i) := le_sup_right
    have hp : ∀ x ∈ N, g i * x ∈ two K (g i)*N :=
      fun x hx => Submodule.mul_mem_mul (hin (mem_span_singleton_self _)) hx
    refine ⟨hU.trans he,hg,?_⟩
    rw [add_left_comm,add_comm]
    exact (Nat.add_le_add hf (Submodule.finrank_mono
      (Submodule.map_mono (f:=(φ i).toLinearMap) hU))).trans
        (step (g i) (φ i) (hne i (mem_insert_self ..)) (h i (mem_insert_self ..)) he hp)

end Koala29.Sections
namespace Koala29.Sections
open Module Submodule Finset Atlas71
open scoped Classical
variable {K R T ι : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable [CommRing T] [Algebra K T]
variable {U V A B : Submodule K R} {s : Finset ι}

theorem increments (φ : ι → R →ₐ[K] T) (g : ι → R) (m : ℕ)
    (hne : ∀ i ∈ s, g i ≠ 0) (h : ∀ i ∈ s, φ i (g i) = 0)
    [Module.Finite K U] :
    let M := (∏ i ∈ s, two K (g i))^m * U
    U ≤ M ∧ M.FG ∧
      finrank K U + m * ∑ i ∈ s, finrank K (U.map (φ i).toLinearMap) ≤ finrank K M := by
  induction m with
  | zero =>
    dsimp
    rw [pow_zero,one_mul,zero_mul,add_zero]
    exact ⟨le_rfl,FG.of_finite,le_rfl⟩
  | succ m ih =>
    dsimp
    rw [pow_succ',mul_assoc,Nat.succ_mul,← add_assoc]
    let N := (∏ i ∈ s, two K (g i))^m * U
    obtain ⟨hu,hN,hg⟩ := ih
    have : Module.Finite K N := Module.Finite.iff_fg.mpr hN
    obtain ⟨hl,hf,hr⟩ := product s g φ (U:=N) hne h
    refine ⟨hu.trans hl,hf,(Nat.add_le_add hg ?_).trans hr⟩
    exact Finset.sum_le_sum fun i _ => Submodule.finrank_mono
      (Submodule.map_mono (f:=(φ i).toLinearMap) hu)

theorem leading_jump (f : Table) (n D k t : ℕ)
    (hf : ∀ i j, k ≤ i → k ≤ j → delta 1 n f i j = D) :
    Coeff (fun j => f (k+t) j - f k j) n (t * (D:ℤ)) := by
  have eqn (m j : ℕ) :
      diff^[m] (fun j => f (k+t) j - f k j) j = delta 0 m f (k+t) j - delta 0 m f k j := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',diff,ih,ih,delta_zero_succ]
      simp only [Atlas71.col]
      omega
  refine ⟨k,fun j hj => (eqn n j).trans ?_⟩
  clear eqn
  induction t with
  | zero => simp
  | succ t ih =>
    have h := hf (k+t) j (by omega) hj
    rw [delta_succ,row] at h
    rw [show k+t.succ=k+t+1 by omega,Nat.cast_succ,add_mul,one_mul]
    omega

def series (A B : Submodule K R) : Table :=
  fun i j => finrank K ↥(A^i * B^j)

theorem section_estimate [Module.Finite K A] [Module.Finite K B]
    (φ : ι → R →ₐ[K] T) (g : ι → R) (a b n D k : ℕ)
    (hne : ∀ i ∈ s, g i ≠ 0) (h : ∀ i ∈ s, φ i (g i) = 0)
    (hA : (1:R) ∈ A) (hab : (∏ i ∈ s, two K (g i))^a ≤ A^b)
    (hF : ∀ i j, k ≤ i → k ≤ j → delta 1 n (series A B) i j = D)
    (w : ι → ℕ)
    (pad : ∀ j, ∀ i ∈ s, w i * j^n ≤ finrank K ((B^j : Submodule K R).map (φ i).toLinearMap)) :
    n.factorial * (a * ∑ i ∈ s, w i) ≤ b * D := by
  have hh := leading_jump _ _ _ _ b hF
  have hh' := general_monomial (a * ∑ i ∈ s, w i) n
  suffices hcomp : ∀ j : ℕ, ((a * ∑ i ∈ s, w i : ℕ) : ℤ) * j^n ≤
      series A B (k+b) j - series A B k j by
    exact_mod_cast hh'.compare hh ⟨0,fun j _ => hcomp j⟩
  intro j
  let U := A^k * B^j
  have hA' : A.FG := FG.of_finite
  have hB' : B.FG := FG.of_finite
  have : Module.Finite K U := Module.Finite.iff_fg.mpr ((hA'.pow k).mul (hB'.pow j))
  have : Module.Finite K ↥(A^(k+b)*B^j) :=
    Module.Finite.iff_fg.mpr ((hA'.pow (k+b)).mul (hB'.pow j))
  have ha : (1:R) ∈ A^k := by
    simpa only [one_pow] using A.pow_mem_pow hA k
  have he : B^j ≤ U := by
    intro x hx
    simpa only [one_mul] using Submodule.mul_mem_mul ha hx
  have hp : (∏ i ∈ s, two K (g i))^a * U ≤ A^(k+b)*B^j := by
    rw [Nat.add_comm k,pow_add,mul_assoc]
    exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (hab hx) hy
  have hw : (∑ i ∈ s, w i)*j^n ≤ ∑ i ∈ s, finrank K (U.map (φ i).toLinearMap) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (pad j i hi).trans
      (Submodule.finrank_mono (Submodule.map_mono (f:=(φ i).toLinearMap) he))
  have hv := (increments φ g a (U:=U) hne h).2.2.trans (Submodule.finrank_mono hp)
  have hq := (Nat.add_le_add_left (Nat.mul_le_mul_left a hw) (finrank K U)).trans hv
  rw [← Nat.mul_assoc,Nat.add_comm] at hq
  unfold series
  apply le_sub_iff_add_le.mpr
  exact_mod_cast hq

end Koala29.Sections
namespace Koala29.Sections
open Module Finset MvPolynomial Atlas71
open scoped Classical
universe uK
variable {σ τ K L : Type uK} {ι : Type*} [Field K] [Field L] [Algebra K L]
variable [Fintype τ]
variable {B V : Submodule K (MvPolynomial σ K)}
variable (ord : MonomialOrder τ) (ψ : MvPolynomial τ K →ₐ[K] L)

/-- A coordinate section retains the squarefree padding in all remaining variables. -/
theorem in_section (E : τ ↪ σ) (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (h : ∀ j : τ, φ («X» (E j)) = «X» j) (hv : enlarge V ≤ B) :
    enlarge (V.map φ.toLinearMap) ≤ B.map φ.toLinearMap := by
  have hs : φ.comp (rename E) = AlgHom.id _ _ := by
    ext j
    simp [h]
  apply enlarge_le
  rintro _ ⟨p,hp,rfl⟩ e he
  have he' (j : σ) : (e.embDomain E) j ≤ 1 := by
    by_cases hj : j ∈ Set.range E
    · obtain ⟨u,rfl⟩ := hj
      rw [Finsupp.embDomain_apply_self]; exact he u
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hj]; exact Nat.zero_le _
  refine ⟨_,hv (enlarged hp he'),?_⟩
  change φ (p * monomial (e.embDomain E) 1) = φ p * monomial e 1
  rw [map_mul,Finsupp.embDomain_eq_mapDomain,← rename_monomial]
  exact congrArg (fun f => φ p * f) (DFunLike.congr_fun hs (monomial e 1))

include ord ψ in
theorem padded_sections [Module.Finite K V] [Module.Finite K B]
    (hi : Function.Injective ψ) (E : τ ↪ σ)
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (h : ∀ j : τ, φ («X» (E j)) = «X» j) (hv : enlarge V ≤ B) (q : ℕ) :
    finrank K (V.map φ.toLinearMap) * q ^ Fintype.card τ ≤
      finrank K ((B ^ q : Submodule K (MvPolynomial σ K)).map φ.toLinearMap) := by
  rw [Submodule.map_pow,← map_rank hi]
  refine rank_padding ord hi (one_ne_zero : (1:L) ≠ 0) _ ?_ q
  intro p hp e he
  rw [one_mul]
  exact Submodule.mem_map_of_mem (in_section E φ h hv (enlarged hp he))

include ord ψ in
theorem motion_sections {s : Finset ι}
    {A : Submodule K (MvPolynomial σ K)} [Module.Finite K A] [Module.Finite K B]
    [Module.Finite K V] {d : ℕ → ℕ} {a b : ℕ}
    (hi : Function.Injective ψ) (E : ι → τ ↪ σ)
    (φ : ι → MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (h : ∀ i ∈ s, ∀ j : τ, φ i («X» (E i j)) = «X» j) (hv : enlarge V ≤ B)
    (g : ι → MvPolynomial σ K) (hne : ∀ i ∈ s, g i ≠ 0)
    (hz : ∀ i ∈ s, φ i (g i) = 0)
    (hA : (1:MvPolynomial σ K) ∈ A) (hab : (∏ i ∈ s, two K (g i))^a ≤ A^b)
    (hm : Atlas71.Multi.Motion A B ⊥ (Fintype.card τ + 1) d) :
    (Fintype.card τ).factorial * (a * ∑ i ∈ s, finrank K (V.map (φ i).toLinearMap)) ≤
      b * d (Fintype.card τ) := by
  obtain ⟨k,hk⟩ := hm 1 (Fintype.card τ) (Nat.add_comm ..)
  have he : Atlas71.Multi.ranks A B ⊥ = series A B := by
    funext i j
    rw [Atlas71.Multi.ranks,Atlas71.Multi.col_bot]
    rfl
  rw [he] at hk
  exact section_estimate φ g a b _ _ k hne hz hA hab hk _
    (fun j i h' => padded_sections ord ψ hi (E i) (φ i) (h i h') hv j)
end Koala29.Sections

end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasScalar71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ τ R S : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [CommRing R] [CommRing S] [Algebra K R]
  [Algebra E S] [Algebra K S] [IsScalarTower K E S]
variable {A B : Submodule K R} {V : ι → Submodule K R}
variable (E) (π : R →ₐ[K] S)
theorem col_ker (ψ : R →ₐ[K] L) (A : Submodule K R) [Module.Finite K A] :
    col (RingHom.ker ψ) A = finrank K (A.map ψ.toLinearMap) := by
  have he : LinearMap.ker ψ.toLinearMap = (RingHom.ker ψ).restrictScalars K := by
    ext x; rfl
  have hi := image_rank A ψ.toLinearMap
  rw [he] at hi
  rw [col_eq];omega
theorem push_span (δ : S →ₐ[E] L) (A : Submodule K R) :
    (liftSystem E π A).map δ.toLinearMap =
      «over» E (A.map (((δ.restrictScalars K).comp π).toLinearMap)) := by
  rw [liftSystem,Submodule.map_span,«over»]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩;exact ⟨a,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩;exact ⟨π a,⟨a,ha,rfl⟩,rfl⟩
def varied (K : Type) [Field K] {R : Type} [CommRing R] [Algebra K R] (x : R) :=
  Submodule.span K ({1,x} : Set R)
theorem varied_good (x : R) : Good (varied K x) := by
  exact ⟨Submodule.subset_span (by simp),Module.Finite.iff_fg.mpr (Submodule.fg_span (by simp))⟩
variable {θ : MvPolynomial ι K →ₐ[K] E} {z : ι → R}
theorem varied_map (ψ : R →ₐ[K] L)
    (h : ∀ i, ψ (z i) = algebraMap E L (θ (MvPolynomial.X i))) (i : ι) :
    (varied K (z i)).map ψ.toLinearMap = seed θ L i := by
  rw [varied,seed,cube_unit,Submodule.map_span,Submodule.map_span]
  simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,h]
  rfl
theorem seed_col [Infinite K] (hm : RationalModel θ) (ψ : R →ₐ[K] L)
    (h : ∀ i, ψ (z i) = algebraMap E L (θ (MvPolynomial.X i)))
    (A : Submodule K R) [Module.Finite K A] :
    High (fun d => moves ((enumeration ι).map (fun i => varied K (z i))) (col (RingHom.ker ψ))
        (sheet (fun i => varied K (z i)) A d) =
      finrank E («over» E (A.map ψ.toLinearMap))) := by
  let V := fun i => varied K (z i)
  have : ∀ i, Module.Finite K (V i) := fun i => (varied_good (K:=K) (z i)).2
  have he : (fun d => col (RingHom.ker ψ) (sheet V A d)) =
      size (seed θ L) (A.map ψ.toLinearMap) := by
    funext d
    rw [col_ker ψ,size,sheet,sheet,Submodule.map_mul,map_piece]
    have hv : (fun i => (V i).map ψ.toLinearMap) = seed θ L := funext (varied_map E ψ h)
    rw [hv]
  have hh := scalar_size hm (A.map ψ.toLinearMap)
  rw [← he,moves_steps] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasEval71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ τ R S : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [CommRing R] [CommRing S] [Algebra K R]
  [Algebra E S] [Algebra K S] [IsScalarTower K E S]
variable {A B : Submodule K R} {V : ι → Submodule K R}
variable {θ : MvPolynomial ι K →ₐ[K] E} {z : ι → R}
def directions (K : Type) [Field K] {ι R : Type} [Fintype ι] [CommRing R] [Algebra K R]
    (z : ι → R) := (enumeration ι).map (fun i => varied K (z i))
theorem directions_proper (z : ι → R) : ProperList (directions K z) := by
  intro D hD
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hD
  exact varied_good _
theorem directions_length (z : ι → R) :
    (directions K z).length = Fintype.card ι := by
  simp [directions,enumeration]
variable [Infinite K] (E) (π : R →ₐ[K] S) (δ : S →ₐ[E] L)
theorem projection_eval (hm : RationalModel θ)
    (hz : ∀ i, π (z i) = algebraMap E S (θ (MvPolynomial.X i)))
    (l : List (Submodule K R)) (hl : ProperList l)
    (A : Submodule K R) [Module.Finite K A] :
    High (fun d => moves (directions K z ++ l) (col (RingHom.ker ((δ.restrictScalars K).comp π)))
      (sheet (fun i => varied K (z i)) A d) =
      moves (l.map (liftSystem E π)) (col (RingHom.ker δ)) (liftSystem E π A)) := by
  induction l generalizing A with
  | nil =>
    have hh : ∀ i, ((δ.restrictScalars K).comp π) (z i) =
        algebraMap E L (θ (MvPolynomial.X i)) := by
      intro i;change δ (π (z i)) = _;rw [hz,AlgHom.commutes]
    simp only [List.append_nil,List.map_nil,moves]
    rw [col_ker δ,push_span]
    exact seed_col E hm _ hh A
  | cons B l ih =>
    have hB := hl B (List.mem_cons_self ..)
    have := hB.2
    have : Module.Finite K (A*B) :=
      Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=A)).mul Submodule.FG.of_finite)
    have hl' : ProperList l := fun _ h => hl _ (List.mem_cons_of_mem B h)
    apply ((ih hl' (A*B)).both (ih hl' A)).mp
    intro d h
    rw [moves_append,moves_cons,List.map_cons,moves_cons,
      show sheet (fun i => varied K (z i)) A d * B =
      sheet (fun i => varied K (z i)) (A*B) d from mul_assoc _ _ _,← change_mul,
      ← moves_append,h.1,h.2]
variable {κ : Type} [Fintype κ]
theorem piece_direct (U : κ → Submodule K R) (V : ι → Submodule K R) (a : G κ) (b : G ι) :
    piece (Sum.elim U V) (Sum.elim a b) = sheet V (piece U a) b := by
  rw [piece,Fintype.prod_sum_type,sheet,piece,piece,mul_comm]
  rfl
theorem Valid.join {U : κ → Submodule K R} (hu : Valid U)
    (hv : ∀ i, Good (V i)) : Valid (Sum.elim U V) := by
  refine ⟨by rintro (i|i);exact hu.1 _;exact hv _,hu.2.inc ?_⟩
  have he : (fun _ : κ ⊕ ι => (1:ℕ)) = Sum.elim (fun _ => 1) (fun _ => 1) := by
    funext x;cases x <;> rfl
  rw [product,product,he,piece_direct,sheet,mul_comm]
  exact le_prod (product_unit (fun i => (hv i).1))
end Atlas71.Multi
end
end

/- AtlasProjection71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {K E L ι σ τ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Finite σ] [Finite τ]
local notation "R" => MvPolynomial σ K
local notation "S" => MvPolynomial τ E
variable {A B : Submodule K (MvPolynomial σ K)}
variable {l : List (Submodule K (MvPolynomial σ K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {z : ι → MvPolynomial σ K}
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ E}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ E)}
theorem canon_change (hl : ProperList l) (h : ∀ i, ∃ j, π («X» j) = «X» i) :
    Valid (fun i => liftSystem E π (canon l i)) := by
  have h₀ := fun i => ((canon_valid hl).1 i).change_system E π
  have h₁ := fun i => (h₀ i).1
  refine ⟨h₀,ample_coords (product_unit h₁) (fun i => product_le h₁ none ?_)⟩
  obtain ⟨j,hj⟩ := h i
  rw [← hj]
  exact change_mem E π (show «X» j ∈ restrictTotalDegree σ K 1 by simp [mem_restrictTotalDegree])
variable [Infinite K]
theorem projection_kernel (hm : RationalModel θ) (δ : S →ₐ[E] L)
    (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
    (hl : ProperList l) (hd : dim (RingHom.ker ((δ.restrictScalars K).comp π)) ≤
        (directions K z ++ l).length)
    (he : dim (RingHom.ker δ) ≤ l.length) :
    symbol (RingHom.ker ((δ.restrictScalars K).comp π)) (directions K z ++ l) =
      symbol (RingHom.ker δ) (l.map (liftSystem E π)) := by
  have : Infinite E := Infinite.of_injective _ (algebraMap K E).injective
  let U := canon l
  let W := fun i => varied K (z i)
  have hu := canon_valid hl
  have hv := hu.join (V:=W) (fun i => varied_good _)
  have h₁ : ∀ A ∈ directions K z ++ l, ∃ i, Sum.elim U W i = A := by
    intro A hA
    rcases List.mem_append.mp hA with hA|hA
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
      exact ⟨.inr i,rfl⟩
    · obtain ⟨i,hi⟩ := canon_mem hA
      exact ⟨.inl i,hi⟩
  have h₂ : ∀ B ∈ l.map (liftSystem E π), ∃ i, liftSystem E π (U i) = B := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
    obtain ⟨i,hi⟩ := canon_mem hA
    exact ⟨i,congrArg (liftSystem E π) hi⟩
  obtain ⟨k,hk⟩ := High.uniform (symbol_fixed hv h₁ hd)
  obtain ⟨r,hr⟩ := High.uniform (symbol_fixed (canon_change hl h) h₂
    (I:=RingHom.ker δ) (by simpa using he))
  let d : G (Option (Fin l.length)) := fun _ => k+r
  have hD : Good (piece U d) := by
    have : ∀ i, Module.Finite K (U i) := fun i => (hu.1 i).2
    exact ⟨piece_contains (fun i => (hu.1 i).1) _,finite_piece _ _⟩
  have := hD.2
  obtain ⟨s,hs⟩ := (projection_eval E π δ hm hz l hl (piece U d)).uniform
  let e : G ι := fun _ => k+s
  have h₃ := hk (Sum.elim d e) (by
    rintro (i|i)
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _)
  have h₄ := hr d (fun _ => Nat.le_add_left _ _)
  have h₅ := hs e (fun _ => Nat.le_add_left _ _)
  rw [piece_direct] at h₃
  rw [change_piece] at h₅
  exact h₃.symm.trans (h₅.trans h₄)
end Atlas71.Multi
end
end

/- AtlasTranscendence71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {K E L ι σ τ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Finite σ] [Finite τ]
local notation "RkPoly" => MvPolynomial σ K
local notation "S" => MvPolynomial τ E
variable {A B : Submodule K (MvPolynomial σ K)}
variable {l : List (Submodule K (MvPolynomial σ K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {z : ι → MvPolynomial σ K}
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ E}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ E)}
open Algebra
open scoped nonZeroDivisors
theorem quotient_dimension (h : I.IsPrime) :
    trdeg K (RkPoly ⧸ I) = (dim I : Cardinal) := by
  let Q := RkPoly ⧸ I
  have : IsDomain Q := Ideal.Quotient.isDomain I
  obtain ⟨d,g,hg,hfin⟩ := exists_finite_inj_algHom_of_fg K Q
  have hd : dim I = d := by
    simpa [dim,Nat.card_fin] using
      natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
  let N := MvPolynomial (Fin d) K
  let : Algebra N Q := g.toRingHom.toAlgebra
  let : IsScalarTower K N Q := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  let : FaithfulSMul N Q := (faithfulSMul_iff_algebraMap_injective N Q).mpr hg
  let : Module.Finite N Q := hfin
  let : Algebra.IsAlgebraic N Q := Algebra.IsAlgebraic.of_finite N Q
  rw [hd]
  simpa [N,trdeg_eq_zero (R:=N) (A:=Q),Cardinal.mk_fin] using (trdeg_add_eq (A:=Q) K N).symm
theorem rational_trdeg (K D : Type) [Field K] [CommRing D] [IsDomain D] [Algebra K D] :
    trdeg K (FractionRing D) = trdeg K D := by
  let : Algebra.IsAlgebraic D (FractionRing D) := IsLocalization.isAlgebraic _ D⁰
  rw [← trdeg_add_eq K D (A:=FractionRing D),
    trdeg_eq_zero (R:=D) (A:=FractionRing D),add_zero]
theorem parameter_trdeg (K ι : Type) [Field K] [Fintype ι] :
    trdeg K (FractionRing (MvPolynomial ι K)) = (Fintype.card ι : Cardinal) := by
  rw [rational_trdeg]
  simp
theorem project_upper (hj : J.IsPrime) (π : RkPoly →ₐ[K] S) (he : trdeg K E = (Fintype.card ι : Cardinal)) :
    dim (J.comap π) ≤ Fintype.card ι + dim J := by
  let ψ := ((Ideal.Quotient.mkₐ E J).restrictScalars K).comp π
  let f := Ideal.Quotient.liftₐ (J.comap π) ψ
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J (π a) = 0 at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (Ideal.Quotient.eq_zero_iff_mem.mp hx : π a ∈ J)
  have ht := trdeg_le_of_injective f hf
  rw [quotient_dimension (hj.comap π),← trdeg_add_eq K E (A:=S ⧸ J),
    quotient_dimension hj,he] at ht
  exact_mod_cast ht
variable [Infinite K]
theorem project_mixed (hm : RationalModel θ)
    (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
    (hj : J.IsPrime) (hl : ProperList l)
    (hd : dim (J.comap π) ≤ (directions K z ++ l).length)
    (he : dim J ≤ l.length) :
    mixed (J.comap π) (directions K z ++ l) = mixed J (l.map (liftSystem E π)) := by
  let D := S ⧸ J
  let F := FractionRing D
  let δ : S →ₐ[E] F := (IsScalarTower.toAlgHom E D F).comp (Ideal.Quotient.mkₐ E J)
  have hk : RingHom.ker δ = J := by
    ext a
    change algebraMap D F (Ideal.Quotient.mk J a) = 0 ↔ a ∈ J
    rw [map_eq_zero_iff _ (IsFractionRing.injective D F),Ideal.Quotient.eq_zero_iff_mem]
  have hp : RingHom.ker ((δ.restrictScalars K).comp π) = J.comap π := by
    exact congrArg (fun W : Ideal S => W.comap π) hk
  have hh := projection_kernel hm δ hz h hl (by rwa [hp]) (by rwa [hk])
  rw [hp,hk] at hh
  rw [mixed,mixed,hh]
theorem lift_standard (h : ∀ i, ∃ j, π («X» j) = «X» i) :
    Ample (liftSystem E π (standard σ K)) := by
  have hA := (standard_good σ K).change_system E π
  apply ample_coords hA.1
  intro i
  obtain ⟨j,hj⟩ := h i
  rw [← hj]
  exact change_mem E π (show «X» j ∈ restrictTotalDegree σ K 1 by simp [mem_restrictTotalDegree])
theorem project_dimension (hm : RationalModel θ)
    (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
    (hj : J.IsPrime) (he : Algebra.trdeg K E = (Fintype.card ι : Cardinal)) :
    dim (J.comap π) = Fintype.card ι + dim J := by
  have hu := project_upper hj π he
  refine eq_of_le_of_not_lt hu ?_
  intro hh
  let A := standard σ K
  let l := List.replicate (dim J) A
  have hl : ProperList l := ProperList.replicate (standard_good σ K) _
  have hd : dim (J.comap π) < (directions K z ++ l).length := by
    rw [List.length_append,directions_length,List.length_replicate];exact hh
  have hc := project_mixed hm hz h hj hl hd.le (by simp [l])
  have : Infinite E := Infinite.of_injective _ (algebraMap K E).injective
  have hp := deg_positive hj.ne_top ((standard_good σ K).change_system E π) (lift_standard h)
  have hf : ProperList (directions K z ++ l) := fun D hd =>
    (List.mem_append.mp hd).elim (directions_proper z D) (hl D)
  rw [mixed_drop hf hd,List.map_replicate] at hc
  exact (ne_of_gt hp) hc.symm
end Atlas71.Multi
end
end

/- AtlasParameter71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical nonZeroDivisors
variable {K ι σ τ : Type} [Field K]
variable (e : (τ ⊕ ι) ≃ σ)
variable {I : Ideal (MvPolynomial σ K)}
variable {l : List (Submodule K (MvPolynomial σ K))}
abbrev Param (K ι : Type) [Field K] := FractionRing (MvPolynomial ι K)
abbrev coeffMap (K ι : Type) [Field K] :=
  IsScalarTower.toAlgHom K (MvPolynomial ι K) (Param K ι)
def splitEquiv (K : Type) [Field K] :=
  (renameEquiv K e.symm).trans (sumAlgEquiv K τ ι)
def generic (K : Type) [Field K] : MvPolynomial σ K →ₐ[K] MvPolynomial τ (Param K ι) :=
  (mapAlgHom (coeffMap K ι)).comp (splitEquiv e K).toAlgHom
def seedPoly (K : Type) [Field K] (i : ι) : MvPolynomial σ K := «X» (e (.inr i))
def independent (I : Ideal (MvPolynomial σ K)) : Prop :=
  I.comap (aeval (R:=K) (seedPoly e K)) = ⊥
theorem split_left (K : Type) [Field K] (i : τ) :
    splitEquiv e K («X» (e (.inl i))) = «X» i := by
  simp only [splitEquiv,AlgEquiv.trans_apply,renameEquiv_apply,rename_X,
    Equiv.symm_apply_apply,sumAlgEquiv_X_inl]
theorem split_right (K : Type) [Field K] (i : ι) :
    splitEquiv e K (seedPoly e K i) = C («X» i) := by
  simp only [seedPoly,splitEquiv,AlgEquiv.trans_apply,renameEquiv_apply,rename_X,
    Equiv.symm_apply_apply,sumAlgEquiv_X_inr]
theorem split_coeff (f : MvPolynomial ι K) :
    splitEquiv e K (aeval (R:=K) (seedPoly e K) f) = C f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,AlgEquiv.commutes,MvPolynomial.algebraMap_apply,algebraMap_eq]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,aeval_X,split_right,map_mul]
theorem generic_left (K : Type) [Field K] (i : τ) :
    generic e K («X» (e (.inl i))) = «X» i := by
  simp [generic,split_left]
theorem generic_right (K : Type) [Field K] (i : ι) :
    generic e K (seedPoly e K i) = algebraMap (Param K ι) _ (coeffMap K ι («X» i)) := by
  simp [generic,split_right,algebraMap_eq]
theorem generic_injective (K : Type) [Field K] : Function.Injective (generic e K) :=
  (MvPolynomial.map_injective (coeffMap K ι).toRingHom
    (IsFractionRing.injective _ _)).comp (splitEquiv e K).injective
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem generic_prime (hp : I.IsPrime) (hi : independent e I) :
    (I.map (generic e K)).IsPrime ∧ (I.map (generic e K)).comap (generic e K) = I := by
  let M := (MvPolynomial ι K)⁰.map (C (σ:=τ))
  let f := splitEquiv e K
  let g := algebraMap (MvPolynomial τ (MvPolynomial ι K)) (MvPolynomial τ (Param K ι))
  have hf := I.comap_map_of_bijective f f.bijective
  have hP : (I.map f).IsPrime := Ideal.map_isPrime_of_equiv f
  have hm : Disjoint (M : Set (MvPolynomial τ (MvPolynomial ι K))) ↑(I.map f) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ha'
    have hx : aeval (R:=K) (seedPoly e K) a ∈ I := by
      rw [← hf,Ideal.mem_comap]
      rw [show f _ = _ from split_coeff e a]
      exact ha'
    have h₀ : a ∈ I.comap (aeval (R:=K) (seedPoly e K)) := hx
    rw [show _ = _ from hi,Ideal.mem_bot] at h₀
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) h₀
  have hs := IsLocalization.isPrime_of_isPrime_disjoint M (MvPolynomial τ (Param K ι)) _ hP hm
  have ht := IsLocalization.under_map_of_isPrime_disjoint M (MvPolynomial τ (Param K ι)) hP hm
  change (I.map (g.comp f.toRingEquiv.toRingHom)).IsPrime ∧
    (I.map (g.comp f.toRingEquiv.toRingHom)).comap (g.comp f.toRingEquiv.toRingHom) = I
  rw [← Ideal.map_map,← Ideal.comap_comap]
  refine ⟨hs,?_⟩
  exact (congrArg (fun P => Ideal.comap f P) ht).trans hf
theorem generic_cover (x : MvPolynomial τ (Param K ι)) :
    ∃ a b, generic e K a = x * generic e K b ∧ IsUnit (generic e K b) := by
  let M := (MvPolynomial ι K)⁰.map (C (σ:=τ))
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj M x
  let f := splitEquiv e K
  let g := algebraMap (MvPolynomial τ (MvPolynomial ι K)) (MvPolynomial τ (Param K ι))
  refine ⟨f.symm a,f.symm b,?_⟩
  change g (f (f.symm a)) = x * g (f (f.symm b)) ∧ IsUnit (g (f (f.symm b)))
  rw [f.apply_symm_apply,f.apply_symm_apply]
  exact ⟨h.symm,IsLocalization.map_units _ b⟩
variable [Infinite K] [Finite σ] [Finite τ] [Fintype ι]
theorem generic_dimension (hp : I.IsPrime) (hi : independent e I) :
    dim I = Fintype.card ι + dim (I.map (generic e K)) := by
  obtain ⟨hj,hc⟩ := generic_prime e hp hi
  have h := project_dimension (fraction_model K ι) (generic_right e K)
    (fun i => ⟨e (.inl i),generic_left e K i⟩) hj (parameter_trdeg K ι)
  rwa [hc] at h
theorem generic_mixed (hp : I.IsPrime) (hi : independent e I) (hl : ProperList l)
    (hd : dim I ≤ Fintype.card ι + l.length) :
    mixed I (directions K (seedPoly e K) ++ l) =
    mixed (I.map (generic e K)) (l.map (liftSystem (Param K ι) (generic e K))) := by
  obtain ⟨hj,hc⟩ := generic_prime e hp hi
  have hx := generic_dimension e hp hi
  have h := project_mixed (fraction_model K ι) (generic_right e K)
    (fun i => ⟨e (.inl i),generic_left e K i⟩) hj hl
    (by rw [hc,List.length_append,directions_length]; exact hd) (by omega)
  rwa [hc] at h
end Atlas71.Multi
end
end

/- AtlasSeed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical
variable {K ι σ τ : Type} [Field K]
variable {I : Ideal (MvPolynomial σ K)}
variable {l : List (Submodule K (MvPolynomial σ K))}
theorem seed_eq (e : (τ ⊕ ι) ≃ σ) (K : Type) [Field K] :
    aeval (R:=K) (seedPoly e K) = rename (fun i => e (.inr i)) := by
  ext i
  rw [aeval_X,rename_X]; rfl
theorem closed_const {F : Type} [CommRing F] [IsDomain F] [Algebra K F] [IsAlgClosed K]
    {x : F} (ha : IsAlgebraic K x) : ∃ a : K, x = algebraMap K F a := by
  have hi := ha.isIntegral
  have hq : (minpoly K x).leadingCoeff = 1 := minpoly.monic hi
  have h := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
  have ht := minpoly.aeval K x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h,hq,Polynomial.C_1,one_mul,Polynomial.aeval_add,
    Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg] at ht
  exact ⟨_,ht.trans (map_neg _ _).symm⟩
theorem single_independent [IsAlgClosed K] (e : (τ ⊕ Fin 1) ≃ σ) (hp : I.IsPrime)
    (hn : ∀ a : K, seedPoly e K 0 - C a ∉ I) : independent e I := by
  let φ := Ideal.Quotient.mkₐ K I
  have ht : AlgebraicIndependent K (fun i => φ (seedPoly e K i)) := by
    rw [algebraicIndependent_singleton_iff 0]
    intro ha
    obtain ⟨a,he⟩ := closed_const ha
    apply hn a
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact he
  have he : φ.comp (aeval (R:=K) (seedPoly e K)) =
      aeval (R:=K) (fun i => φ (seedPoly e K i)) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
  refine bot_unique (fun f hf => Ideal.mem_bot.mpr (ht ?_))
  rw [map_zero,← he,AlgHom.comp_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
theorem seed_unit [Fintype ι] (E : (Fin 3 ⊕ ι) ≃ σ) (K : Type) [Field K] (i : ι) :
    boxSpace E K 0 0 (unitAt i) = varied K («X» (seedSlot E i) : MvPolynomial σ K) := by
  let _ := Fintype.ofEquiv (Fin 3 ⊕ ι) E
  have he : box E 0 0 (unitAt i) = cubeSet (unitAt (seedSlot E i)) := by
    ext a
    constructor
    · rintro ⟨hd,_,ha⟩ j
      obtain ⟨k,rfl⟩ := E.surjective j
      cases k with
      | inl k =>
        change a (xSlot E k) ≤ _
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl|rfl|rfl <;> omega
      | inr k => simpa [unitAt,seedSlot] using ha k
    · intro h
      have h₁ : ∀ k, a (xSlot E k) = 0 := fun k => Nat.eq_zero_of_le_zero
        (by simpa [xSlot,seedSlot,unitAt] using h (xSlot E k))
      refine ⟨by simp [h₁],by simp [h₁],fun k => ?_⟩
      simpa [unitAt,seedSlot] using h (seedSlot E k)
  rw [boxSpace,he]
  exact cube_unit K _
theorem directions_single {R : Type} [CommRing R] [Algebra K R] (f : Fin 1 → R) :
    directions K f = [varied K (f 0)] := by
  have h : enumeration (Fin 1) = [0] := by
    unfold enumeration
    rw [show (univ : Finset (Fin 1)) = {0} by decide]
    simp
  rw [directions,h]; rfl
theorem directions_pair {R : Type} [CommRing R] [Algebra K R] (f : Fin 2 → R) :
    (directions K f).Perm [varied K (f 0), varied K (f 1)] := by
  have h : (enumeration (Fin 2)).Perm [0,1] := by
    unfold enumeration
    rw [show (univ : Finset (Fin 2)) = [0,1].toFinset by decide]
    exact List.toFinset_toList (by decide)
  exact h.map (fun i => varied K (f i))
end Atlas71.Multi
end
end

/- AtlasGeo71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable {P : Ideal R} {l : List System}
theorem S_varied : S = varied Ω (MvPolynomial.X 3 : R) := by
  have he : (![1,0] : Fin 2 → ℕ) = unitAt 0 := by funext i; fin_cases i <;> simp [unitAt]
  rw [S,he,seed_unit]; rfl
theorem T_varied : T = varied Ω (MvPolynomial.X 4 : R) := by
  have he : (![0,1] : Fin 2 → ℕ) = unitAt 1 := by funext i; fin_cases i <;> simp [unitAt]
  rw [T,he,seed_unit]; rfl
theorem directions_slots_perm : (directions Ω (seedPoly slots Ω)).Perm [S,T] := by
  rw [S_varied,T_varied]
  exact directions_pair (K:=Ω) (seedPoly slots Ω)
theorem directions_slotsS : directions Ω (seedPoly slotsS Ω) = [S] := by
  rw [directions_single,S_varied]
  rfl
theorem directions_slotsT : directions Ω (seedPoly slotsT Ω) = [T] := by
  rw [directions_single,T_varied]
  rfl
theorem independent_slots (hi : seedIdeal P = ⊥) : independent slots P := by
  rw [independent,seed_eq]
  exact hi
theorem independent_slotsS (hp : P.IsPrime) (hi : Nonconstant P 3) : independent slotsS P :=
  single_independent slotsS hp hi
theorem independent_slotsT (hp : P.IsPrime) (hi : Nonconstant P 4) : independent slotsT P :=
  single_independent slotsT hp hi
theorem mixed_slots (hp : P.IsPrime) (hi : seedIdeal P = ⊥) (hl : ProperList l)
    (hd : dim P ≤ 2 + l.length) :
    mixed P (S :: T :: l) = mixed (P.map (generic slots Ω))
      (l.map (liftSystem (Generic 2) (generic slots Ω))) := by
  have hx : dim P ≤ Fintype.card (Fin 2) + l.length := by simpa using hd
  rw [← generic_mixed slots hp (independent_slots hi) hl hx]
  apply mixed_perm ((hl.cons (box_good slots _ _ _ _)).cons (box_good slots _ _ _ _))
    (by simp; omega)
  exact directions_slots_perm.symm.append_right _
theorem mixed_slotsS (hp : P.IsPrime) (hi : Nonconstant P 3) (hl : ProperList l)
    (hd : dim P ≤ 1 + l.length) :
    mixed P (S :: l) = mixed (P.map (generic slotsS Ω))
      (l.map (liftSystem (Generic 1) (generic slotsS Ω))) := by
  have hx : dim P ≤ Fintype.card (Fin 1) + l.length := by simpa using hd
  have he := generic_mixed slotsS hp (independent_slotsS hp hi) hl hx
  rw [directions_slotsS] at he
  exact he
theorem mixed_slotsT (hp : P.IsPrime) (hi : Nonconstant P 4) (hl : ProperList l)
    (hd : dim P ≤ 1 + l.length) :
    mixed P (T :: l) = mixed (P.map (generic slotsT Ω))
      (l.map (liftSystem (Generic 1) (generic slotsT Ω))) := by
  have hx : dim P ≤ Fintype.card (Fin 1) + l.length := by simpa using hd
  have he := generic_mixed slotsT hp (independent_slotsT hp hi) hl hx
  rw [directions_slotsT] at he
  exact he
end Iris71.Geo
end
end
end
