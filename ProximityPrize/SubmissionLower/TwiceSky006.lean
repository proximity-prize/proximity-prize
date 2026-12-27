-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky005
import ProximityPrize.SubmissionLower.LiftGate
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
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
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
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
    Atlas71.Lift.HasLift g w U h (47294+h) (3*(h-19))
theorem Packet.lift {g : Decoders} {w : K} {U : Finset K} {h : ℕ}
    (p : Packet g w U h) : Atlas71.Lift.HasLift g w U h (47294+h) (3*(h-19)) := by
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
end Twice
