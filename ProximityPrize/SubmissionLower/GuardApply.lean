import ProximityPrize.SubmissionLower.DuoRows
import ProximityPrize.SubmissionLower.Bound86
import ProximityPrize.SubmissionLower.DuoBudget
import ProximityPrize.SubmissionLower.GuardCost

section Pack
/-! Projection after division by a fixed head polynomial.
We delete a set of low-degree columns where a nonzero quotient cannot be
supported. At larger degrees we may additionally delete the taper bands. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Duo
open Finset MvPolynomial TaperDebit
variable {F : Type*} [Field F]

def quad (m : Exp4) : Quad := ⟨m 3,m 2,m 1,m 0⟩

theorem monomial_quad (m : Exp4) : monomialIndex (quad m) = m := by
  ext i
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hi with rfl|rfl|rfl|rfl <;> rfl

theorem rank_outside (V : Rows F) (A : Poly F) (ha : A ≠ 0)
    (T : Finset Quad) (J : Exp4 → Prop) (q : ℕ)
    (small : ∀ m, J m → m.degree ≤ q)
    (avoid : ∀ Q ∈ V, Q ≠ 0 → ∃ m ∈ Q.support, ¬J m)
    (taper : ∀ Q ∈ V, ∀ m ∈ (A*Q).support, m 1 + m 2 + m 3 ≤ limit m.degree)
    (take : ∀ Q ∈ V, ∀ m ∈ Q.support, ¬J m →
      (m.degree ≤ q ∨ m 1 + m 2 + m 3 ≤ limit (A.totalDegree + m.degree)) → quad m ∈ T) :
    Module.finrank F V ≤ T.card := by
  let f : V →ₗ[F] (↥T → F) :=
    { toFun := fun Q i => Q.val.coeff (monomialIndex i.val)
      map_add' := by intro Q R; ext; simp
      map_smul' := by intro c Q; ext; simp }
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro Q hQ
    apply Subtype.ext
    change Q.val = 0
    by_contra hne
    have visible : ∃ m ∈ Q.val.support, quad m ∈ T := by
      obtain ⟨m,hm,hout⟩ := avoid Q.val Q.property hne
      by_cases lo : m.degree ≤ q
      · exact ⟨m,hm,take _ Q.property m hm hout (Or.inl lo)⟩
      obtain ⟨u,_,v,hv,hw,hu,ht⟩ := TaperProjection.top A Q.val ha hne
      have hh := taper Q.val Q.property _ hw
      rw [← index, map_add, map_add, hu] at hh
      have hwv := (Nat.le_add_left _ _).trans hh
      rw [index] at hwv
      have hbig : q < v.degree := by
        rw [ht]
        exact lt_of_lt_of_le (lt_of_not_ge lo) (le_totalDegree hm)
      exact ⟨v,hv,take _ Q.property v hv (fun h => hbig.not_ge (small v h)) (Or.inr hwv)⟩
    obtain ⟨m,hm,ht⟩ := visible
    have hc := congrFun hQ (⟨quad m,ht⟩ : ↥T)
    change Q.val.coeff (monomialIndex (quad m)) = 0 at hc
    rw [monomial_quad] at hc
    exact mem_support_iff.mp hm hc
  simpa using LinearMap.finrank_le_finrank_of_injective inj

def fits (b j s r : ℕ) (m : Exp4) : Prop :=
  m.degree+b ≤ 32160 ∧ m 1+2*m 2+3*m 3+j ≤ 13920 ∧
  m 2+m 3+s ≤ 6049 ∧ m 2+2*m 3+r ≤ 7679

theorem row_outside (facts : Formulas F) (U : Rows F) (A : Poly F)
    (ha : A ≠ 0) (hs : supported U) (div : ∀ g ∈ U, A ∣ g)
    {b j s r : ℕ} (hb : b ≤ A.totalDegree) (hj : j ≤ A.weightedTotalDegree idx)
    (hsu : s ≤ A.weightedTotalDegree (axis 1)) (hr : r ≤ A.weightedTotalDegree (axis 2))
    (T : Finset Quad) (J : Exp4 → Prop) (q : ℕ)
    (small : ∀ m, J m → m.degree ≤ q)
    (avoid : ∀ Q, A*Q ∈ U → Q ≠ 0 → ∃ m ∈ Q.support, ¬J m)
    (take : ∀ m, fits b j s r m → ¬J m →
      (m.degree ≤ q ∨ m 1+m 2+m 3 ≤ limit (b+m.degree)) → quad m ∈ T) :
    Module.finrank F U ≤ T.card := by
  let L := LinearMap.mulLeft F A
  let V := U.comap L
  let M := ((L.domRestrict V).codRestrict U (fun g => g.property))
  have inj : Function.Injective M := by
    intro g h eq
    have eq' : A * g.val = A * h.val := congrArg Subtype.val eq
    exact Subtype.ext (mul_left_cancel₀ ha eq')
  have surj : Function.Surjective M := by
    rintro ⟨g,hg⟩
    obtain ⟨q,hq⟩ := div g hg
    exact ⟨⟨q,by change A * q ∈ U; rwa [← hq]⟩,Subtype.ext hq.symm⟩
  have he := (LinearEquiv.ofBijective M ⟨inj,surj⟩).finrank_eq
  have fit : ∀ Q ∈ V, ∀ m ∈ Q.support, m.degree+b ≤ 32160 ∧
      m 1 + 2*m 2 + 3*m 3 + j ≤ 13920 ∧
      m 2+m 3+s ≤ 6049 ∧ m 2+2*m 3+r ≤ 7679 := by
    intro Q hQ m hm
    have hq := support_nonempty.mp ⟨m,hm⟩
    have hp := hs (A*Q) hQ
    have h1 : (A*Q).totalDegree ≤ 32160 := Finset.sup_le (fun e he => (hp e he).1)
    have h2 : (A*Q).weightedTotalDegree idx ≤ 13920 := by
      apply Finset.sup_le
      intro e he
      rw [idx_eq]
      exact (hp e he).2.1
    have h3 : (A*Q).weightedTotalDegree (axis 1) ≤ 6049 := by
      apply Finset.sup_le
      intro e he
      rw [axis_eq, one_mul]
      exact (hp e he).2.2.1
    have h4 : (A*Q).weightedTotalDegree (axis 2) ≤ 7679 := by
      apply Finset.sup_le
      intro e he
      rw [axis_eq]
      exact (hp e he).2.2.2.1
    rw [totalDegree_mul_of_isDomain ha hq] at h1
    rw [facts.wtadd _ ha hq] at h2 h3 h4
    have q1 : m.degree ≤ Q.totalDegree := le_totalDegree hm
    have q2 := le_weightedTotalDegree idx hm
    have q3 := le_weightedTotalDegree (axis 1) hm
    have q4 := le_weightedTotalDegree (axis 2) hm
    rw [idx_eq] at q2
    rw [axis_eq,one_mul] at q3
    rw [axis_eq] at q4
    omega
  rw [← he]
  refine rank_outside V A ha T J q small (fun Q hQ => avoid Q hQ) ?_ ?_
  · exact fun Q hQ m hm => (hs (A*Q) hQ m hm).2.2.2.2
  intro Q hQ m hm hnot hvis
  apply take m (fit Q hQ m hm) hnot
  exact hvis.imp_right (fun h => h.trans (anti (by omega)))

end Duo
end Pack

section Pack
/-! Quotient rows after division by a forced power, and the sum test shared
by the packed, direct and terminal chart cases. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Duo
open Finset MvPolynomial TaperDebit
variable {F : Type*} [Field F]

def outside (d «X» «Y» «Z» i : ℕ) (m : Exp4) : Prop :=
  if «Z» = 0 then i ≤ m 2+m 3 else
  let c := Koala6979.Part41.box86 ⟨«X»,«Y»,«Z»⟩ (i+d-3)
  ¬(m.degree ≤ c.b ∧ m 1+2*m 2+3*m 3 ≤ c.j ∧ m 3 ≤ c.t)

def rowPrice (F : Type*) [Field F] (b j d «X» «Y» «Z» : ℕ) (cost : ℕ → ℕ) : Prop :=
  ∀ i, 0 < i → i*b ≤ 32160 → i*j ≤ 13920 →
    ∀ (V : Rows F) (A : Poly F), A ≠ 0 → i*b ≤ A.totalDegree →
      Module.finrank F V ≤ count → Module.finrank F V ≤ Koala6979.Proof07.Prefix.simplexFast (32160-i*b) →
      (∀ Q ∈ V, ∀ m ∈ (A*Q).support, m 1 + m 2 + m 3 ≤ limit m.degree) →
      (∀ Q ∈ V, ∀ m ∈ Q.support, fits (i*b) (i*j) i (2*i) m) →
      (∀ Q ∈ V, Q ≠ 0 → ∃ m ∈ Q.support, outside d «X» «Y» «Z» i m) →
      Module.finrank F V ≤ cost i

theorem guard_row (facts : Formulas F) (U : Rows F) (A : Poly F)
    (ha : A ≠ 0) (hs : supported U) (hc : Module.finrank F U ≤ count)
    (div : ∀ g ∈ U, A ∣ g) {b j d «X» «Y» «Z» i : ℕ} (hi : 0 < i)
    (hb : i*b ≤ A.totalDegree) (hj : i*j ≤ A.weightedTotalDegree idx)
    (hsu : i ≤ A.weightedTotalDegree (axis 1)) (hr : 2*i ≤ A.weightedTotalDegree (axis 2))
    {cost : ℕ → ℕ} (pay : rowPrice F b j d «X» «Y» «Z» cost)
    (avoid : ∀ Q, A*Q ∈ U → Q ≠ 0 → ∃ m ∈ Q.support, outside d «X» «Y» «Z» i m) :
    Module.finrank F U ≤ if 32160 < i*b ∨ 13920 < i*j then 0 else cost i := by
  let L := LinearMap.mulLeft F A
  let V := U.comap L
  let M := ((L.domRestrict V).codRestrict U (fun g => g.property))
  have inj : Function.Injective M := by
    intro g h eq
    have eq' : A * g.val = A * h.val := congrArg Subtype.val eq
    exact Subtype.ext (mul_left_cancel₀ ha eq')
  have surj : Function.Surjective M := by
    rintro ⟨g,hg⟩
    obtain ⟨q,hq⟩ := div g hg
    exact ⟨⟨q,by change A * q ∈ U; rwa [← hq]⟩,Subtype.ext hq.symm⟩
  have he := (LinearEquiv.ofBijective M ⟨inj,surj⟩).finrank_eq
  have fit : ∀ Q ∈ V, ∀ m ∈ Q.support, m.degree+i*b ≤ 32160 ∧
      m 1 + 2*m 2 + 3*m 3 + i*j ≤ 13920 ∧
      m 2+m 3+i ≤ 6049 ∧ m 2+2*m 3+2*i ≤ 7679 := by
    intro Q hQ m hm
    have hq := support_nonempty.mp ⟨m,hm⟩
    have hp := hs (A*Q) hQ
    have h1 : (A*Q).totalDegree ≤ 32160 := Finset.sup_le (fun e he => (hp e he).1)
    have h2 : (A*Q).weightedTotalDegree idx ≤ 13920 := by
      apply Finset.sup_le
      intro e he
      rw [idx_eq]
      exact (hp e he).2.1
    have h3 : (A*Q).weightedTotalDegree (axis 1) ≤ 6049 := by
      apply Finset.sup_le
      intro e he
      rw [axis_eq, one_mul]
      exact (hp e he).2.2.1
    have h4 : (A*Q).weightedTotalDegree (axis 2) ≤ 7679 := by
      apply Finset.sup_le
      intro e he
      rw [axis_eq]
      exact (hp e he).2.2.2.1
    rw [totalDegree_mul_of_isDomain ha hq] at h1
    rw [facts.wtadd _ ha hq] at h2 h3 h4
    have q1 : m.degree ≤ Q.totalDegree := le_totalDegree hm
    have q2 := le_weightedTotalDegree idx hm
    have q3 := le_weightedTotalDegree (axis 1) hm
    have q4 := le_weightedTotalDegree (axis 2) hm
    rw [idx_eq] at q2
    rw [axis_eq,one_mul] at q3
    rw [axis_eq] at q4
    omega
  rw [← he]
  split
  · rename_i bad
    have ht : V = ⊥ := by
      apply eq_bot_iff.mpr
      intro Q hQ
      change Q = 0
      by_contra ne
      obtain ⟨m,hm⟩ := support_nonempty.mpr ne
      have := fit Q hQ m hm
      omega
    rw [ht]
    simp
  · refine pay i hi (by omega) (by omega) V A ha hb (he.le.trans hc) ?_ ?_ fit ?_
    · rw [← facts.choose]
      apply facts.simplex
      intro Q hQ m hm
      have h := (fit Q hQ m hm).1
      rw [grade] at h
      omega
    · exact fun Q hQ m hm => (hs (A*Q) hQ m hm).2.2.2.2
    · exact fun Q hQ => avoid Q hQ

theorem guard_reject {U : ℕ → Rows F} {N : ℕ} (facts : Formulas F) (data : Data U N)
    {g : Poly F} (hg : g ≠ 0) {d b j «X» «Y» «Z» n : ℕ}
    (hd : d ≤ N) (hb : b ≤ g.totalDegree) (hj : j ≤ g.weightedTotalDegree idx)
    (ht : 1 ≤ g.degreeOf 3) (divide : ∀ i, ∀ Q ∈ U (d+i), g^i ∣ Q)
    (avoid : ∀ i, 0 < i → ∀ Q, g^i*Q ∈ U (d+i) → Q ≠ 0 →
      ∃ m ∈ Q.support, outside d «X» «Y» «Z» i m)
    {cost : ℕ → ℕ} (pay : rowPrice F b j d «X» «Y» «Z» cost)
    (stop : 32160 < (n+1)*b ∨ 13920 < (n+1)*j)
    (budget : d*count + running cost n < bound) : False := by
  have high := data.mass
  rw [← Nat.add_sub_of_le hd, sum_range_add] at high
  have init : (∑ i ∈ range d, Module.finrank F (U (i+1))) ≤ d*count := by
    refine (sum_le_sum (s:=range d) (fun i _ => data.cap (i+1))).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  let price := fun i => if 32160 < (i+1)*b ∨ 13920 < (i+1)*j then 0 else cost (i+1)
  have tail : (∑ i ∈ range (N-d), Module.finrank F (U (d+i+1))) ≤
      ∑ i ∈ range (N-d), price i := by
    apply sum_le_sum
    intro i _
    rw [Nat.add_assoc]
    have h := power facts idx hg (i+1)
    obtain ⟨hs,hr⟩ := limits ht
    refine guard_row facts _ (g^(i+1)) (pow_ne_zero _ hg) (data.support _) (data.cap _)
      (divide _) (Nat.succ_pos _) ((Nat.mul_le_mul_left _ hb).trans_eq h.1.symm)
      ((Nat.mul_le_mul_left _ hj).trans_eq h.2.symm) ?_ ?_ pay (avoid _ (Nat.succ_pos _))
    · rw [(power facts (axis 1) hg _).2]
      exact Nat.le_mul_of_pos_right _ hs
    · rw [(power facts (axis 2) hg _).2,Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ hr
  have drop : ∑ i ∈ range (N-d), price i ≤ ∑ i ∈ range n, price i := by
    by_cases hn : N-d ≤ n
    · exact sum_le_sum_of_subset (range_mono hn)
    apply le_of_eq
    symm
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    have h : n+1 ≤ i+1 := by simp only [mem_range] at hi; omega
    unfold price
    exact ite_eq_left (stop.imp (fun t => t.trans_le (Nat.mul_le_mul_right _ h))
      (fun t => t.trans_le (Nat.mul_le_mul_right _ h)))
  rw [running_sum] at budget
  apply budget.not_ge
  exact high.trans (Nat.add_le_add init (tail.trans (drop.trans
    (sum_le_sum (fun i _ => by unfold price; split <;> omega)))))

#print axioms guard_row
#print axioms guard_reject
end Duo
end Pack

section Pack
/-!
Two injective projections. For a chart the deleted inner rectangle starts
at degree zero, and we charge only taper bands above its highest degree.
For a terminal quotient we project away a small triangular prism.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Duo
open Finset MvPolynomial TaperDebit
variable {F : Type*} [Field F]

private theorem filtered {ts : List ℕ} {U V : ℕ} (test : ℕ → Bool)
    (h : ordered ts U = true) (le : U ≤ V) :
    ordered (ts.filter test) V = true := by
  induction ts generalizing U V with
  | nil => rfl
  | cons t ts ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.filter_cons]
    split
    · simp only [ordered,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨h.1.trans le,ih h.2 le_rfl⟩
    · exact ih h.2 (h.1.trans le)

private theorem above {ts : List ℕ} {U δ y z u v f c b a k : ℕ}
    (hmask : ∀ t ∈ ts, δ+k < t)
    (h : (⟨f,c,b,a⟩:Quad) ∈ bandsOut δ y z u v ts U) : k < a+b+c+f := by
  induction ts generalizing U with
  | nil => simp [bandsOut] at h
  | cons t ts ih =>
    rw [bandsOut,mem_union] at h
    rcases h with h|h
    · split at h
      · rename_i hh
        simp only [includeBand,decide_eq_true_eq] at hh
        have ht : (y-(limit t+1))/2 ≤ z := by omega
        have := (removed_mem hh.1 hh.2.1 hh.2.2.1 ht h).1
        have := hmask t List.mem_cons_self
        omega
      · simp at h
    · exact ih (fun s hs => hmask s (List.mem_cons_of_mem _ hs)) h

theorem rank_chart (facts : Formulas F) (V : Rows F) (A : Poly F) (ha : A ≠ 0)
    {δ y u v B J «Z» : ℕ} (hd : δ ≤ A.totalDegree) (hu : y ≤ u+v+1)
    (taper : ∀ Q ∈ V, ∀ m ∈ (A*Q).support, m 1 + m 2 + m 3 ≤ limit m.degree)
    (fit : ∀ Q ∈ V, ∀ m ∈ Q.support, m.degree+δ ≤ 32160 ∧ m 1+2*m 2+3*m 3 ≤ y ∧
      m 3 ≤ v/2 ∧ m 2+m 3 ≤ u ∧ m 2+2*m 3 ≤ v)
    (avoid : ∀ Q ∈ V, Q ≠ 0 → ∃ m ∈ Q.support,
      ¬(m.degree ≤ B ∧ m 1+2*m 2+3*m 3 ≤ J ∧ m 3 ≤ «Z»)) :
    Module.finrank F V ≤ chartCost δ y u v B J «Z» := by
  unfold chartCost
  dsimp only
  split
  · rename_i small
    have ht : V = ⊥ := by
      apply eq_bot_iff.mpr
      intro Q hQ
      change Q = 0
      by_contra ne
      obtain ⟨m,hm,hn⟩ := avoid Q hQ ne
      have := fit Q hQ m hm
      omega
    rw [ht]
    simp
  let x := 32160-δ
  let z := v/2
  let a := min x B
  let c := min a (min y J)
  let f := min z «Z»
  let U := max u (c/2)
  let W := max v ((c+f)/2)
  let T := clipped x y z U W
  let E := bandsOut δ y z U W (paidSpans δ a) 32161
  let I := rectangle a c f
  have hs : ordered (paidSpans δ a) 32161 = true :=
    filtered _ (by decide : ordered guardSpans 32161 = true) le_rfl
  have mask : ∀ t ∈ paidSpans δ a, δ+a < t := by
    intro t ht
    exact of_decide_eq_true (List.mem_filter.mp ht).2
  have hE : E ⊆ T := by
    rintro ⟨l,k,j,i⟩ hp
    obtain ⟨h1,_,h2⟩ := out_mem hs hp
    exact clipped_mem ⟨by omega,h2⟩
  have hI : I ⊆ T \ E := by
    rintro ⟨l,k,j,i⟩ hp
    rw [show I = rectangle a c f by rfl,rect_mem] at hp
    refine mem_sdiff.mpr ⟨clipped_mem (by omega),?_⟩
    intro h
    have := above mask h
    omega
  let P : Exp4 → Prop := fun m => m.degree ≤ a ∧ m 1+2*m 2+3*m 3 ≤ c ∧ m 3 ≤ f
  have av : ∀ Q ∈ V, Q ≠ 0 → ∃ m ∈ Q.support, ¬P m := by
    intro Q hQ h
    obtain ⟨m,hm,hout⟩ := avoid Q hQ h
    exact ⟨m,hm, by unfold P; omega⟩
  refine (rank_outside V A ha ((T \ E) \ I) P a (fun _ h => h.1) av taper ?_).trans ?_
  · intro Q hQ m hm hout hv
    have h := fit Q hQ m hm
    unfold P at hout
    rw [grade] at h hout hv
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨clipped_mem (by omega),?_⟩,?_⟩
    · intro hit
      unfold quad at hit
      rcases hv with hv|hv
      · exact (above mask hit).not_ge hv
      · exact (out_mem hs hit).2.1.not_ge (hv.trans (anti (by omega)))
    · unfold quad I
      rw [rect_mem]
      omega
  · rw [card_sdiff_of_subset hI,card_sdiff_of_subset hE]
    unfold T E I
    rw [clipped_card (by omega : y ≤ U+W+1),out_card δ y z U W hs,facts.rect,facts.rect]
    exact le_rfl


private theorem tri (n : ℕ) :
    (∑ i ∈ range n,(n-i)) = (n+1).choose 2 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ',Nat.choose_succ_succ',Nat.choose_one_right]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [ih]
    exact Nat.add_comm _ _

private def prism (x y z u v i : ℕ) : Finset Quad :=
  if y ≤ x ∧ 0 < i then
    let l := min (min (i-1) z) (min (y/3) (min u (v/2)))
    (range (l+1)).sigma fun f =>
      (range (l+1-f)).sigma fun _ =>
        (range (y-3*l+1)).sigma fun _ => range (x-y+1)
  else ∅

private theorem prism_card (x y z u v i : ℕ) :
    (prism x y z u v i).card = exhaustedLoss x y z u v i := by
  unfold prism exhaustedLoss
  split
  · dsimp only
    simp only [card_sigma,card_range,sum_const,smul_eq_mul,← sum_mul,tri,Nat.choose_two_right,Nat.add_sub_cancel]
    ring
  · rfl

private theorem prism_mem {x y z u v i f c b a : ℕ}
    (h : (⟨f,c,b,a⟩:Quad) ∈ prism x y z u v i) :
    (⟨f,c,b,a⟩:Quad) ∈ clipped x y z u v ∧ c+f < i := by
  unfold prism at h
  split at h
  · simp only [mem_sigma,mem_range] at h
    exact ⟨clipped_mem (by omega),by omega⟩
  · simp at h

theorem rank_exhausted (facts : Formulas F) (V : Rows F) (A : Poly F) (ha : A ≠ 0)
    {δ y u v i : ℕ} (_hd : δ ≤ A.totalDegree) (hu : y ≤ u+v+1)
    (taper : ∀ Q ∈ V, ∀ m ∈ (A*Q).support, m 1 + m 2 + m 3 ≤ limit m.degree)
    (fit : ∀ Q ∈ V, ∀ m ∈ Q.support, m.degree+δ ≤ 32160 ∧ m 1+2*m 2+3*m 3 ≤ y ∧
      m 3 ≤ v/2 ∧ m 2+m 3 ≤ u ∧ m 2+2*m 3 ≤ v)
    (avoid : ∀ Q ∈ V, Q ≠ 0 → ∃ m ∈ Q.support, i ≤ m 2+m 3) :
    Module.finrank F V ≤ exhaustedCost δ y u v i := by
  unfold exhaustedCost
  dsimp only
  split
  · rename_i small
    have ht : V = ⊥ := by
      apply eq_bot_iff.mpr
      intro Q hQ
      change Q = 0
      by_contra ne
      obtain ⟨m,hm,hn⟩ := avoid Q hQ ne
      have h := fit Q hQ m hm
      rw [grade] at h
      omega
    rw [ht]
    simp
  let x := 32160-δ
  let z := v/2
  let I := prism x y z u v i
  let T := clipped x y z u v
  have sub : I ⊆ T := by
    rintro ⟨l,k,j,p⟩ h
    exact (prism_mem h).1
  let P : Exp4 → Prop := fun m => m.degree ≤ x ∧ m 2+m 3 < i
  have av : ∀ Q ∈ V, Q ≠ 0 → ∃ m ∈ Q.support, ¬P m := by
    intro Q hQ h
    obtain ⟨m,hm,hout⟩ := avoid Q hQ h
    exact ⟨m,hm,fun he => he.2.not_ge hout⟩
  refine (rank_outside V A ha (T \ I) P x (fun _ h => h.1) av taper ?_).trans ?_
  · intro Q hQ m hm hout _
    obtain ⟨h,hfit⟩ := fit Q hQ m hm
    have h' : m.degree ≤ x := by omega
    rw [grade] at h
    refine mem_sdiff.mpr ⟨clipped_mem ⟨by omega,hfit⟩,?_⟩
    intro hp
    unfold quad at hp
    exact hout ⟨h',(prism_mem hp).2⟩
  · rw [card_sdiff_of_subset sub]
    unfold T I
    rw [clipped_card hu,prism_card,facts.rect]

end Duo
end Pack

section Pack
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Duo
open Finset MvPolynomial TaperDebit
variable {F : Type*} [Field F]

theorem rowPrice_actual (facts : Formulas F) (b j d «X» «Y» «Z» : ℕ) :
    rowPrice F b j d «X» «Y» «Z» (guardCost b j d «X» «Y» «Z») := by
  intro i _ _ _ V A ha hb _ _ hT hFit avoid
  let y := 13920-i*j
  let v := 7679-2*i
  let u := max (6049-i) (y-v-1)
  have hu : y ≤ u+v+1 := by unfold u; omega
  have fit : ∀ Q ∈ V, ∀ m ∈ Q.support, m.degree+i*b ≤ 32160 ∧
      m 1+2*m 2+3*m 3 ≤ y ∧ m 3 ≤ v/2 ∧ m 2+m 3 ≤ u ∧ m 2+2*m 3 ≤ v := by
    intro Q hQ m hm
    have h := hFit Q hQ m hm
    unfold fits at h
    dsimp only [u,v,y]
    omega
  by_cases h : «Z» = 0
  · simp only [outside,guardCost,h,ite_true] at avoid ⊢
    exact rank_exhausted facts V A ha hb hu hT fit avoid
  · simp only [outside,guardCost,h,ite_false] at avoid ⊢
    exact rank_chart facts V A ha hb hu hT fit avoid

theorem reject_actual {U : ℕ → Rows F} {N : ℕ} (facts : Formulas F) (data : Data U N)
    {g : Poly F} (hg : g ≠ 0) {d b j «X» «Y» «Z» n : ℕ}
    (hd : d ≤ N) (hb : b ≤ g.totalDegree) (hj : j ≤ g.weightedTotalDegree idx)
    (ht : 1 ≤ g.degreeOf 3) (divide : ∀ i, ∀ Q ∈ U (d+i), g^i ∣ Q)
    (avoid : ∀ i, 0 < i → ∀ Q, g^i*Q ∈ U (d+i) → Q ≠ 0 →
      ∃ m ∈ Q.support, outside d «X» «Y» «Z» i m)
    (test : guardTest b j d «X» «Y» «Z» n = true) : False := by
  have h := of_decide_eq_true test
  exact guard_reject facts data hg hd hb hj ht divide avoid
    (rowPrice_actual facts b j d «X» «Y» «Z») h.1 h.2

#print axioms rowPrice_actual
#print axioms reject_actual
end Duo
end Pack
