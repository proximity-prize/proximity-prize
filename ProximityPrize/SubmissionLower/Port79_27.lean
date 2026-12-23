import ProximityPrize.SubmissionLower.Jet4_SymbolicPower

/-!
Low window, allocation 01. The derivative and ideal arguments use the public
multi-index Hasse operators, with no perfectness assumption on the field.
The only message parameters in this file are those of the 6979 calculation.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Koala6979.Part27

noncomputable section

open Finset MvPolynomial
open Koala6978.Jet4.AlgGeo
open scoped BigOperators

abbrev Exp4:=Fin 4 →₀ ℕ
abbrev Jets (F:Type*) [Field F]:=MvPolynomial (Fin 4) F

variable {F:Type*} [Field F]

/-- The contraction condition used in the projection argument. Only the
second coordinate needs a degree restriction. -/
def FreePair (P:Ideal (Jets F)) (p:ℕ):Prop:=
  ∀ f ∈ P,(∀ m ∈ f.support,m 2 = 0 ∧ m 3 = 0 ∧ m 1 < p) → f = 0

def Fits (x y z:ℕ) (f:Jets F):Prop:=
  ∀ m ∈ f.support,m 0 + m 1 + m 2 + m 3 ≤ x ∧
    m 1 + 2 * m 2 + 3 * m 3 ≤ y ∧ m 3 ≤ z

private def exp4 (a b c d:ℕ):Exp4:=
  Finsupp.equivFunOnFinite.symm ![a,b,c,d]

private theorem exp4_eta (m:Exp4):exp4 (m 0) (m 1) (m 2) (m 3) = m:=by
  ext i
  fin_cases i <;> simp [exp4]

private theorem exp4_zero_of_order_le_zero {α:Exp4} (h:multiOrder α ≤ 0) :
    α = 0:=by
  ext i
  change α i = 0
  have hi:α i ≤ multiOrder α:=by
    rw [multiOrder_eq_sum_univ]
    exact single_le_sum (f:=fun j:Fin 4 => α j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact le_antisymm (hi.trans h) (Nat.zero_le _)

/-- Cancellation outside the prime preserves all orders, including in the
imperfect coefficient field. -/
theorem cancel_order {P:Ideal (Jets F)} (hp:P.IsPrime)
    {A Q:Jets F} (ha:A ∉ P) {r:ℕ} (h:VanishesTo P (A * Q) r) :
    VanishesTo P Q r:=by
  classical
  by_contra hn
  obtain ⟨α,hα,hbad,hprev,_⟩:=exists_minimal_proper_hasse_cut hn
  let t:Exp4 × Exp4:= (0,α)
  have ht:t ∈ antidiagonal α:=mem_antidiagonal.mpr (zero_add α)
  have rest: (∑ u ∈ (antidiagonal α).erase t,
      hasseDeriv u.1 A * hasseDeriv u.2 Q) ∈ P:=by
    refine P.sum_mem fun u hu => ?_
    obtain ⟨hne,hu'⟩:=mem_erase.mp hu
    have heq:=mem_antidiagonal.mp hu'
    have hpos:0 < multiOrder u.1:=by
      by_contra hz
      have hzero:=exp4_zero_of_order_le_zero (Nat.le_of_not_gt hz)
      rw [hzero,zero_add] at heq
      exact hne (Prod.ext hzero heq)
    have hsum:multiOrder u.1 + multiOrder u.2 = multiOrder α:=by
      rw [← multiOrder_add,heq]
    exact P.mul_mem_left _ (hprev _ (show multiOrder u.2 < multiOrder α by omega))
  have hmem:=h α hα
  rw [hasseDeriv_leibniz,← add_sum_erase _ _ ht] at hmem
  have hm:hasseDeriv 0 A * hasseDeriv α Q ∈ P:= (P.add_mem_iff_left rest).mp hmem
  rw [hasseDeriv_zero] at hm
  exact hbad ((hp.mem_or_mem hm).resolve_left ha)

/-- A maximal transverse exponent gives a nonzero Hasse coefficient
polynomial. Its multiplier at the chosen term is one, in every characteristic. -/
theorem transverse_term {P:Ideal (Jets F)} {p r x y z:ℕ}
    (free:FreePair P p) (hy:y < p) {Q:Jets F}
    (hq:Q ≠ 0) (box:Fits x y z Q) (ord:VanishesTo P Q r) :
    ∃ m ∈ Q.support,r ≤ m 2 + m 3:=by
  classical
  obtain ⟨m,hm,hmax⟩:=Q.support.exists_max_image (fun e => e 2 + e 3)
    (MvPolynomial.support_nonempty.mpr hq)
  refine ⟨m,hm,?_⟩
  by_contra! hsmall
  let α:=exp4 0 0 (m 2) (m 3)
  let β:=exp4 (m 0) (m 1) 0 0
  have hα:multiOrder α < r:=by
    rw [multiOrder_eq_sum_univ,Fin.sum_univ_four]
    simpa [α,exp4] using hsmall
  have hs:hasseDeriv α Q = 0:=by
    apply free (hasseDeriv α Q) (ord α hα)
    intro e he
    have he' :=mem_support_hasseDeriv he
    have hle:=hmax _ he'
    have hij:= (box _ he').2.1
    simp [α,exp4] at hle hij
    omega
  have heq:β + α = m:=by
    ext i
    fin_cases i <;> simp [α,β,exp4]
  have hc:=congrArg (fun f:Jets F => f.coeff β) hs
  change (hasseDeriv α Q).coeff β = (0:Jets F).coeff β at hc
  rw [coeff_hasseDeriv,heq,AddMonoidAlgebra.coeff_zero,Fin.prod_univ_four] at hc
  apply MvPolynomial.mem_support_iff.mp hm
  simpa [α,β,exp4] using hc

/-- Even without counting a single tuple, an undersized residual box
cannot contribute a row. -/
theorem impossible_row {P:Ideal (Jets F)} {p r x y z:ℕ}
    (free:FreePair P p) (hy:y < p) {Q:Jets F}
    (box:Fits x y z Q) (ord:VanishesTo P Q r)
    (small:x < r ∨ y < 2*r):Q = 0:=by
  by_contra hq
  obtain ⟨m,hm,hr⟩:=transverse_term free hy hq box ord
  obtain ⟨hx,hj,_⟩:=box m hm
  omega

/-! Counting with the last coordinate outermost. The raw box may use
max x y as its first bound. The subtracted region is contained even in
the original box when y ≤ x. -/

abbrev Quad:=Σ _d:ℕ,Σ _c:ℕ,Σ _b:ℕ,ℕ

def rectangle (x y z:ℕ):Finset Quad:=
  (range (min z (y / 3) + 1)).sigma fun d =>
    (range ((y - 3*d) / 2 + 1)).sigma fun c =>
      (range (y - 3*d - 2*c + 1)).sigma fun b =>
        range (max x y - d - c - b + 1)

def high (r:ℕ) (q:Quad):Prop:=r ≤ q.2.1 + q.1

instance (r:ℕ) (q:Quad):Decidable (high r q):=
  inferInstanceAs (Decidable (r ≤ q.2.1 + q.1))

def projected (x y z r:ℕ):= (rectangle x y z).filter (high r)

def triRegion (x y l:ℕ):Finset Quad:=
  (range (l + 1)).sigma fun d =>
    (range (l + 1 - d)).sigma fun _ =>
      (range (y - 3*l + 1)).sigma fun _ =>
        range (x - y + 1)

theorem rectangle_mem (x y z a b c d:ℕ) :
    (⟨d,c,b,a⟩:Quad) ∈ rectangle x y z ↔
      a + b + c + d ≤ max x y ∧ b + 2*c + 3*d ≤ y ∧ d ≤ z:=by
  simp only [rectangle,mem_sigma,mem_range]
  omega

private theorem tri_sum (n:ℕ) :
    (∑ d ∈ range n,(n - d)) = (n+1).choose 2:=by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ',Nat.choose_succ_succ',Nat.choose_one_right]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [ih]
    exact Nat.add_comm _ _

theorem tri_card (x y l:ℕ) :
    (triRegion x y l).card = (x-y+1)*(y-3*l+1)*(l+2).choose 2:=by
  simp only [triRegion,card_sigma,card_range,sum_const,smul_eq_mul]
  rw [← sum_mul,tri_sum]
  ring

/-- Count the lost columns before taking the minimum with the source
dimension. The two short-box cases really have zero columns. -/
def sharpBox (x y z r:ℕ):ℕ:=
  if x < r ∨ y < 2*r then 0
  else if y ≤ x ∧ 0 < r then
    let l:=min (min z (y / 3)) (r - 1)
    (rectangle x y z).card - (x-y+1)*(y-3*l+1)*(l+2).choose 2
  else (rectangle x y z).card

theorem projected_card {x y z r:ℕ} (hx:r ≤ x) (hy:2*r ≤ y) :
    (projected x y z r).card ≤ sharpBox x y z r:=by
  unfold sharpBox
  rw [ite_eq_right (by omega)]
  split
  · rename_i h
    let l:=min (min z (y / 3)) (r - 1)
    have hl:l ≤ z ∧ 3*l ≤ y ∧ l < r:=by unfold l; omega
    have sub:triRegion x y l ⊆ (rectangle x y z).filter (fun q => ¬ high r q):=by
      rintro ⟨d,c,b,a⟩ hm
      simp only [triRegion,mem_sigma,mem_range] at hm
      rw [mem_filter,rectangle_mem]
      change _ ∧ ¬ r ≤ c + d
      omega
    have hd:=card_le_card sub
    rw [tri_card] at hd
    have hh:=card_filter_add_card_filter_not (s:=rectangle x y z) (high r)
    change (projected x y z r).card ≤
      (rectangle x y z).card - (x-y+1)*(y-3*l+1)*(l+2).choose 2
    unfold projected
    omega
  · exact card_le_card (filter_subset _ _)

/-- Projection onto the monomials having combined last two exponents ≥ r. -/
def project (V:Submodule F (Jets F)) (x y z r:ℕ) :
    V →ₗ[F] (↥(projected x y z r) → F) where
  toFun Q t:=Q.val.coeff (exp4 t.val.2.2.2 t.val.2.2.1 t.val.2.1 t.val.1)
  map_add' :=by intro Q R; ext t; simp
  map_smul' :=by intro a Q; ext t; simp

theorem project_injective {P:Ideal (Jets F)} {x y z r p:ℕ}
    (free:FreePair P p) (hy:y < p) (V:Submodule F (Jets F))
    (box: ∀ Q ∈ V,Fits x y z Q)
    (ord: ∀ Q ∈ V,VanishesTo P Q r) :
    Function.Injective (project V x y z r):=by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro Q hz
  apply Subtype.ext
  change Q.val = 0
  by_contra hn
  obtain ⟨m,hm,hr⟩:=transverse_term free hy hn (box _ Q.property) (ord _ Q.property)
  have ht: (⟨m 3,m 2,m 1,m 0⟩:Quad) ∈ projected x y z r:=by
    refine mem_filter.mpr ⟨(rectangle_mem ..).mpr ?_,hr⟩
    obtain ⟨hx,hj,ht⟩:=box _ Q.property m hm
    exact ⟨hx.trans (le_max_left _ _),hj,ht⟩
  have hc:=congrFun hz ⟨_,ht⟩
  change Q.val.coeff (exp4 (m 0) (m 1) (m 2) (m 3)) = 0 at hc
  rw [exp4_eta] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

private theorem finrank_zero_of_vanishing (V:Submodule F (Jets F))
    (h: ∀ Q ∈ V,Q = 0):Module.finrank F V = 0:=by
  have hbot:V = ⊥ :=by
    refine le_antisymm ?_ bot_le
    intro Q hQ
    exact (Submodule.mem_bot F).mpr (h Q hQ)
  rw [hbot,finrank_bot]

theorem sharp_rank {P:Ideal (Jets F)} {x y z r p:ℕ}
    (free:FreePair P p) (hy:y < p) (V:Submodule F (Jets F))
    (box: ∀ Q ∈ V,Fits x y z Q)
    (ord: ∀ Q ∈ V,VanishesTo P Q r) :
    Module.finrank F V ≤ sharpBox x y z r:=by
  by_cases hs:x < r ∨ y < 2*r
  · have hz:=finrank_zero_of_vanishing V fun Q hQ =>
      impossible_row free hy (box Q hQ) (ord Q hQ) hs
    exact hz.le.trans (Nat.zero_le _)
  have hinj:=project_injective free hy V box ord
  have hfin:=LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi,Fintype.card_coe] at hfin
  exact hfin.trans (projected_card (by omega) (by omega))

/-! The independent simplex bound is useful on the side x < y. -/

def simplex (x:ℕ):Finset Quad:=
  (range (x+1)).sigma fun d =>
    (range (x-d+1)).sigma fun c =>
      (range (x-d-c+1)).sigma fun b =>
        range (x-d-c-b+1)

private theorem hockey (x k:ℕ) :
    (∑ d ∈ range (x+1),(x-d+k).choose k) = (x+1+k).choose (k+1):=by
  induction x with
  | zero =>
    rw [show 0 + 1 + k = k + 1 by omega]
    simp
  | succ x ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [ih]
    rw [show x.succ + 1 + k = (x+1+k).succ by omega]
    rw [Nat.choose_succ_succ (x+1+k) k]
    exact Nat.add_comm _ _

theorem simplex_card (x:ℕ): (simplex x).card = (x+4).choose 4:=by
  simp only [simplex,card_sigma,card_range]
  have h2 (v:ℕ) :
      (∑ i ∈ range (v+1),(v-i+1)) = (v+2).choose 2:=by
    simpa only [Nat.choose_one_right] using hockey v 1
  have h3 (v:ℕ) :
      (∑ i ∈ range (v+1),(v-i+2).choose 2) = (v+3).choose 3:=
    hockey v 2
  simp_rw [h2,h3]
  exact hockey x 3

theorem simplex_rank (V:Submodule F (Jets F)) {x y z:ℕ}
    (box: ∀ Q ∈ V,Fits x y z Q) :
    Module.finrank F V ≤ (x+4).choose 4:=by
  let π:V →ₗ[F] (↥(simplex x) → F):=
    { toFun:=fun Q t => Q.val.coeff (exp4 t.val.2.2.2 t.val.2.2.1 t.val.2.1 t.val.1)
      map_add' :=by intro Q R; ext t; simp
      map_smul' :=by intro a Q; ext t; simp }
  have hinj:Function.Injective π:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro Q hz
    apply Subtype.ext
    change Q.val = 0
    by_contra hn
    obtain ⟨m,hm⟩:=MvPolynomial.support_nonempty.mpr hn
    have hx:= (box _ Q.property m hm).1
    have ht: (⟨m 3,m 2,m 1,m 0⟩:Quad) ∈ simplex x:=by
      simp only [simplex,mem_sigma,mem_range]
      omega
    have hc:=congrFun hz ⟨_,ht⟩
    change Q.val.coeff (exp4 (m 0) (m 1) (m 2) (m 3)) = 0 at hc
    rw [exp4_eta] at hc
    exact (MvPolynomial.mem_support_iff.mp hm) hc
  have hfin:=LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi,Fintype.card_coe,simplex_card] at hfin
  exact hfin

abbrev sourceSize:ℕ:=1911342284634230
abbrev mass:ℕ:=588000000000000000
abbrev totalCap:ℕ:=32160
abbrev indexCap:ℕ:=13920
abbrev lastCap:ℕ:=4320
abbrev primeSize:ℕ:=2130706433

def perLayer (x y z r:ℕ):ℕ:=
  min sourceSize (min ((x+4).choose 4) (sharpBox x y z r))

def lastDebit (b j:ℕ):ℕ:=max 1 (j - 2*b)

def layerBound (b j i:ℕ):ℕ:=
  if lastCap < i * lastDebit b j then 0 else
    perLayer (totalCap-i*b) (indexCap-i*j) (lastCap-i*lastDebit b j) (i+7)

def prefixBound (b j n:ℕ):ℕ:=
  14 * sourceSize + ∑ k ∈ range n,layerBound b j (k+1)

/-- Symbolic order, with one denominator cleared outside the prime. -/
def LocalOrder (P:Ideal (Jets F)) (Q:Jets F) (r:ℕ):Prop:=
  ∃ s ∉ P,s * Q ∈ P ^ r

theorem hasse_of_local {P:Ideal (Jets F)} (hp:P.IsPrime)
    {Q:Jets F} {r:ℕ} (h:LocalOrder P Q r):VanishesTo P Q r:=by
  have aux (n:ℕ) (f:Jets F) (hf:f ∈ P^n):VanishesTo P f n:=by
    induction n generalizing f with
    | zero => intro α hα; omega
    | succ n ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun x y hx hy => ?_)
      · apply vanishesTo_mul (ih a ha) (r₂:=1)
        intro α hα
        change multiOrder α < 1 at hα
        have hz:=exp4_zero_of_order_le_zero (Nat.le_of_lt_succ hα)
        rwa [hz,hasseDeriv_zero]
      · intro α hα
        rw [map_add]
        exact P.add_mem (hx α hα) (hy α hα)
  obtain ⟨s,hs,hm⟩:=h
  exact cancel_order hp hs (aux r _ hm)

/-- Row k corresponds to the original layer 11+k. The first ten layers
are charged at full size. Only the last-debit lower bound is needed. -/
structure Layers (G:Jets F) (b j:ℕ) (primes:Finset (Ideal (Jets F))) where
  row:ℕ → Submodule F (Jets F)
  nested:Antitone row
  size: ∀ k,Module.finrank F (row k) ≤ sourceSize
  supply: ∃ h,mass ≤ 14*sourceSize + ∑ k ∈ range h,Module.finrank F (row k)
  divisible: ∀ k W,W ∈ row k → G^(k+1) ∣ W
  debit: ∀ k Q,G^(k+1) * Q ∈ row k → Q ≠ 0 →
    (k+1)*lastDebit b j ≤ lastCap ∧
    Fits (totalCap-(k+1)*b) (indexCap-(k+1)*j) (lastCap-(k+1)*lastDebit b j) Q
  prime: ∀ P ∈ primes,P.IsPrime
  avoids: ∀ P ∈ primes,G ∉ P
  orders: ∀ P ∈ primes,∀ k W,W ∈ row k → LocalOrder P W (k+1+7)

namespace Layers

variable {G:Jets F} {b j:ℕ} {primes:Finset (Ideal (Jets F))}
    (L:Layers G b j primes)

def residual (k:ℕ):Submodule F (Jets F):=
  (L.row k).comap (LinearMap.mulLeft F (G^(k+1)))

theorem residual_fits (k:ℕ) (Q:Jets F) (hQ:Q ∈ L.residual k) :
    Fits (totalCap-(k+1)*b) (indexCap-(k+1)*j) (lastCap-(k+1)*lastDebit b j) Q:=by
  by_cases hn:Q = 0
  · subst Q; simp [Fits]
  exact (L.debit k Q hQ hn).2

theorem residual_local (P:Ideal (Jets F)) (hp:P ∈ primes)
    (k:ℕ) (Q:Jets F) (hQ:Q ∈ L.residual k) :
    LocalOrder P Q (k+1+7):=by
  obtain ⟨s,hs,hm⟩:=L.orders P hp k (G^(k+1)*Q) hQ
  refine ⟨s * G^(k+1),fun h => ?_,by rwa [mul_assoc]⟩
  exact L.avoids P hp ((L.prime P hp).mem_of_pow_mem _ (((L.prime P hp).mem_or_mem h).resolve_left hs))

theorem residual_order (P:Ideal (Jets F)) (hp:P ∈ primes)
    (k:ℕ) (Q:Jets F) (hQ:Q ∈ L.residual k) :
    VanishesTo P Q (k+1+7):=
  hasse_of_local (L.prime P hp) (L.residual_local P hp k Q hQ)

theorem layer_rank {P:Ideal (Jets F)} (hp:P ∈ primes)
    (free:FreePair P primeSize) (k:ℕ) :
    Module.finrank F (L.row k) ≤ layerBound b j (k+1):=by
  let V:=L.residual k
  have hy:indexCap-(k+1)*j < primeSize:=
    (Nat.sub_le _ _).trans_lt (by decide)
  have hinj:=project_injective free hy V (L.residual_fits k) (L.residual_order P hp k)
  let _:Module.Finite F V:=Module.Finite.of_injective _ hinj
  let f:= (LinearMap.mulLeft F (G^(k+1))).domRestrict V
  have hle:L.row k ≤ LinearMap.range f:=by
    intro W hW
    obtain ⟨Q,hq⟩:=L.divisible k W hW
    have hq' :Q ∈ V:=by
      change G^(k+1) * Q ∈ L.row k
      rwa [← hq]
    exact ⟨⟨Q,hq'⟩,hq.symm⟩
  have hdim:Module.finrank F (L.row k) ≤ Module.finrank F V:=
    (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le f)
  unfold layerBound
  split
  · rename_i hs
    have hv:Module.finrank F V = 0:=by
      apply finrank_zero_of_vanishing
      intro Q hQ
      by_contra hn
      exact (Nat.not_le_of_lt hs) (L.debit k Q hQ hn).1
    exact hdim.trans hv.le
  · refine le_min (L.size k) (hdim.trans (le_min ?_ ?_))
    · exact simplex_rank V (L.residual_fits k)
    · exact sharp_rank free hy V (L.residual_fits k) (L.residual_order P hp k)

/-- A strict deficit for the n preceding residual layers forces an actual
row in the next layer, by nesting. The same quotient works at all primes. -/
theorem extract_prefix {P:Ideal (Jets F)} (hp:P ∈ primes)
    (free:FreePair P primeSize) {n:ℕ} (short:prefixBound b j n < mass) :
    ∃ Q ∈ L.residual n,Q ≠ 0 ∧
      (n+1)*lastDebit b j ≤ lastCap ∧
      Fits (totalCap-(n+1)*b) (indexCap-(n+1)*j) (lastCap-(n+1)*lastDebit b j) Q ∧
      ∀ R ∈ primes,VanishesTo R Q (n+1+7):=by
  have ex: ∃ W ∈ L.row n,W ≠ 0:=by
    by_contra! hz
    obtain ⟨h,hh⟩:=L.supply
    let d:=fun k => Module.finrank F (L.row k)
    have hsum: (∑ k ∈ range h,d k) ≤ ∑ k ∈ range (n+h),d k:=
      sum_le_sum_of_subset (range_mono (by omega))
    rw [sum_range_add] at hsum
    have hzsum: (∑ k ∈ range h,d (n+k)) = 0:=by
      apply sum_eq_zero
      intro k _
      exact finrank_zero_of_vanishing (L.row (n+k)) fun W hw =>
        hz W (L.nested (Nat.le_add_right n k) hw)
    rw [hzsum,add_zero] at hsum
    have hle: (∑ k ∈ range n,d k) ≤ ∑ k ∈ range n,layerBound b j (k+1):=
      sum_le_sum fun k _ => L.layer_rank hp free k
    exact (Nat.not_le_of_lt short) (hh.trans (Nat.add_le_add_left (hsum.trans hle) _))
  obtain ⟨W,hW,hn⟩:=ex
  obtain ⟨Q,hq⟩:=L.divisible n W hW
  have hnq:Q ≠ 0:=fun h => hn (by rw [hq,h,mul_zero])
  rw [hq] at hW
  exact ⟨Q,hW,hnq,(L.debit n Q hW hnq).1,(L.debit n Q hW hnq).2,
    fun R hr => L.residual_order R hr n Q hW⟩

/-- Using any stronger total mass M, the first n layers can be bounded trivially
by sourceSize each, avoiding any rectangle/projection computation for n ≤ 492. -/
theorem extract_prefix_strong {M : ℕ}
    (hM : ∃ h, M ≤ 14 * sourceSize + ∑ k ∈ range h, Module.finrank F (L.row k))
    {n : ℕ} (short : (14 + n) * sourceSize < M) :
    ∃ Q ∈ L.residual n, Q ≠ 0 ∧
      (n + 1) * lastDebit b j ≤ lastCap ∧
      Fits (totalCap - (n + 1) * b) (indexCap - (n + 1) * j) (lastCap - (n + 1) * lastDebit b j) Q ∧
      ∀ R ∈ primes, VanishesTo R Q (n + 1 + 7) := by
  have ex : ∃ W ∈ L.row n, W ≠ 0 := by
    by_contra! hz
    obtain ⟨h, hh⟩ := hM
    let d := fun k => Module.finrank F (L.row k)
    have hsum : (∑ k ∈ range h, d k) ≤ ∑ k ∈ range (n + h), d k :=
      sum_le_sum_of_subset (range_mono (by omega))
    rw [sum_range_add] at hsum
    have hzsum : (∑ k ∈ range h, d (n + k)) = 0 := by
      apply sum_eq_zero
      intro k _
      exact finrank_zero_of_vanishing (L.row (n + k)) fun W hw =>
        hz W (L.nested (Nat.le_add_right n k) hw)
    rw [hzsum, add_zero] at hsum
    have hle : (∑ k ∈ range n, d k) ≤ n * sourceSize := by
      calc (∑ k ∈ range n, d k) ≤ ∑ _k ∈ range n, sourceSize :=
            sum_le_sum fun k _ => L.size k
        _ = n * sourceSize := by rw [sum_const, card_range, smul_eq_mul]
    have h1 : M ≤ (14 + n) * sourceSize := by
      calc M ≤ 14 * sourceSize + ∑ k ∈ range h, d k := hh
        _ ≤ 14 * sourceSize + n * sourceSize := Nat.add_le_add_left (hsum.trans hle) _
        _ = (14 + n) * sourceSize := by ring
    omega
  obtain ⟨W, hW, hn⟩ := ex
  obtain ⟨Q, hq⟩ := L.divisible n W hW
  have hnq : Q ≠ 0 := fun h => hn (by rw [hq, h, mul_zero])
  rw [hq] at hW
  exact ⟨Q, hW, hnq, (L.debit n Q hW hnq).1, (L.debit n Q hW hnq).2,
    fun R hr => L.residual_order R hr n Q hW⟩

include L in
/-- This also handles termination at the first empty box, without
requiring the caller to extend a table across a long zero tail. -/
theorem no_retention {n:ℕ} (short:prefixBound b j n < mass)
    (stop:lastCap < (n+1)*lastDebit b j ∨
      totalCap-(n+1)*b < n+1+7 ∨ indexCap-(n+1)*j < 2*(n+1+7))
    (free: ∀ P ∈ primes,FreePair P primeSize):primes = ∅ :=by
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  obtain ⟨Q,_,hn,ht,hbox,ho⟩:=L.extract_prefix hp (free _ hp) short
  exact hn (impossible_row (free P hp) ((Nat.sub_le _ _).trans_lt (by decide:indexCap < primeSize))
    hbox (ho P hp) (stop.resolve_left (Nat.not_lt_of_le ht)))

end Layers

/-! Assignment. An incidence includes the chart witness if several charts
lead to the same native prime. Its index is the prime itself. -/

section Assignment

variable {α ι:Type*}

/-- Choose only one witness index per member of the cover. No choice
of a witness is required on an empty family. -/
theorem disjoint_assignment (Γ:Finset α) (I:Finset ι) (R:α → ι → Prop)
    (cover: ∀ a ∈ Γ,∃ i ∈ I,R a i) :
    ∃ bin:ι → Finset α,
      Γ.card = ∑ i ∈ I,(bin i).card ∧
      (∀ i ∈ I,∀ a ∈ bin i,a ∈ Γ ∧ R a i) ∧
      ∀ i j,i ≠ j → Disjoint (bin i) (bin j):=by
  classical
  by_cases empty:Γ = ∅
  · exact ⟨fun _ => ∅,by simp [empty]⟩
  obtain ⟨a,ha⟩:=nonempty_iff_ne_empty.mpr empty
  obtain ⟨d,_,_⟩:=cover a ha
  have hex: ∀ a,∃ i,a ∈ Γ → i ∈ I ∧ R a i:=by
    intro x
    by_cases hx:x ∈ Γ
    · obtain ⟨i,hi,hr⟩:=cover x hx
      exact ⟨i,fun _ => ⟨hi,hr⟩⟩
    · exact ⟨d,fun h => (hx h).elim⟩
  choose f hf using hex
  refine ⟨fun i => Γ.filter (fun x => f x = i),?_,?_,?_⟩
  · exact card_eq_sum_card_fiberwise (f:=f) (fun x hx => (hf x hx).1)
  · intro i _ x hx
    obtain ⟨hx',he⟩:=mem_filter.mp hx
    exact ⟨hx',he ▸ (hf x hx').2⟩
  · intro i j hne
    apply disjoint_left.mpr
    intro x hx hy
    exact hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

/-- After sorting, omit groups of size at most one. All witnesses
at a given index remain valid even when several charts were used. -/
theorem retained_assignment (Γ:Finset α) (I:Finset ι) (R:α → ι → Prop)
    (cover: ∀ a ∈ Γ,∃ i ∈ I,R a i) :
    ∃ (keep:Finset ι) (bin:ι → Finset α),
      keep ⊆ I ∧ Γ.card ≤ I.card + ∑ i ∈ keep,(bin i).card ∧
      (∀ i ∈ keep,2 ≤ (bin i).card ∧ ∀ a ∈ bin i,a ∈ Γ ∧ R a i) ∧
      ∀ i j,i ≠ j → Disjoint (bin i) (bin j):=by
  classical
  obtain ⟨bin,hc,hr,hd⟩:=disjoint_assignment Γ I R cover
  refine ⟨I.filter (fun i => 2 ≤ (bin i).card),bin,filter_subset _ _,?_,?_,hd⟩
  · rw [hc,sum_filter]
    have hone:I.card = ∑ _i ∈ I,(1:ℕ):=by simp
    rw [hone,← sum_add_distrib]
    exact sum_le_sum fun i _ => by split <;> omega
  · intro i hi
    obtain ⟨hi',hh⟩:=mem_filter.mp hi
    exact ⟨hh,hr i hi'⟩

/-- Use the floored maximum, even when no item attains the rational
maximum exactly. For a nonempty set the strict upper bound survives
summation since the total index is at most V. -/
theorem max_floor_price (I:Finset ι) (idx fee:ι → ℕ) (V cap:ℕ)
    (pos: ∀ i ∈ I,0 < idx i) (total: ∑ i ∈ I,idx i ≤ V)
    (rate: ∀ i ∈ I,V * fee i / idx i ≤ cap) :
    ∑ i ∈ I,fee i ≤ cap:=by
  rcases I.eq_empty_or_nonempty with h | h
  · simp [h]
  have strict:V * (∑ i ∈ I,fee i) < (cap+1) * (∑ i ∈ I,idx i):=by
    rw [mul_sum,mul_sum]
    apply sum_lt_sum_of_nonempty h
    intro i hi
    exact (Nat.div_lt_iff_lt_mul (pos i hi)).mp (Nat.lt_succ_of_le (rate i hi))
  by_contra! hn
  apply (Nat.not_le_of_lt strict)
  exact (Nat.mul_le_mul_left _ total).trans
    ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left V hn))

/-- Route each retained prime to an incident block-root factor.
A zero index on *unused* factors is harmless. The incidence bound is
on all primes on that factor, so choices can only lower its bill. -/
theorem prefix_assignment {κ:Type*} (P:Finset ι) (I:Finset κ)
    (onFactor:ι → κ → Prop) [∀ i a,Decidable (onFactor i a)]
    (wt:ι → ℕ) (idx fee:κ → ℕ) (V cap:ℕ)
    (cover: ∀ i ∈ P,∃ a ∈ I,onFactor i a)
    (total: ∑ a ∈ I,idx a ≤ V)
    (pos: ∀ i ∈ P,∀ a ∈ I,onFactor i a → 0 < idx a)
    (cut: ∀ a ∈ I,0 < idx a →
      (∑ i ∈ P with onFactor i a,wt i) ≤ fee a)
    (rate: ∀ a ∈ I,0 < idx a → V * fee a / idx a ≤ cap) :
    (∑ i ∈ P,wt i) ≤ cap:=by
  classical
  let J:=I.filter fun a => 0 < idx a
  have pos' : ∀ a ∈ J,0 < idx a:=fun _ ha => (mem_filter.mp ha).2
  have sub:J ⊆ I:=filter_subset _ _
  have cost:=max_floor_price J idx fee V cap pos'
    ((sum_le_sum_of_subset sub).trans total) (fun a ha => rate a (sub ha) (pos' a ha))
  refine le_trans ?_ cost
  calc
    (∑ i ∈ P,wt i) ≤ ∑ i ∈ P,∑ a ∈ J,if onFactor i a then wt i else 0:=by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨a,ha,hia⟩:=cover i hi
      have ha' :a ∈ J:=mem_filter.mpr ⟨ha,pos i hi a ha hia⟩
      exact (ite_eq_left hia: (if onFactor i a then wt i else 0) = wt i).symm.le.trans
        (single_le_sum (f:=fun b:κ => if onFactor i b then wt i else 0)
          (fun _ _ => Nat.zero_le _) ha')
    _ ≤ ∑ a ∈ J,fee a:=by
      rw [sum_comm]
      apply sum_le_sum
      intro a ha
      rw [← sum_filter]
      exact cut a (sub ha) (pos' a ha)

end Assignment

section Deletions

variable {ι α:Type*}

abbrev delBudget:ℕ:=18066745769382132
abbrev combinedBudget:ℕ:=256600000000000000
abbrev groupBudget:ℕ:=10984662

/-- The two price comparisons use different weights. A large actual
delay needs no surcharge even if its numerical lower bound is small. -/
structure DeletionData (I:Finset ι) where
  b:ι → ℕ
  j:ι → ℕ
  delay:ι → ℕ
  base:ι → ℕ
  extra:ι → ℕ
  bsum: (∑ i ∈ I,b i) ≤ 338
  jsum: (∑ i ∈ I,j i) ≤ 146
  massBound: (10 * 131^3) * (∑ i ∈ I,(b i + 5*j i)*(mass-delay i*sourceSize))
    ≤ 81 * 101794^5
  baseRate: ∀ i ∈ I,121 * base i ≤ 1860000000000000 * (b i + 5*j i)
  extraRate: ∀ i ∈ I,delay i ≤ 89 →
    63 * extra i ≤ 660000000000000 * (b i + 5*j i)

namespace DeletionData

variable {I:Finset ι} (D:DeletionData I)

def slow:=I.filter fun i => D.delay i ≤ 89

def fee (i:ι):=D.base i + if D.delay i ≤ 89 then D.extra i else 0

theorem slow_budget: (∑ i ∈ D.slow,(D.b i + 5*D.j i)) ≤ 94:=by
  have h: (mass-89*sourceSize) * (∑ i ∈ D.slow,(D.b i + 5*D.j i)) ≤
      ∑ i ∈ I,(D.b i + 5*D.j i)*(mass-D.delay i*sourceSize):=by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset (show D.slow ⊆ I from filter_subset _ _))
    refine sum_le_sum fun i hi => ?_
    have he:D.delay i ≤ 89:= (mem_filter.mp hi).2
    rw [Nat.mul_comm (mass - _)]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ he) _)
  have h' := (Nat.mul_le_mul_left _ h).trans D.massBound
  rw [← Nat.mul_assoc] at h'
  change 9394559544674970828112300 * _ ≤ 885311122558477394081754144 at h'
  omega

theorem price_sum: (∑ i ∈ I,D.fee i) ≤ delBudget:=by
  have base:121 * (∑ i ∈ I,D.base i) ≤ 1860000000000000 * 1068:=by
    have h:=sum_le_sum D.baseRate
    rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum] at h
    have hb:=D.bsum
    have hj:=D.jsum
    omega
  have extra:63 * (∑ i ∈ D.slow,D.extra i) ≤ 660000000000000 * 94:=by
    refine le_trans ?_ (Nat.mul_le_mul_left _ D.slow_budget)
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun i hi =>
      D.extraRate i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have hfee: (∑ i ∈ I,D.fee i) =
      (∑ i ∈ I,D.base i) + ∑ i ∈ D.slow,D.extra i:=by
    simp only [fee,slow,sum_filter,sum_add_distrib]
  rw [hfee]
  unfold delBudget
  omega

/-- The same degree budget pays for the candidate native primes. -/
theorem group_sum :
    (∑ i ∈ I,D.b i * (totalCap + D.b i + 1)) ≤ groupBudget:=by
  have h: (∑ i ∈ I,D.b i * (totalCap + D.b i + 1)) ≤
      ∑ i ∈ I,D.b i * (totalCap + 338 + 1):=by
    apply sum_le_sum
    intro i hi
    have hb:= (single_le_sum (f:=D.b) (fun _ _ => Nat.zero_le _) hi).trans D.bsum
    exact Nat.mul_le_mul_left _ (by omega)
  rw [← sum_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ D.bsum)

theorem price_cover (Γ:Finset α) (paid:ι → Finset α)
    (cover: ∀ a ∈ Γ,∃ i ∈ I,a ∈ paid i)
    (per: ∀ i ∈ I,(paid i).card ≤ D.fee i) :
    Γ.card ≤ delBudget:=by
  classical
  have sub:Γ ⊆ I.biUnion paid:=fun a ha => mem_biUnion.mpr (cover a ha)
  exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum per).trans D.price_sum))

end DeletionData

/-- The early DP only needs merges of realizable subproducts. This
induction does not require monotonicity of the cost per factor. -/
theorem early_cover (I:Finset ι) (b j:ι → ℕ) (H:ℕ → ℕ → ℕ)
    (paid:ι → Finset α) (single: ∀ i ∈ I,(paid i).card ≤ H (b i) (j i))
    (merge: ∀ i ∈ I,∀ s ⊆ I,i ∉ s → s.Nonempty →
      H (b i) (j i) + H (∑ k ∈ s,b k) (∑ k ∈ s,j k) ≤
      H (b i + ∑ k ∈ s,b k) (j i + ∑ k ∈ s,j k))
    (Γ:Finset α) (cover: ∀ a ∈ Γ,∃ i ∈ I,a ∈ paid i) :
    Γ.card ≤ H (∑ k ∈ I,b k) (∑ k ∈ I,j k):=by
  classical
  have aux (s:Finset ι) (hs:s ⊆ I) :
      (∑ k ∈ s,(paid k).card) ≤ H (∑ k ∈ s,b k) (∑ k ∈ s,j k):=by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hi' :i ∈ I:=hs (mem_insert_self _ _)
      have hs' :s ⊆ I:=fun _ h => hs (mem_insert_of_mem h)
      rw [sum_insert hi,sum_insert hi,sum_insert hi]
      rcases s.eq_empty_or_nonempty with he | hn
      · simpa [he] using single i hi'
      exact (Nat.add_le_add (single i hi') (ih hs')).trans (merge i hi' s hs' hi hn)
  have sub:Γ ⊆ I.biUnion paid:=fun a ha => mem_biUnion.mpr (cover a ha)
  exact (card_le_card sub).trans (card_biUnion_le.trans (aux I (Subset.refl _)))

end Deletions

section RectangleFormula

/-- Cumulative counts and total lengths of partitions into 1, 2, 3.
The Python certificate computes these two sums by adding one part at a time. -/
def triples (y:ℕ):=
  ∑ d ∈ range (y/3+1),∑ c ∈ range ((y-3*d)/2+1),(y-3*d-2*c+1)

def lengths (y:ℕ):=
  ∑ d ∈ range (y/3+1),∑ c ∈ range ((y-3*d)/2+1),
    ∑ b ∈ range (y-3*d-2*c+1),(d+c+b)

theorem untruncated (x y:ℕ) :
    (rectangle x y (y/3)).card + lengths y = (max x y+1)*triples y:=by
  simp only [rectangle,card_sigma,card_range,min_self,lengths,triples]
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hcst: (max x y + 1) * (y-3*d-2*c+1) =
      ∑ _b ∈ range (y-3*d-2*c+1),(max x y + 1):=by
    rw [sum_const,card_range,smul_eq_mul,mul_comm]
  rw [hcst,← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hd hc hb
  omega

/-- Remove every term beyond the last cap by shifting the exponent
of the last variable by z+1. This shift consumes 3(z+1) units of index. -/
theorem rectangle_tail (x y z:ℕ) (hz:3*(z+1) ≤ y) :
    (rectangle x y (y/3)).card = (rectangle x y z).card +
      (rectangle (max x y-(z+1)) (y-3*(z+1)) ((y-3*(z+1))/3)).card:=by
  simp only [rectangle,card_sigma,card_range,min_self,min_eq_left (show z ≤ y/3 by omega)]
  have hlen:y/3+1 = (z+1) + ((y-3*(z+1))/3+1):=by omega
  rw [hlen,sum_range_add]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  have he:y-3*(z+1+d) = y-3*(z+1)-3*d:=by omega
  have hshift:max x y-(z+1+d) = max (max x y-(z+1)) (y-3*(z+1))-d:=by omega
  rw [he,hshift]

def rectangleCount (x y z:ℕ):=
  let u:=max x y
  let raw:= (u+1)*triples y - lengths y
  if 3*(z+1) ≤ y then
    let v:=y-3*(z+1)
    raw - ((u-z)*triples v - lengths v)
  else raw

theorem rectangle_card (x y z:ℕ) :
    (rectangle x y z).card = rectangleCount x y z:=by
  have full:=untruncated x y
  simp only [rectangleCount]
  split
  · rename_i hz
    have tail:=rectangle_tail x y z hz
    have rem:=untruncated (max x y-(z+1)) (y-3*(z+1))
    rw [show max (max x y-(z+1)) (y-3*(z+1))+1 = max x y-z by omega] at rem
    omega
  · rename_i hz
    have hrect:rectangle x y z = rectangle x y (y/3):=by
      simp only [rectangle,min_eq_right (show y/3 ≤ z by omega),min_self]
    rw [hrect]
    omega

end RectangleFormula

section Chart

private theorem prime_factor {R:Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P:Ideal R} (hp:P.IsPrime)
    (x:R) (hn:x ≠ 0) (hx:x ∈ P) :
    ∃ g:R,Prime g ∧ g ∈ P ∧ g ∣ x:=by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu => exact (hp.ne_top (P.eq_top_of_isUnit_mem hx hu)).elim
  | h₃ c p hc hp' ih =>
    rcases hp.mem_or_mem hx with h | h
    · exact ⟨p,hp',h,dvd_mul_right p c⟩
    obtain ⟨g,hg,hgP,hgc⟩:=ih hc h
    exact ⟨g,hg,hgP,hgc.trans (dvd_mul_left c p)⟩

variable {R:Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- Take the span of the chart witnesses over the infinite constant field
as V, and the last partial derivative as D. The resulting irreducible
factor is regular at every assigned mark. Its cofactor is a unit in
each of the corresponding local rings. -/
theorem common_chart [Infinite F] [Algebra F R] {α:Type*}
    (marks:Finset α) (hne:marks.Nonempty) (M:α → Ideal R)
    {P:Ideal R} (hp:P.IsPrime) (inc: ∀ a ∈ marks,P ≤ M a)
    (V:Submodule F R) (inside: ∀ f ∈ V,f ∈ P) (D:Derivation F R R)
    (reg: ∀ a ∈ marks,∃ f ∈ V,D f ∉ M a) :
    ∃ g q:R,Irreducible g ∧ g ∈ P ∧ g*q ∈ V ∧ D g ∉ P ∧ q ∉ P ∧
      ∀ a ∈ marks,D g ∉ M a ∧ q ∉ M a:=by
  classical
  let bad: ↥marks → Submodule F V:=fun a =>
    ((M a.val).restrictScalars F).comap (D.toLinearMap.domRestrict V)
  have proper: ∀ a,bad a ≠ ⊤ :=by
    intro a he
    obtain ⟨f,hf,hgood⟩:=reg a.val a.property
    have hb: (⟨f,hf⟩:V) ∈ bad a:=by rw [he]; exact Submodule.mem_top
    exact hgood hb
  obtain ⟨x,hx⟩:=Submodule.exists_forall_notMem_of_forall_ne_top bad proper
  have good: ∀ a ∈ marks,D x.val ∉ M a:=fun a ha => hx ⟨a,ha⟩
  obtain ⟨a,ha⟩:=hne
  have hn:x.val ≠ 0:=by
    intro hz
    apply good a ha
    rw [hz,map_zero]
    exact (M a).zero_mem
  obtain ⟨g,hg,hgP,q,hq⟩:=prime_factor hp x.val hn (inside _ x.property)
  have both: ∀ i ∈ marks,D g ∉ M i ∧ q ∉ M i:=by
    intro i hi
    have h:=good i hi
    rw [hq,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h
    have hf:= (M i).mul_mem_right (D q) (inc i hi hgP)
    exact ⟨fun h' => h ((M i).add_mem hf ((M i).mul_mem_left _ h')),
      fun h' => h ((M i).add_mem hf ((M i).mul_mem_right _ h'))⟩
  exact ⟨g,q,hg.irreducible,hgP,by rw [← hq]; exact x.property,
    fun h => (both a ha).1 (inc a ha h),fun h => (both a ha).2 (inc a ha h),both⟩

end Chart

section Blocks

theorem fits_pow {Q:Jets F} {x y z:ℕ}
    (h:Fits x y z Q) (a:ℕ):Fits (a*x) (a*y) (a*z) (Q^a):=by
  induction a with
  | zero => simp [Fits,MvPolynomial.support_one]
  | succ a ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    intro m hm
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_mul] at hm
    obtain ⟨⟨u,v⟩,huv,hn⟩:=exists_ne_zero_of_sum_ne_zero hm
    have hu:u ∈ (Q^a).support:=MvPolynomial.mem_support_iff.mpr
      (fun he => hn (by simp [he]))
    have hv:v ∈ Q.support:=MvPolynomial.mem_support_iff.mpr
      (fun he => hn (by simp [he]))
    have ht:=ih u hu
    have hs:=h v hv
    have he:u + v = m:=mem_antidiagonal.mp huv
    rw [← he]
    simp only [Finsupp.add_apply]
    omega

def blockPower (p r:ℕ):= (2*p+r-1) / r

theorem blockPower_ge (p:ℕ) [Fact p.Prime] {r:ℕ} (hr:0 < r) :
    2*p ≤ r * blockPower p r:=by
  have hd:=Nat.div_add_mod (2*p+r-1) r
  have hm:=Nat.mod_lt (2*p+r-1) hr
  unfold blockPower
  omega

variable (p:ℕ) [Fact p.Prime] [CharP F p]

/-- The height bound is on the native prime. The cleared multiplier
is removed by primariness of the Frobenius power. -/
theorem block_mem {P:Ideal (Jets F)} (hp:P.IsPrime) (height:P.height ≤ 2)
    {Q:Jets F} {r:ℕ} (hr:0 < r) (ord:LocalOrder P Q r) :
    Q^(blockPower p r) ∈ frobeniusIdeal P (p^1):=by
  let _:P.IsPrime:=hp
  obtain ⟨s,hs,h⟩:=ord
  let a:=blockPower p r
  have hpow: (s*Q)^a ∈ P^(2*p^1):=by
    have h' :=Ideal.pow_mem_pow h a
    rw [← pow_mul] at h'
    exact Ideal.pow_le_pow_right (by rw [pow_one]; exact blockPower_ge p hr) h'
  have loc:algebraMap (Jets F) (Localization.AtPrime P) ((s*Q)^a) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P)^(2*p^1):=by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I:=P),← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hpow
  have hf:=mem_frobeniusIdeal_of_mem_maximalIdeal_pow p 1
    (h:=2) (by decide) height loc
  rw [mul_pow] at hf
  exact frobeniusIdeal_isPrimary p 1 (P:=P) (s:=s^a)
    (fun hm => hs (hp.mem_of_pow_mem a hm)) hf

private theorem coord_fits {ι:Type*} (B:Module.Basis ι F (FrobSpace F p 1))
    (j:ι) (u:Fin 4 → Fin (p^1)) {Q:Jets F} {x y z:ℕ}
    (h:Fits x y z Q) :
    Fits (x/p) (y/p) (z/p) (frobCoord p 1 B j u Q):=by
  intro m hm
  have hm' : (p^1) • m + remToFinsupp u ∈ Q.support:=by
    rw [MvPolynomial.mem_support_iff,coeff_frobCoord] at hm
    by_contra hbad
    have hc:=MvPolynomial.notMem_support_iff.mp hbad
    apply hm
    rw [hc,show (⟨0⟩:FrobSpace F p 1) = 0 from rfl,map_zero,Finsupp.zero_apply]
  obtain ⟨ht,hj,hz⟩:=h _ hm'
  simp only [Finsupp.add_apply,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul,
    remToFinsupp_apply,pow_one] at ht hj hz
  have hp:= (Fact.out:p.Prime).pos
  refine ⟨(Nat.le_div_iff_mul_le hp).mpr ?_,(Nat.le_div_iff_mul_le hp).mpr ?_,
    (Nat.le_div_iff_mul_le hp).mpr ?_⟩
  · rw [Nat.mul_comm]
    simp only [Nat.mul_add]
    omega
  · rw [Nat.mul_comm,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm p 2,
      Nat.mul_left_comm p 3]
    omega
  · rw [Nat.mul_comm]
    omega

/-- Choose the nonzero coordinate before looking at any individual prime.
The basis is for the whole coefficient field over its p-th powers. -/
theorem block_root (primes:Finset (Ideal (Jets F)))
    (hp: ∀ P ∈ primes,P.IsPrime) (height: ∀ P ∈ primes,P.height ≤ 2)
    {x y z r:ℕ} {Q:Jets F} (hn:Q ≠ 0) (box:Fits x y z Q) (hr:0 < r)
    (ord: ∀ P ∈ primes,LocalOrder P Q r) :
    ∃ H:Jets F,H ≠ 0 ∧
      Fits (blockPower p r*x/p) (blockPower p r*y/p) (blockPower p r*z/p) H ∧
      ∀ P ∈ primes,H ∈ P:=by
  classical
  let W:=Q^blockPower p r
  have hw:W ≠ 0:=pow_ne_zero _ hn
  let B:=Module.Basis.ofVectorSpace F (FrobSpace F p 1)
  have ex: ∃ j,∃ u:Fin 4 → Fin (p^1),frobCoord p 1 B j u W ≠ 0:=by
    by_contra! hall
    have hz:W ∈ frobeniusIdeal (⊥ :Ideal (Jets F)) (p^1):=
      mem_frobeniusIdeal_of_forall_frobCoord_mem p 1 B _ (fun j u => Ideal.mem_bot.mpr (hall j u))
    have hbot:frobeniusIdeal (⊥ :Ideal (Jets F)) (p^1) ≤ ⊥ :=by
      rw [frobeniusIdeal,Ideal.span_le]
      rintro _ ⟨f,hf,rfl⟩
      rw [Ideal.mem_bot] at hf
      rw [hf,zero_pow (pow_pos (Fact.out:p.Prime).pos 1).ne']
      exact Ideal.zero_mem _
    exact hw (Ideal.mem_bot.mp (hbot hz))
  obtain ⟨j,u,hne⟩:=ex
  refine ⟨_,hne,coord_fits p B j u (fits_pow box (blockPower p r)),fun P hP => ?_⟩
  exact frobCoord_mem_of_mem_frobeniusIdeal p 1 B j u P
    (block_mem p (hp P hP) (height P hP) hr (ord P hP))

end Blocks

theorem prefix_root [CharP F primeSize] {G:Jets F} {b j:ℕ}
    {primes:Finset (Ideal (Jets F))} (L:Layers G b j primes)
    {P:Ideal (Jets F)} (hp:P ∈ primes) (free:FreePair P primeSize)
    (height: ∀ R ∈ primes,R.height ≤ 2)
    {n:ℕ} (short:prefixBound b j n < mass) :
    ∃ H:Jets F,H ≠ 0 ∧
      Fits (blockPower primeSize (n+1+7)*(totalCap-(n+1)*b)/primeSize)
        (blockPower primeSize (n+1+7)*(indexCap-(n+1)*j)/primeSize)
        (blockPower primeSize (n+1+7)*(lastCap-(n+1)*lastDebit b j)/primeSize) H ∧
      ∀ R ∈ primes,H ∈ R:=by
  let _:Fact primeSize.Prime:= ⟨k1_p_prime⟩
  obtain ⟨Q,hQ,hn,_,hbox,_⟩:=L.extract_prefix hp free short
  exact block_root primeSize primes L.prime height hn hbox
    (by omega:0 < n+1+7) (fun R hR => L.residual_local R hR n Q hQ)

/-! Checking the debit field of Layers directly. Maximizing within a
fixed weight first makes the no-cancellation step independent of the
choice of weight. -/

section Debit

def grade (m:Exp4):=m 0 + m 1 + m 2 + m 3
def idx (m:Exp4):=m 1 + 2*m 2 + 3*m 3
def topExp (m:Exp4):=m 3
def wd (w:Exp4 → ℕ) (Q:Jets F):=Q.support.sup w

private theorem leader (w:Exp4 → ℕ) {Q:Jets F} (hn:Q ≠ 0) :
    ∃ m ∈ Q.support,w m = wd w Q ∧
      ∀ u ∈ Q.support,w u = wd w Q → toLex u ≤ toLex m:=by
  classical
  obtain ⟨a,ha,hmax⟩:=Q.support.exists_max_image w (MvPolynomial.support_nonempty.mpr hn)
  have htop:w a = wd w Q:=le_antisymm (Finset.le_sup (f:=w) ha) (Finset.sup_le hmax)
  let S:=Q.support.filter fun m => w m = wd w Q
  have has:S.Nonempty:= ⟨a,mem_filter.mpr ⟨ha,htop⟩⟩
  obtain ⟨m,hm,hlex⟩:=S.exists_max_image toLex has
  obtain ⟨hm',hwm⟩:=mem_filter.mp hm
  exact ⟨m,hm',hwm,fun u hu h => hlex u (mem_filter.mpr ⟨hu,h⟩)⟩

theorem wd_mul (w:Exp4 → ℕ) (add: ∀ u v,w (u+v) = w u + w v)
    {A B:Jets F} (ha:A ≠ 0) (hb:B ≠ 0) :
    wd w A + wd w B ≤ wd w (A*B):=by
  classical
  obtain ⟨a,ha',hwa,ma⟩:=leader w ha
  obtain ⟨b,hb',hwb,mb⟩:=leader w hb
  have step:a+b ∈ (A*B).support:=by
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_mul,
      Finset.sum_eq_single (a,b)]
    · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha') (MvPolynomial.mem_support_iff.mp hb')
    · rintro ⟨u,v⟩ huv hne
      have he:u + v = a + b:=mem_antidiagonal.mp huv
      by_cases hu:u ∈ A.support
      · by_cases hv:v ∈ B.support
        · have hu' :w u ≤ wd w A:=Finset.le_sup (f:=w) hu
          have hv' :w v ≤ wd w B:=Finset.le_sup (f:=w) hv
          have hw:=congrArg w he
          rw [add,add,hwa,hwb] at hw
          have hle:=ma u hu (by omega)
          have hle' :=mb v hv (by omega)
          have heq:u = a:=by
            by_contra hnot
            have hlt:=add_lt_add_of_lt_of_le
              (lt_of_le_of_ne hle (fun h => hnot (toLex.injective h))) hle'
            change toLex (u+v) < toLex (a+b) at hlt
            rw [he] at hlt
            exact (lt_irrefl _ hlt)
          subst u
          exact (hne (Prod.ext rfl (add_left_cancel he))).elim
        · simp [MvPolynomial.notMem_support_iff.mp hv]
      · simp [MvPolynomial.notMem_support_iff.mp hu]
    · exact fun h => (h (mem_antidiagonal.mpr rfl)).elim
  have hle:w (a+b) ≤ wd w (A*B):=Finset.le_sup (f:=w) step
  rwa [add,hwa,hwb] at hle

private theorem wd_pow_mul (w:Exp4 → ℕ) (add: ∀ u v,w (u+v) = w u + w v)
    {A B:Jets F} (ha:A ≠ 0) (hb:B ≠ 0) (k:ℕ) :
    k*wd w A + wd w B ≤ wd w (A^k*B):=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,Nat.succ_mul,Nat.add_comm (k * wd w A),Nat.add_assoc]
    exact (Nat.add_le_add_left ih _).trans (wd_mul w add ha (mul_ne_zero (pow_ne_zero k ha) hb))

theorem fits_iff {x y z:ℕ} {Q:Jets F} :
    Fits x y z Q ↔ wd grade Q ≤ x ∧ wd idx Q ≤ y ∧ wd topExp Q ≤ z:=by
  simp only [wd,Finset.sup_le_iff]
  constructor
  · exact fun h => ⟨fun m hm => (h m hm).1,fun m hm => (h m hm).2.1,
      fun m hm => (h m hm).2.2⟩
  · exact fun h m hm => ⟨h.1 m hm,h.2.1 m hm,h.2.2 m hm⟩

theorem debit_of_product {G Q:Jets F} (hg:G ≠ 0) (hq:Q ≠ 0)
    (ht:1 ≤ wd topExp G) {i:ℕ} (box:Fits totalCap indexCap lastCap (G^i * Q)) :
    i*lastDebit (wd grade G) (wd idx G) ≤ lastCap ∧
    Fits (totalCap-i*wd grade G) (indexCap-i*wd idx G)
      (lastCap-i*lastDebit (wd grade G) (wd idx G)) Q:=by
  obtain ⟨hx,hy,hz⟩:=fits_iff.mp box
  have h₁:= (wd_pow_mul grade (by intros; simp only [grade,Finsupp.add_apply]; omega)
    hg hq i).trans hx
  have h₂:= (wd_pow_mul idx (by intros; simp only [idx,Finsupp.add_apply]; omega)
    hg hq i).trans hy
  have h₃:= (wd_pow_mul topExp (by intros; simp [topExp]) hg hq i).trans hz
  have limit:wd idx G ≤ 2 * wd grade G + wd topExp G:=by
    apply Finset.sup_le
    intro m hm
    have h₄:grade m ≤ wd grade G:=Finset.le_sup (f:=grade) hm
    have h₅:topExp m ≤ wd topExp G:=Finset.le_sup (f:=topExp) hm
    have hpoint:idx m ≤ 2 * grade m + topExp m:=by
      unfold idx grade topExp
      omega
    exact hpoint.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 h₄) h₅)
  have h₆:i*lastDebit (wd grade G) (wd idx G) ≤ i*wd topExp G:=
    Nat.mul_le_mul_left _ (by unfold lastDebit; omega)
  rw [fits_iff]
  omega

end Debit

section FactorAssignment

open scoped Classical

private theorem factor_cover (H:Jets F) (hn:H ≠ 0) :
    ∃ I:Finset (Jets F),(∀ g ∈ I,Irreducible g ∧ g ∣ H) ∧
      (∑ g ∈ I,wd idx g) ≤ wd idx H ∧
      ∀ P:Ideal (Jets F),P.IsPrime → H ∈ P → ∃ g ∈ I,g ∈ P:=by
  induction H using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu =>
    refine ⟨∅,by simp,by simp,fun P hP huP => ?_⟩
    exact (hP.ne_top (P.eq_top_of_isUnit_mem huP hu)).elim
  | h₃ a f ha hf ih =>
    obtain ⟨S,hS,hsum,hcov⟩:=ih ha
    refine ⟨insert f S,?_,?_,?_⟩
    · intro g hg
      rcases mem_insert.mp hg with rfl | h
      · exact ⟨hf.irreducible,dvd_mul_right _ _⟩
      · exact ⟨(hS g h).1,(hS g h).2.trans (dvd_mul_left _ _)⟩
    · have hmul:=wd_mul idx (by intros; simp only [idx,Finsupp.add_apply]; omega)
        hf.ne_zero ha
      by_cases he:f ∈ S
      · rw [insert_eq_of_mem he]
        omega
      · rw [sum_insert he]
        exact (Nat.add_le_add_left hsum _).trans hmul
    · intro P hp hmem
      rcases hp.mem_or_mem hmem with h | h
      · exact ⟨f,mem_insert_self _ _,h⟩
      obtain ⟨g,hg,hgP⟩:=hcov P hp h
      exact ⟨g,mem_insert_of_mem hg,hgP⟩

theorem fits_factor {x y z:ℕ} {g H:Jets F} (hn:H ≠ 0)
    (box:Fits x y z H) (hd:g ∣ H):Fits x y z g:=by
  obtain ⟨q,rfl⟩:=hd
  obtain ⟨hg,hq⟩:=mul_ne_zero_iff.mp hn
  have h₁:=wd_mul grade (by intros; simp only [grade,Finsupp.add_apply]; omega) hg hq
  have h₂:=wd_mul idx (by intros; simp only [idx,Finsupp.add_apply]; omega) hg hq
  have h₃:=wd_mul topExp (by intros; simp [topExp]) hg hq
  rw [fits_iff] at box ⊢
  omega

/-- The block passes through each prime. Drop all factors of index below
two, since they cannot meet a retained prime. -/
theorem root_assignment (primes:Finset (Ideal (Jets F)))
    (hp: ∀ P ∈ primes,P.IsPrime) (free: ∀ P ∈ primes,FreePair P primeSize)
    {x y z:ℕ} {H:Jets F} (hn:H ≠ 0) (box:Fits x y z H)
    (root: ∀ P ∈ primes,H ∈ P)
    (wt:Ideal (Jets F) → ℕ) (fee:Jets F → ℕ) (cap:ℕ)
    (cut: ∀ g:Jets F,Irreducible g → Fits x y z g → 2 ≤ wd idx g →
      (∑ P ∈ primes with g ∈ P,wt P) ≤ fee g)
    (rate: ∀ g:Jets F,Irreducible g → Fits x y z g → 2 ≤ wd idx g →
      y * fee g / wd idx g ≤ cap): (∑ P ∈ primes,wt P) ≤ cap:=by
  obtain ⟨I,hI,hsum,hcov⟩:=factor_cover H hn
  let J:=I.filter (fun g => 2 ≤ wd idx g)
  have sub:J ⊆ I:=filter_subset _ _
  have info (g:Jets F) (hg:g ∈ J) :
      Irreducible g ∧ Fits x y z g ∧ 2 ≤ wd idx g:=
    ⟨(hI g (sub hg)).1,fits_factor hn box (hI g (sub hg)).2,(mem_filter.mp hg).2⟩
  refine prefix_assignment primes J (fun P g => g ∈ P) wt (wd idx) fee y cap ?_
    ((sum_le_sum_of_subset sub).trans (hsum.trans (fits_iff.mp box).2.1)) ?_ ?_ ?_
  · intro P hP
    obtain ⟨g,hg,hgP⟩:=hcov P (hp P hP) (root P hP)
    refine ⟨g,mem_filter.mpr ⟨hg,?_⟩,hgP⟩
    by_contra! hsmall
    apply (hI g hg).1.ne_zero
    apply free P hP g hgP
    intro m hm
    have hi:idx m < 2:= (Finset.le_sup (f:=idx) hm).trans_lt hsmall
    have hp' :2 ≤ primeSize:=by decide
    unfold idx at hi
    omega
  · intro P _ g hg _
    exact (by decide:0 < 2).trans_le (info g hg).2.2
  · intro g hg _
    obtain ⟨a,b,c⟩:=info g hg
    exact cut g a b c
  · intro g hg _
    obtain ⟨a,b,c⟩:=info g hg
    exact rate g a b c

def rootCap (n u:ℕ):=blockPower primeSize (n+1+7)*u/primeSize

def rootBox (b j n:ℕ):K1_13.Shape:=
  ⟨rootCap n (totalCap-(n+1)*b),rootCap n (indexCap-(n+1)*j),
    rootCap n (lastCap-(n+1)*lastDebit b j)⟩

/-- Factorwise input for the last two geometric cuts. -/
def CutPrices (primes:Finset (Ideal (Jets F))) (wt:Ideal (Jets F) → ℕ)
    (box:K1_13.Shape) (cap:ℕ):Prop:=
  ∃ fee:Jets F → ℕ,∀ g:Jets F,Irreducible g → Fits box.b box.j box.t g →
    2 ≤ wd idx g → (∑ P ∈ primes with g ∈ P,wt P) ≤ fee g ∧
    box.j * fee g / wd idx g ≤ cap

/-- The prefix implication, including extraction in the original field and
assignment of native primes to factors. n counts the layers strictly
before the crossing. -/
theorem prefix_count [CharP F primeSize] {G:Jets F} {b j:ℕ}
    {primes:Finset (Ideal (Jets F))} (L:Layers G b j primes)
    (free: ∀ P ∈ primes,FreePair P primeSize)
    (height: ∀ P ∈ primes,P.height ≤ 2)
    {n cap:ℕ} (short:prefixBound b j n < mass) (wt:Ideal (Jets F) → ℕ)
    (prices:CutPrices primes wt (rootBox b j n) cap) :
    (∑ P ∈ primes,wt P) ≤ cap:=by
  rcases primes.eq_empty_or_nonempty with h | ⟨P,hP⟩
  · simp [h]
  obtain ⟨H,hn,box,root⟩:=prefix_root L hP (free P hP) height short
  obtain ⟨fee,cuts⟩:=prices
  exact root_assignment primes L.prime free hn box root wt fee cap
    (fun g hi hf he => (cuts g hi hf he).1)
    (fun g hi hf he => (cuts g hi hf he).2)

end FactorAssignment

section Endpoints

/-- n counts tested layers. At the four exhausted states the next
layer contradicts one of the necessary bounds for a transverse term. -/
theorem empty_at_endpoints {G:Jets F} {b j n:ℕ}
    {primes:Finset (Ideal (Jets F))} (L:Layers G b j primes)
    (free: ∀ P ∈ primes,FreePair P primeSize)
    (short:prefixBound b j n < mass)
    (state: (b = 23 ∧ j = 8 ∧ n = 1339) ∨ (b = 18 ∧ j = 9 ∧ n = 1264) ∨
      (b = 11 ∧ j = 10 ∧ n = 1158) ∨ (b = 12 ∧ j = 10 ∧ n = 1158)) :
    primes = ∅ :=by
  refine L.no_retention short ?_ free
  rcases state with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    decide

theorem crossing_box_17_9:rootBox 17 9 1077 = ⟨25,7,5⟩:=by
  decide

end Endpoints

section Settlement

variable {α ι:Type*}

/-- Combine the four disjoint accounting categories. The coverage
condition can even include duplicate incidences. -/
theorem low_settlement {I:Finset ι} (D:DeletionData I)
    (Γ seed early deleted survivors:Finset α)
    (cover: ∀ a ∈ Γ,a ∈ seed ∨ a ∈ early ∨ a ∈ deleted ∨ a ∈ survivors)
    (seedBound:seed.card ≤ 59600)
    (paid:ι → Finset α) (payment: ∀ a ∈ deleted,∃ i ∈ I,a ∈ paid i)
    (cost: ∀ i ∈ I,(paid i).card ≤ D.fee i)
    (head cap:ℕ) (headBound:early.card ≤ head)
    (budget:head + cap ≤ combinedBudget)
    (groups:Finset (Ideal (Jets F)))
    (groupsBound:groups.card ≤ ∑ i ∈ I,D.b i * (totalCap + D.b i + 1))
    (R:α → Ideal (Jets F) → Prop)
    (witness: ∀ a ∈ survivors,∃ P ∈ groups,R a P) :
    ∃ (keep:Finset (Ideal (Jets F))) (bin:Ideal (Jets F) → Finset α),
      keep ⊆ groups ∧
      (∀ P ∈ keep,2 ≤ (bin P).card ∧ ∀ a ∈ bin P,a ∈ survivors ∧ R a P) ∧
      (∀ P Q,P ≠ Q → Disjoint (bin P) (bin Q)) ∧
      ((∑ P ∈ keep,(bin P).card) ≤ cap →
        Γ.card ≤ 274666745780426394 ∧ Γ.card ≤ 274666745780426394):=by
  classical
  obtain ⟨keep,bin,sub,hs,assigned,hd⟩:=retained_assignment survivors groups R witness
  refine ⟨keep,bin,sub,assigned,hd,fun finalBound => ?_⟩
  have hdel:=D.price_cover deleted paid payment cost
  have hg:=groupsBound.trans D.group_sum
  have hsub:Γ ⊆ seed ∪ (early ∪ (deleted ∪ survivors)):=by
    intro a ha
    simpa only [mem_union] using cover a ha
  have h:= (card_le_card hsub).trans (card_union_le _ _)
  have h' :=card_union_le early (deleted ∪ survivors)
  have h'' :=card_union_le deleted survivors
  unfold delBudget at hdel
  unfold groupBudget at hg
  unfold combinedBudget at budget
  omega

end Settlement


end

end Koala6979.Part27
