import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Ring

/-! Low window for 6979, allocation 01. The geometric inputs are local to each
    lemma. In particular projection needs just one surviving prime. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Koala6979.Part28
noncomputable section
open Finset
open scoped BigOperators

abbrev Exp4:=Fin 4 →₀ ℕ
abbrev Row (K:Type*) [CommSemiring K]:=MvPolynomial (Fin 4) K

def Fits (x y z:ℕ) (m:Exp4):Prop:=
  m 0 + m 1 + m 2 + m 3 ≤ x ∧ m 1 + 2 * m 2 + 3 * m 3 ≤ y ∧ m 3 ≤ z

section Projection
open MvPolynomial
variable {K:Type*} [Field K]

/-- Denominator-cleared symbolic power membership. -/
def AtLeast (P:Ideal (Row K)) (r:ℕ) (f:Row K):Prop:=
  ∃ s:Row K,s ∉ P ∧ s * f ∈ P ^ r

theorem AtLeast.of_local {P:Ideal (Row K)} [P.IsPrime] {r:ℕ} {f:Row K}
    (h:algebraMap (Row K) (Localization.AtPrime P) f ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ r):AtLeast P r f:=by
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I:=P),← Ideal.map_pow,
    IsLocalization.mem_map_algebraMap_iff P.primeCompl] at h
  obtain ⟨⟨⟨g,hg⟩,s⟩,heq⟩:=h
  have hinj:Function.Injective (algebraMap (Row K) (Localization.AtPrime P)):=
    IsLocalization.injective (Localization.AtPrime P)
      (le_nonZeroDivisors_of_noZeroDivisors fun h₀ => (Ideal.mem_primeCompl_iff.mp h₀) P.zero_mem)
  have hs: (s:Row K) * f = g:=by
    apply hinj
    rw [map_mul]
    simpa [mul_comm] using heq
  exact ⟨s.val,Ideal.mem_primeCompl_iff.mp s.property,hs.symm ▸ hg⟩

theorem AtLeast.cancel {P:Ideal (Row K)} (hp:P.IsPrime)
    {r:ℕ} {u f:Row K} (h:AtLeast P r (u * f)) (hu:u ∉ P) :
    AtLeast P r f:=by
  obtain ⟨s,hs,hsf⟩:=h
  exact ⟨s * u,fun h' => (hp.mem_or_mem h').elim hs hu,by rwa [mul_assoc]⟩

private theorem partial_pow (P:Ideal (Row K)) (i:Fin 4) (n:ℕ) :
    ∀ f ∈ P ^ (n + 1),pderiv i f ∈ P ^ n:=by
  induction n with
  | zero => intro f _; simp [Ideal.one_eq_top]
  | succ n ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ ha
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hb (ih a ha)
    · intro a b ha hb
      rw [map_add]
      exact Ideal.add_mem _ ha hb

/-- Differentiate before clearing the second denominator. Only s² is needed. -/
theorem AtLeast.differentiate {P:Ideal (Row K)} (hp:P.IsPrime)
    {r:ℕ} {f:Row K} (h:AtLeast P (r + 1) f) (i:Fin 4) :
    AtLeast P r (pderiv i f):=by
  obtain ⟨s,hs,hsf⟩:=h
  refine ⟨s * s,fun h' => (hp.mem_or_mem h').elim hs hs,?_⟩
  have h₁:=partial_pow P i r _ hsf
  have h₂:s * f ∈ P ^ r:=Ideal.pow_le_pow_right (Nat.le_succ r) hsf
  have h₃:= (P ^ r).sub_mem ((P ^ r).mul_mem_left s h₁)
    ((P ^ r).mul_mem_right (pderiv i s) h₂)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h₃
  have he:s * (s * pderiv i f + f * pderiv i s) - s * f * pderiv i s =
      s * s * pderiv i f:=by ring
  exact he ▸ h₃

/-- Only the bounded contraction to the first two variables is used. -/
def FreeBelow (P:Ideal (Row K)) (p:ℕ):Prop:=
  ∀ f ∈ P,(∀ m ∈ f.support,m 1 < p ∧ m 2 = 0 ∧ m 3 = 0) → f = 0

private theorem partial_ne {p:ℕ} [CharP K p] {f:Row K} {m:Exp4}
    (hm:m ∈ f.support) (i:Fin 4) (hpos:0 < m i) (hlt:m i < p) :
    pderiv i f ≠ 0:=by
  let n:=m - Finsupp.single i 1
  have hnm:n + Finsupp.single i 1 = m:=by
    ext j
    by_cases hj:j = i
    · subst j
      simp only [n,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same]
      omega
    · simp [n,Finsupp.single_eq_of_ne hj]
  have hni:n i + 1 = m i:=by
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
      congrArg (fun u:Exp4 => u i) hnm
  have hc: (m i:K) ≠ 0:=by
    intro hz
    exact hlt.not_ge (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff K p _).mp hz))
  apply MvPolynomial.support_nonempty.mp
  refine ⟨n,mem_support_iff.mpr ?_⟩
  rw [coeff_pderiv,hnm,← Nat.cast_add_one,hni]
  exact mul_ne_zero (mem_support_iff.mp hm) hc

/-- A nonzero row has a term surviving the projection. The argument also
    works over an imperfect base. No geometric splitting is used. -/
theorem high_term {P:Ideal (Row K)} (hp:P.IsPrime) {p:ℕ} [CharP K p]
    (hfree:FreeBelow P p) (r:ℕ) (f:Row K) (hf:f ≠ 0)
    (hord:AtLeast P r f)
    (hcap: ∀ m ∈ f.support,m 1 + 2 * m 2 + 3 * m 3 < p) :
    ∃ m ∈ f.support,r ≤ m 2 + m 3:=by
  induction r generalizing f with
  | zero =>
    obtain ⟨m,hm⟩:=support_nonempty.mpr hf
    exact ⟨m,hm,Nat.zero_le _⟩
  | succ r ih =>
    have hmem:f ∈ P:=by
      obtain ⟨s,hs,hsf⟩:=hord
      have h₁:s * f ∈ P ^ 1:=Ideal.pow_le_pow_right (by omega:1 ≤ r + 1) hsf
      rw [pow_one] at h₁
      exact (hp.mem_or_mem h₁).resolve_left hs
    have hex: ∃ i:Fin 4,(i = 2 ∨ i = 3) ∧ pderiv i f ≠ 0:=by
      by_contra hn
      apply hf
      apply hfree f hmem
      intro m hm
      have h:=hcap m hm
      refine ⟨by omega,?_,?_⟩
      · by_contra h₂
        exact hn ⟨2,Or.inl rfl,partial_ne (p:=p) hm 2 (by omega) (by omega)⟩
      · by_contra h₃
        exact hn ⟨3,Or.inr rfl,partial_ne (p:=p) hm 3 (by omega) (by omega)⟩
    obtain ⟨i,hi,hne⟩:=hex
    have up (m:Exp4) (hm:m ∈ (pderiv i f).support) :
        m + Finsupp.single i 1 ∈ f.support:=by
      rw [mem_support_iff,coeff_pderiv] at hm
      exact mem_support_iff.mpr fun hz => hm (by rw [hz,zero_mul])
    have hb (m:Exp4) (hm:m ∈ (pderiv i f).support) :
        m 1 + 2 * m 2 + 3 * m 3 < p:=by
      have h:=hcap _ (up m hm)
      simp only [Finsupp.add_apply] at h
      omega
    obtain ⟨m,hm,hdeg⟩:=ih _ hne (hord.differentiate hp i) hb
    refine ⟨_,up m hm,?_⟩
    rcases hi with rfl | rfl <;> simp only [Finsupp.add_apply,Finsupp.single_eq_same] <;> omega

private theorem detected_finrank (U:Submodule K (Row K)) (C:Finset Exp4)
    (hC: ∀ f ∈ U,f ≠ 0 → ∃ m ∈ f.support,m ∈ C) :
    Module.finrank K U ≤ C.card:=by
  classical
  let π:U →ₗ[K] (↥C → K):=
    { toFun:=fun f m => f.val.coeff m.val
      map_add' :=by intro f g; ext m; simp
      map_smul' :=by intro a f; ext m; simp }
  have hinj:Function.Injective π:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    apply Subtype.ext
    change f.val = 0
    by_contra hne
    obtain ⟨m,hm,hc⟩:=hC f.val f.property hne
    exact mem_support_iff.mp hm (congrFun hf ⟨m,hc⟩)
  let _:Module.Finite K U:=Module.Finite.of_injective π hinj
  have h:Module.finrank K U ≤ Module.finrank K (↥C → K):=
    LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi,Fintype.card_coe] at h

private theorem nonzero_row_of_pos_finrank (U:Submodule K (Row K))
    (h:0 < Module.finrank K U): ∃ f ∈ U,f ≠ 0:=by
  by_contra hn
  have hzero:=detected_finrank U ∅ (fun f hf hne => (hn ⟨f,hf,hne⟩).elim)
  rw [Finset.card_empty] at hzero
  exact h.not_ge hzero

/-- The high coefficient map is injective on the whole divided subspace. -/
theorem projected_finrank {P:Ideal (Row K)} (hp:P.IsPrime) {p:ℕ} [CharP K p]
    (hfree:FreeBelow P p) {x y z r:ℕ} (hy:y < p)
    (U:Submodule K (Row K)) (hord: ∀ f ∈ U,AtLeast P r f)
    (hbox: ∀ f ∈ U,∀ m ∈ f.support,Fits x y z m)
    (C:Finset Exp4) (hC: ∀ m,Fits x y z m → r ≤ m 2 + m 3 → m ∈ C) :
    Module.finrank K U ≤ C.card:=by
  apply detected_finrank
  intro f hf hne
  obtain ⟨m,hm,hr⟩:=high_term hp hfree r f hne (hord f hf)
    (fun m hm => (hbox f hf m hm).2.1.trans_lt hy)
  exact ⟨m,hm,hC m (hbox f hf m hm) hr⟩
end Projection

section Counting
private abbrev Slot:=ℕ × ℕ × (Σ _:ℕ,ℕ)

private def slots (x y l:ℕ):Finset Slot:=
  range (x-y+1) ×ˢ (range (y-3*l+1) ×ˢ (range (l+1)).sigma (fun t => range (t+1)))

private theorem mem_slots {x y l a b t u:ℕ} :
    ((a,b,⟨t,u⟩):Slot) ∈ slots x y l ↔
      a < x-y+1 ∧ b < y-3*l+1 ∧ t < l+1 ∧ u < t+1:=by
  simp only [slots,mem_product,mem_sigma,mem_range]

private def pack:Slot → Exp4
  | (a,b,⟨t,u⟩) => Finsupp.equivFunOnFinite.symm (fun i =>
      match i.val with
      | 0 => a
      | 1 => b
      | 2 => u
      | _ => t-u)

private theorem triangle (l:ℕ) :
    (∑ t ∈ range (l+1),(t+1)) = (l+1)*(l+2)/2:=by
  have h:2 * (∑ t ∈ range (l+1),(t+1)) = (l+1)*(l+2):=by
    induction l with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.mul_add,ih]
      ring
  omega

def debit (x y l:ℕ):ℕ:= (x-y+1)*((y-3*l+1)*((l+1)*(l+2)/2))

/-- This is a lower bound for discarded columns of an *untapered* box.
    The triangular parameter t is the sum of the two high exponents. -/
theorem debit_le {x y z r l:ℕ} (hxy:y ≤ x) (hl:l ≤ z)
    (hj:3*l ≤ y) (hr:l < r) (C:Finset Exp4)
    (hC: ∀ m,Fits x y z m → m ∈ C) :
    debit x y l ≤ (C.filter fun m => ¬ r ≤ m 2 + m 3).card:=by
  have hcard: (slots x y l).card = debit x y l:=by
    simp only [slots,card_product,card_sigma,card_range,triangle,debit]
  rw [← hcard]
  refine card_le_card_of_injOn pack ?_ ?_
  · rintro ⟨a,b,t,u⟩ h
    change ((a,b,⟨t,u⟩):Slot) ∈ slots x y l at h
    obtain ⟨ha,hb,ht,hu⟩:=mem_slots.mp h
    apply mem_filter.mpr
    constructor
    · apply hC
      change a+b+u+(t-u) ≤ x ∧ b+2*u+3*(t-u) ≤ y ∧ t-u ≤ z
      omega
    · change ¬ r ≤ u + (t-u)
      omega
  · rintro ⟨a,b,t,u⟩ h ⟨a',b',t',u'⟩ h' he
    change ((a,b,⟨t,u⟩):Slot) ∈ slots x y l at h
    change ((a',b',⟨t',u'⟩):Slot) ∈ slots x y l at h'
    have hut:u < t+1:= (mem_slots.mp h).2.2.2
    have hut' :u' < t'+1:= (mem_slots.mp h').2.2.2
    have ha:a = a' :=congrArg (fun m:Exp4 => m 0) he
    have hb:b = b' :=congrArg (fun m:Exp4 => m 1) he
    have hu:u = u' :=congrArg (fun m:Exp4 => m 2) he
    have hd:t-u = t'-u' :=congrArg (fun m:Exp4 => m 3) he
    have ht:t = t' :=by omega
    subst a'; subst b'; subst t'; subst u'
    rfl

/-- `raw` bounds the untruncated rectangle, `cap` is an independent
    upper bound such as the original support size or simplex count. -/
def projected (x y z r raw cap:ℕ):ℕ:=
  if x < r ∨ y < 2*r then 0
  else if y ≤ x ∧ 0 < r then
    min cap (raw - debit x y (min z (min (y/3) (r-1))))
  else min cap raw

theorem sharp_projected_count {K:Type*} [Field K] {P:Ideal (Row K)}
    (hp:P.IsPrime) {p:ℕ} [CharP K p] (hfree:FreeBelow P p)
    {x y z r raw cap:ℕ} (hy:y < p) (U:Submodule K (Row K))
    (hord: ∀ f ∈ U,AtLeast P r f)
    (hbox: ∀ f ∈ U,∀ m ∈ f.support,Fits x y z m)
    (hcap:Module.finrank K U ≤ cap)
    (C:Finset Exp4) (hC: ∀ m,Fits x y z m → m ∈ C)
    (hraw:C.card ≤ raw) :
    Module.finrank K U ≤ projected x y z r raw cap:=by
  classical
  unfold projected
  split
  · rename_i hzero
    have h:=projected_finrank hp hfree hy U hord hbox ∅ (by
      intro m hm hr
      unfold Fits at hm
      exfalso
      omega)
    simpa using h
  · have h:=projected_finrank hp hfree hy U hord hbox
      (C.filter fun m => r ≤ m 2 + m 3)
      (fun m hm hr => mem_filter.mpr ⟨hC m hm,hr⟩)
    have hpart:=card_filter_add_card_filter_not (s:=C) (fun m => r ≤ m 2 + m 3)
    split
    · rename_i hpos
      let l:=min z (min (y/3) (r-1))
      have hd:=debit_le (r:=r) (l:=l) hpos.1 (min_le_left _ _)
        (by dsimp [l]; omega) (by dsimp [l]; omega) C hC
      exact le_min hcap (by change Module.finrank K U ≤ raw - debit x y l; omega)
    · exact le_min hcap (by omega)
end Counting

section Rectangle
abbrev Triple:=ℕ × ℕ × ℕ
def len3 (q:Triple):=q.1 + q.2.1 + q.2.2

def triples (y:ℕ):Finset Triple:=
  let s:=range (y+1)
  (s ×ˢ (s ×ˢ s)).filter fun q => q.1 + 2*q.2.1 + 3*q.2.2 ≤ y

theorem mem_triples {y a b c:ℕ}: (a,b,c) ∈ triples y ↔ a + 2*b + 3*c ≤ y:=by
  simp only [triples,mem_filter,mem_product,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨by omega,h⟩⟩

def count3 (y:ℕ):= (triples y).card
def moment3 (y:ℕ):= ∑ q ∈ triples y,len3 q

def rectCount (x y z:ℕ):ℕ:=
  ∑ q ∈ (triples y).filter (fun q => q.2.2 ≤ z),(max x y + 1 - len3 q)

private theorem moment_formula (y w:ℕ) (hw:y ≤ w) :
    (∑ q ∈ triples y,(w - len3 q)) = w * count3 y - moment3 y:=by
  have h: (∑ q ∈ triples y,(w - len3 q)) + moment3 y = w * count3 y:=by
    unfold moment3 count3
    rw [← sum_add_distrib]
    calc
      _ = ∑ _q ∈ triples y,w:=by
        apply sum_congr rfl
        rintro ⟨a,b,c⟩ ht
        have h:=mem_triples.mp ht
        change w - (a+b+c) + (a+b+c) = w
        omega
      _ = _:=by rw [sum_const,smul_eq_mul,Nat.mul_comm]
  omega

/-- Removing the translate by z+1 copies of the third indexed variable
    shifts both the index and the total-length moment. -/
theorem rectCount_eq (x y z:ℕ) :
    rectCount x y z = (max x y + 1) * count3 y - moment3 y -
      (if 3*z+3 ≤ y then
        (max x y - z) * count3 (y-3*z-3) - moment3 (y-3*z-3) else 0):=by
  let tail:= (triples y).filter (fun q => ¬ q.2.2 ≤ z)
  let f:=fun q:Triple => max x y + 1 - len3 q
  have hpart:rectCount x y z + (∑ q ∈ tail,f q) =
      (max x y + 1) * count3 y - moment3 y:=
    (sum_filter_add_sum_filter_not (triples y) (fun q => q.2.2 ≤ z) f).trans
      (moment_formula y (max x y + 1) (by omega))
  split
  · rename_i hz
    have ht: (∑ q ∈ tail,f q) =
        (max x y - z) * count3 (y-3*z-3) - moment3 (y-3*z-3):=by
      rw [← moment_formula (y-3*z-3) (max x y-z) (by omega)]
      refine sum_bij (fun q _ => (q.1,q.2.1,q.2.2-(z+1))) ?_ ?_ ?_ ?_
      · rintro ⟨a,b,c⟩ h
        simp only [tail,mem_filter,mem_triples] at h
        change (a,b,c-(z+1)) ∈ triples (y-3*z-3)
        rw [mem_triples]
        omega
      · rintro ⟨a,b,c⟩ h ⟨a',b',c'⟩ h' he
        simp only [tail,mem_filter,mem_triples] at h h'
        simp only [Prod.mk.injEq] at he ⊢
        omega
      · rintro ⟨a,b,c⟩ h
        have hh:=mem_triples.mp h
        refine ⟨(a,b,c+(z+1)),?_,?_⟩
        · simp only [tail,mem_filter,mem_triples]
          omega
        · simp
      · rintro ⟨a,b,c⟩ h
        simp only [tail,mem_filter,mem_triples] at h
        change max x y + 1 - (a+b+c) = max x y - z - (a+b+(c-(z+1)))
        omega
    omega
  · rename_i hz
    have ht:tail = ∅ :=by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,b,c⟩ h
      simp only [tail,mem_filter,mem_triples] at h
      omega
    rw [ht,sum_empty] at hpart
    omega

private def unpack (v:Σ _:Triple,ℕ):Exp4:=
  Finsupp.equivFunOnFinite.symm (fun i =>
    match i.val with
    | 0 => v.2
    | 1 => v.1.1
    | 2 => v.1.2.1
    | _ => v.1.2.2)

theorem rect_cover (x y z:ℕ) :
    ∃ C:Finset Exp4,(∀ m,Fits x y z m → m ∈ C) ∧ C.card ≤ rectCount x y z:=by
  classical
  let d:= ((triples y).filter fun q => q.2.2 ≤ z).sigma
    (fun q => range (max x y + 1 - len3 q))
  refine ⟨d.image unpack,?_,?_⟩
  · intro m hm
    obtain ⟨h₁,h₂,h₃⟩:=hm
    refine mem_image.mpr ⟨⟨(m 1,m 2,m 3),m 0⟩,?_,?_⟩
    · refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_triples.mpr h₂,h₃⟩,mem_range.mpr ?_⟩
      change m 0 < max x y + 1 - (m 1 + m 2 + m 3)
      omega
    · ext i
      have hi:i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3:=by omega
      rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · refine card_image_le.trans ?_
    simp only [d,card_sigma,card_range,rectCount,le_refl]
end Rectangle

section Simplex
private theorem staircase (n r:ℕ) :
    (∑ i ∈ range (n+1),(i+r).choose r) = (n+(r+1)).choose (r+1):=by
  induction n with
  | zero => simp
  | succ n ih =>
    have h:=Nat.choose_succ_succ' (n+(r+1)) r
    rw [sum_range_succ,ih,show n.succ+r = n+(r+1) by omega,
      show n.succ+(r+1) = (n+(r+1))+1 by omega]
    omega

private abbrev Cumulative:=Σ _:ℕ,Σ _:ℕ,Σ _:ℕ,ℕ

private def increments (v:Cumulative):Exp4:=
  Finsupp.equivFunOnFinite.symm (fun i =>
    match i.val with
    | 0 => v.2.2.2
    | 1 => v.2.2.1 - v.2.2.2
    | 2 => v.2.1 - v.2.2.1
    | _ => v.1 - v.2.1)

theorem simplex_cover (x:ℕ): ∃ C:Finset Exp4,
    (∀ m:Exp4,m 0 + m 1 + m 2 + m 3 ≤ x → m ∈ C) ∧ C.card ≤ (x+4).choose 4:=by
  classical
  let d:Finset Cumulative:= (range (x+1)).sigma fun n =>
    (range (n+1)).sigma fun c => (range (c+1)).sigma fun b => range (b+1)
  refine ⟨d.image increments,?_,card_image_le.trans ?_⟩
  · intro m hm
    refine mem_image.mpr ⟨⟨m 0+m 1+m 2+m 3,m 0+m 1+m 2,m 0+m 1,m 0⟩,?_,?_⟩
    · simp only [d,mem_sigma,mem_range]
      omega
    · ext i
      have hi:i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3:=by omega
      rcases hi with rfl | rfl | rfl | rfl
      · rfl
      · change m 0+m 1-m 0 = m 1
        omega
      · change m 0+m 1+m 2-(m 0+m 1) = m 2
        omega
      · change m 0+m 1+m 2+m 3-(m 0+m 1+m 2) = m 3
        omega
  · have hs (c:ℕ): (∑ b ∈ range (c+1),(b+1)) = (c+2).choose 2:=by
      simpa only [Nat.choose_one_right] using staircase c 1
    have h₂ (n:ℕ): (∑ c ∈ range (n+1),(c+2).choose 2) = (n+3).choose 3:=
      staircase n 2
    simp only [d,card_sigma,card_range,hs,h₂]
    exact (staircase x 3).le

theorem simplex_dim {K:Type*} [Field K] (U:Submodule K (Row K)) (x:ℕ)
    (h: ∀ f ∈ U,∀ m ∈ f.support,m 0 + m 1 + m 2 + m 3 ≤ x) :
    Module.finrank K U ≤ (x+4).choose 4:=by
  obtain ⟨C,hC,hcard⟩:=simplex_cover x
  refine (detected_finrank U C ?_).trans hcard
  intro f hf hne
  obtain ⟨m,hm⟩:=MvPolynomial.support_nonempty.mpr hne
  exact ⟨m,hm,hC m (h f hf m hm)⟩
end Simplex

section Prefix
abbrev supportSize:ℕ:=1911342284634230
abbrev mass:ℕ:=610669894942562097

def third (b j:ℕ):=max 1 (j - 2*b)

/-- The undivided shape costs are included on the left to detect overspending
    even when Nat subtraction of a cap would saturate. -/
def Residual (b j i:ℕ) (m:Exp4):Prop:=
  m 0 + m 1 + m 2 + m 3 + i*b ≤ 32160 ∧
  m 1 + 2*m 2 + 3*m 3 + i*j ≤ 13920 ∧ m 3 + i*third b j ≤ 4320

private theorem rank_bound_of_excess {K:Type*} [Field K] {b j i:ℕ}
    (U:Submodule K (Row K)) (hbox: ∀ f ∈ U,∀ m ∈ f.support,Residual b j i m)
    (hz:32160 < i*b ∨ 13920 < i*j ∨ 4320 < i*third b j) :
    Module.finrank K U ≤ 0:=by
  apply le_of_not_gt
  intro hpos
  obtain ⟨f,hf,hne⟩:=nonzero_row_of_pos_finrank U hpos
  obtain ⟨m,hm⟩:=MvPolynomial.support_nonempty.mpr hne
  have h:=hbox f hf m hm
  unfold Residual at h
  omega

def layerBound (b j i raw:ℕ):ℕ:=
  if 4320 < i*third b j then 0 else
  projected (32160-i*b) (13920-i*j) (4320-i*third b j) (i+7)
    raw (min supportSize ((32160-i*b+4).choose 4))

def earlyLayer (b j i:ℕ):ℕ:=
  if 32160 < i*b ∨ 13920 < i*j ∨ 4320 < i*third b j then 0 else
  min supportSize (min ((32160-i*b+4).choose 4)
    (rectCount (32160-i*b) (13920-i*j) (4320-i*third b j)))

/-- The necessary test (6.2) before selecting any surviving prime.
    The layer spaces are already divided by the relevant subproduct. -/
theorem early_test {K:Type*} [Field K] (b j n:ℕ) (U:ℕ → Submodule K (Row K))
    (ha:mass ≤ 10*supportSize + ∑ i ∈ Icc 1 n,Module.finrank K (U i))
    (hbox: ∀ i ∈ Icc 1 n,∀ f ∈ U i,∀ m ∈ f.support,Residual b j i m)
    (hcap: ∀ i ∈ Icc 1 n,Module.finrank K (U i) ≤ supportSize) :
    mass ≤ 10*supportSize + ∑ i ∈ Icc 1 n,earlyLayer b j i:=by
  refine ha.trans (Nat.add_le_add_left (sum_le_sum ?_) _)
  intro i hi
  unfold earlyLayer
  split
  · rename_i hz
    exact rank_bound_of_excess (U i) (hbox i hi) hz
  · refine le_min (hcap i hi) (le_min (simplex_dim _ _ ?_) ?_)
    · intro f hf m hm
      have:= (hbox i hi f hf m hm).1
      omega
    · obtain ⟨C,hC,hsize⟩:=rect_cover (32160-i*b) (13920-i*j) (4320-i*third b j)
      refine (detected_finrank _ C ?_).trans hsize
      intro f hf hne
      obtain ⟨m,hm⟩:=MvPolynomial.support_nonempty.mpr hne
      refine ⟨m,hm,hC m ?_⟩
      have h:=hbox i hi f hf m hm
      unfold Residual at h
      unfold Fits
      omega

/-- A strict deficit before k forces a positive layer at k or later.
    Taking k = n+1 also rules out the case with no crossing. -/
theorem prefix_deficit (a c:ℕ → ℕ) {n k:ℕ}
    (ha:mass ≤ 10*supportSize + ∑ i ∈ Icc 1 n,a i)
    (hc: ∀ i ∈ Icc 1 n,a i ≤ c i)
    (hpre:10*supportSize + (∑ i ∈ Ico 1 k,c i) < mass) :
    ∃ i ∈ Icc 1 n,k ≤ i ∧ 0 < a i:=by
  by_contra hn
  let t:= (Icc 1 n).filter (fun i => i < k)
  have hsub:t ⊆ Ico 1 k:=by
    intro i hi
    obtain ⟨hi,hik⟩:=mem_filter.mp hi
    exact mem_Ico.mpr ⟨(mem_Icc.mp hi).1,hik⟩
  have hsum: (∑ i ∈ Icc 1 n,a i) ≤ ∑ i ∈ Ico 1 k,c i:=by
    calc
      _ = ∑ i ∈ t,a i:=by
        symm
        apply sum_subset (filter_subset _ _)
        intro i hi h
        have hik:k ≤ i:=le_of_not_gt (fun hl => h (mem_filter.mpr ⟨hi,hl⟩))
        exact Nat.eq_zero_of_not_pos (fun hpos => hn ⟨i,hi,hik,hpos⟩)
      _ ≤ ∑ i ∈ t,c i:=sum_le_sum fun i hi => hc i (mem_filter.mp hi).1
      _ ≤ _:=sum_le_sum_of_subset hsub
  exact hpre.not_ge (ha.trans (Nat.add_le_add_left hsum _))

variable {K:Type*} [Field K] [CharP K 2130706433]

/-- The subspace U i is the quotient of layer 10+i by E^i. The order
    hypothesis is on original rows, before cancellation. Only the cap on
    the raw box and the original support bound are numerical inputs. -/
theorem prefix_witness (T:Finset (Ideal (Row K))) (E:Row K)
    (hprime: ∀ Q ∈ T,Q.IsPrime) (hunit: ∀ Q ∈ T,E ∉ Q)
    (hsurv: ∃ P ∈ T,FreeBelow P 2130706433)
    (b j n k:ℕ) (U:ℕ → Submodule K (Row K)) (raw:ℕ → ℕ)
    (ha:mass ≤ 10*supportSize + ∑ i ∈ Icc 1 n,Module.finrank K (U i))
    (hbox: ∀ i ∈ Icc 1 n,∀ f ∈ U i,∀ m ∈ f.support,Residual b j i m)
    (hord: ∀ i ∈ Icc 1 n,∀ f ∈ U i,∀ Q ∈ T,AtLeast Q (i+7) (E^i*f))
    (hcap: ∀ i ∈ Icc 1 n,Module.finrank K (U i) ≤ supportSize)
    (hraw: ∀ i ∈ Icc 1 n,
      rectCount (32160-i*b) (13920-i*j) (4320-i*third b j) ≤ raw i)
    (hpre:10*supportSize + (∑ i ∈ Ico 1 k,layerBound b j i (raw i)) < mass) :
    ∃ i ∈ Icc 1 n,k ≤ i ∧ ∃ f ∈ U i,f ≠ 0 ∧
      (∀ m ∈ f.support,Residual b j k m) ∧ (∀ Q ∈ T,AtLeast Q (k+7) f):=by
  classical
  obtain ⟨P,hP,hfree⟩:=hsurv
  have ho (i:ℕ) (hi:i ∈ Icc 1 n) (f:Row K) (hf:f ∈ U i)
      (Q:Ideal (Row K)) (hQ:Q ∈ T):AtLeast Q (i+7) f:=
    AtLeast.cancel (hprime Q hQ) (hord i hi f hf Q hQ)
      (fun h => hunit Q hQ ((hprime Q hQ).mem_of_pow_mem i h))
  have hb (i:ℕ) (hi:i ∈ Icc 1 n) :
      Module.finrank K (U i) ≤ layerBound b j i (raw i):=by
    unfold layerBound
    split
    · rename_i hz
      exact rank_bound_of_excess (U i) (hbox i hi) (Or.inr (Or.inr hz))
    · obtain ⟨C,hC,hsize⟩:=rect_cover (32160-i*b) (13920-i*j) (4320-i*third b j)
      have hfitted (f:Row K) (hf:f ∈ U i) (m:Exp4) (hm:m ∈ f.support) :
          Fits (32160-i*b) (13920-i*j) (4320-i*third b j) m:=by
        have h:=hbox i hi f hf m hm
        unfold Residual at h
        unfold Fits
        omega
      have hs:=simplex_dim (U i) (32160-i*b) (fun f hf m hm => (hfitted f hf m hm).1)
      exact sharp_projected_count (hprime P hP) hfree (by omega) (U i)
        (fun f hf => ho i hi f hf P hP) hfitted (le_min (hcap i hi) hs)
        C hC (hsize.trans (hraw i hi))
  obtain ⟨i,hi,hki,hdim⟩:=prefix_deficit (fun i => Module.finrank K (U i))
    (fun i => layerBound b j i (raw i)) ha hb hpre
  obtain ⟨f,hf,hne⟩:=nonzero_row_of_pos_finrank (U i) hdim
  refine ⟨i,hi,hki,f,hf,hne,?_,?_⟩
  · intro m hm
    obtain ⟨h₁,h₂,h₃⟩:=hbox i hi f hf m hm
    exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_right b hki) _).trans h₁,
      (Nat.add_le_add_left (Nat.mul_le_mul_right j hki) _).trans h₂,
      (Nat.add_le_add_left (Nat.mul_le_mul_right (third b j) hki) _).trans h₃⟩
  · intro Q hQ
    obtain ⟨s,hs,h⟩:=ho i hi f hf Q hQ
    exact ⟨s,hs,Ideal.pow_le_pow_right (by omega:k+7 ≤ i+7) h⟩
end Prefix

section Rates

/-- The stable graph prices fit the 3801 and 4601 divisors. The last
    two inequalities pay the stable direct and lower charts at q₀ = 100.
    All fractions are cleared using A = 179633 and D = 133499. -/
theorem low_rates :
    let a:ℕ:=179633
    let d:ℕ:=133500
    let l:=262144*d
    let s:=262144-(d-1)
    let t:=a-(d-1)
    3801*s^2*d*a^2 ≤ l^2*t^2 ∧ 4601*s*a ≤ l*t ∧
    4*4*s^2*133672*a ≤ 2*l*100*t^2 ∧ 4*s^2*133672*a ≤ l*100*t^2:=by
  decide

/-- With q₀=q/h, these are the regular-pair rate comparisons after
    cancelling 2λ. The split branch uses n², without a simplicity assumption. -/
theorem deletion_rates (q h n e:ℕ) (hq:4*h ≤ q) (hn:1 ≤ n) :
    (2*n ≤ e → (q+2*n*h)*(e-1) ≤ (q+2*h)*n*(e-n)) ∧
    (q+2*n*h)*(e-1) ≤ (q+2*h)*n*e ∧
    (e < 2*n → (q+2*n*h)*(e-1) ≤ (q+2*h)*n^2 ∧
      q*(e-1) ≤ (q+2*h)*(4*n)):=by
  refine ⟨?_,?_,?_⟩
  · intro he
    by_cases hs:n = 1
    · simp [hs]
    obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le (by omega:2 ≤ n)
    obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le he
    obtain ⟨c,hc⟩:=Nat.exists_eq_add_of_le hq
    rw [show e-1 = 3+2*u+v by omega,show e-n = 2+u+v by omega,hu,hc]
    calc
      _ ≤ (4*h+c+2*(2+u)*h)*(3+2*u+v) +
          (u+1)*(2*h*u+c*(u+1)+(4*h+c)*v):=Nat.le_add_right _ _
      _ = _:=by ring
  · have ha:q+2*n*h ≤ (q+2*h)*n:=by
      calc
        _ ≤ q*n + 2*n*h:=Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hn) _
        _ = _:=by ring
    exact Nat.mul_le_mul ha (Nat.sub_le _ _)
  · intro he
    constructor
    · obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le hn
      obtain ⟨c,hc⟩:=Nat.exists_eq_add_of_le (by omega:2*h ≤ q)
      calc
        _ ≤ (q+2*n*h)*(2*u):=Nat.mul_le_mul_left _ (by omega)
        _ ≤ (q+2*n*h)*(2*u) + (c*u^2+q+2*h):=Nat.le_add_right _ _
        _ = _:=by rw [hu,hc]; ring
    · exact Nat.mul_le_mul (Nat.le_add_right _ _) (by omega)
end Rates

section Accounting
variable {α:Type*}

/-- Cross-multiplied (6.1) for the selected point factors. Factors with
    no surcharge can use any delay large enough to give zero weight. -/
def DelayBudget (s:Finset α) (ν e:α → ℕ):Prop:=
  10 * 131^3 * (∑ a ∈ s,ν a * (mass - e a * supportSize)) ≤ 81 * 101794^5

theorem delay_weight (s:Finset α) (ν e:α → ℕ) (h:DelayBudget s ν e)
    (d w:ℕ)
    (ht:81 * 101794^5 < 10 * 131^3 * ((w+1) * (mass - d*supportSize))) :
    (∑ a ∈ s,if e a ≤ d then ν a else 0) ≤ w:=by
  by_contra hbad
  have hsum: (w+1) * (mass - d*supportSize) ≤
      ∑ a ∈ s,ν a * (mass - e a * supportSize):=by
    calc
      _ ≤ (∑ a ∈ s,if e a ≤ d then ν a else 0) * (mass - d*supportSize):=
        Nat.mul_le_mul_right _ (by omega)
      _ = ∑ a ∈ s,(if e a ≤ d then ν a else 0) * (mass - d*supportSize):=sum_mul _ _ _
      _ ≤ _:=by
        apply sum_le_sum
        intro a ha
        split
        · rename_i he
          exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ he) _)
        · rw [zero_mul]
          exact Nat.zero_le _
  unfold DelayBudget at h
  exact ht.not_ge ((Nat.mul_le_mul_left (10 * 131^3) hsum).trans h)

theorem early_weight (s:Finset α) (ν e:α → ℕ) (h:DelayBudget s ν e)
    (he: ∀ a ∈ s,e a ≤ 10): (∑ a ∈ s,ν a) ≤ 66:=by
  have hw:=delay_weight s ν e h 10 66 (by decide)
  have heq: (∑ a ∈ s,if e a ≤ 10 then ν a else 0) = ∑ a ∈ s,ν a:=
    sum_congr rfl fun a ha => ite_eq_left (he a ha)
  exact heq ▸ hw

/-- Test a proposed lower bound k at k-1 with a supplied mass and a cutoff
for the other factors. -/
theorem delay_test_at [DecidableEq α] (s:Finset α) (a:α) (ha:a ∉ s)
    (ν e:α → ℕ) {M cut:ℕ}
    (hb:10*131^3*(∑ i ∈ insert a s,ν i*(M-e i*supportSize)) ≤ 81*101794^5)
    (he: ∀ i ∈ s,e i ≤ cut) (v k:ℕ) (hv:v ≤ ∑ i ∈ s,ν i)
    (ht:81*101794^5 < 10*131^3*
      (ν a*(M-(k-1)*supportSize)+v*(M-cut*supportSize))) : k ≤ e a:=by
  by_contra hn
  rw [sum_insert ha] at hb
  apply ht.not_ge
  refine le_trans ?_ hb
  refine Nat.mul_le_mul_left _ (Nat.add_le_add ?_ ?_)
  · exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
      (Nat.mul_le_mul_right supportSize (by omega:e a ≤ k-1)) M)
  · refine (Nat.mul_le_mul_right _ hv).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun i hi => Nat.mul_le_mul_left _
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right supportSize (he i hi)) M)

/-- Test a proposed lower bound k at k-1. The same inequality works
    with no early mass, with 22, or with the full weight of E*. -/
theorem delay_test [DecidableEq α] (s:Finset α) (a:α) (ha:a ∉ s)
    (ν e:α → ℕ) (h:DelayBudget (insert a s) ν e)
    (he: ∀ i ∈ s,e i ≤ 10) (v k:ℕ) (hv:v ≤ ∑ i ∈ s,ν i)
    (ht:81 * 101794^5 < 10 * 131^3 *
      (ν a * (mass - (k-1)*supportSize) + v * (mass - 10*supportSize))) :
    k ≤ e a:=by
  by_contra hn
  unfold DelayBudget at h
  rw [sum_insert ha] at h
  apply ht.not_ge
  refine le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ ?_)) h
  · exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
      (Nat.mul_le_mul_right supportSize (by omega:e a ≤ k-1)) mass)
  · refine le_trans (Nat.mul_le_mul_right _ hv) ?_
    rw [sum_mul]
    exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
      (Nat.mul_le_mul_right supportSize (he i hi)) mass)

/-- Separate integer subtotals preserve both floors in the deletion dual. -/
theorem deletion_bound (s:Finset α) (b j e base fee:α → ℕ)
    (hb: ∑ a ∈ s,b a ≤ 324) (hj: ∑ a ∈ s,j a ≤ 140)
    (hdelay:DelayBudget s (fun a => b a + 5*j a) e)
    (hbase: ∀ a ∈ s,121 * base a ≤ 2077100000000000 * (b a + 4*j a))
    (hextra: ∀ a ∈ s,63 * (fee a - base a) ≤ 510000000000000 * (b a + 5*j a))
    (hhigh: ∀ a ∈ s,90 ≤ e a → fee a ≤ base a) :
    (∑ a ∈ s,fee a) ≤ 15895322471467925:=by
  have hw:=delay_weight s (fun a => b a + 5*j a) e hdelay 89 89 (by decide)
  have h₁: (∑ a ∈ s,121 * base a) ≤
      ∑ a ∈ s,2077100000000000 * (b a + 4*j a):=sum_le_sum hbase
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum] at h₁
  have h₂:63 * (∑ a ∈ s,(fee a - base a)) ≤
      510000000000000 * (∑ a ∈ s,if e a ≤ 89 then b a + 5*j a else 0):=by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro a ha
    split
    · exact hextra a ha
    · rename_i he
      rw [Nat.sub_eq_zero_of_le (hhigh a ha (by omega)),mul_zero,mul_zero]
  have h₃: (∑ a ∈ s,fee a) ≤ (∑ a ∈ s,base a) + ∑ a ∈ s,(fee a - base a):=by
    rw [← sum_add_distrib]
    exact sum_le_sum fun a _ => by omega
  have h₄: (∑ a ∈ s,base a) ≤ 15174846280991735:=by omega
  have h₅: (∑ a ∈ s,(fee a - base a)) ≤ 720476190476190:=by omega
  omega

/-- The head table need only dominate single factors and binary splits on
    feasible states. Feasibility is required on subproducts, not just s. -/
theorem early_bound (s:Finset α) (b j fee:α → ℕ)
    (ok:ℕ → ℕ → Prop) (price:ℕ → ℕ → ℕ)
    (hok: ∀ t ⊆ s,ok (∑ a ∈ t,b a) (∑ a ∈ t,j a))
    (hone: ∀ a ∈ s,fee a ≤ price (b a) (j a))
    (hsplit: ∀ x y u v,ok x y → ok u v → ok (x+u) (y+v) →
      price x y + price u v ≤ price (x+u) (y+v)) :
    (∑ a ∈ s,fee a) ≤ price (∑ a ∈ s,b a) (∑ a ∈ s,j a):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsub:s ⊆ insert a s:=subset_insert _ _
    have ht:=ih (fun t h => hok t (h.trans hsub)) (fun i hi => hone i (hsub hi))
    have hs:ok (b a) (j a):=by
      simpa using hok {a} (singleton_subset_iff.mpr (mem_insert_self _ _))
    have h:=hok (insert a s) (fun _ hx => hx)
    rw [sum_insert ha,sum_insert ha] at h
    rw [sum_insert ha,sum_insert ha,sum_insert ha]
    exact (Nat.add_le_add (hone a (mem_insert_self _ _)) ht).trans
      (hsplit _ _ _ _ hs (hok s hsub) h)

/-- Floor after scaling the price by V/j. Each summand gives a strict
    inequality against (limit+1)*j, which survives summation for nonempty s. -/
theorem index_price (s:Finset α) (j fee:α → ℕ) (V limit:ℕ)
    (hpos: ∀ a ∈ s,0 < j a) (hsum: (∑ a ∈ s,j a) ≤ V)
    (hprice: ∀ a ∈ s,V * fee a / j a ≤ limit) :
    (∑ a ∈ s,fee a) ≤ limit:=by
  by_cases h:s.Nonempty
  · have hlt (a:α) (ha:a ∈ s):V * fee a < (limit + 1) * j a:=
      (Nat.div_lt_iff_lt_mul (hpos a ha)).mp (Nat.lt_succ_of_le (hprice a ha))
    obtain ⟨a,ha⟩:=h
    have ht:V * (∑ i ∈ s,fee i) < V * (limit+1):=by
      calc
        _ < (limit+1) * (∑ i ∈ s,j i):=by
          rw [mul_sum,mul_sum]
          exact sum_lt_sum (fun i hi => (hlt i hi).le) ⟨a,ha,hlt a ha⟩
        _ ≤ (limit+1) * V:=Nat.mul_le_mul_left _ hsum
        _ = _:=Nat.mul_comm _ _
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ht)
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    exact Nat.zero_le _
end Accounting

section Assignment
variable {α β ι:Type*}

/-- A native prime may have many regular witnesses. The relation refers
    to the original mark and prime, before any change of chart. -/
def Groups (Γ:Finset α) (T:Finset β) (onPrime:α → β → Prop)
    (A:β → Finset α):Prop:=
  (∀ q ∈ T,2 ≤ (A q).card ∧ A q ⊆ Γ ∧ ∀ a ∈ A q,onPrime a q) ∧
  (∀ q ∈ T,∀ r ∈ T,q ≠ r → Disjoint (A q) (A r))

theorem assign [Nonempty β] (Γ:Finset α) (S:Finset β)
    (onPrime:α → β → Prop) (h: ∀ a ∈ Γ,∃ q ∈ S,onPrime a q) :
    ∃ T ⊆ S,∃ A:β → Finset α,Groups Γ T onPrime A ∧
      Γ.card ≤ S.card + ∑ q ∈ T,(A q).card:=by
  classical
  let pick (a:α):=if ha:a ∈ Γ then Classical.choose (h a ha)
    else Classical.choice (inferInstance:Nonempty β)
  have good (a:α) (ha:a ∈ Γ):pick a ∈ S ∧ onPrime a (pick a):=by
    dsimp only [pick]
    rw [dite_eq_left ha]
    exact Classical.choose_spec (h a ha)
  let A (q:β):=Γ.filter (fun a => pick a = q)
  let T:=S.filter fun q => 2 ≤ (A q).card
  refine ⟨T,filter_subset _ _,A,⟨?_,?_⟩,?_⟩
  · intro q hq
    refine ⟨(mem_filter.mp hq).2,filter_subset _ _,?_⟩
    intro a ha
    obtain ⟨hΓ,eq⟩:=mem_filter.mp ha
    exact eq ▸ (good a hΓ).2
  · intro q _ r _ hne
    exact disjoint_left.mpr fun a ha hb =>
      hne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  · have hsum:Γ.card = ∑ q ∈ S,(A q).card:=
      card_eq_sum_card_fiberwise (fun a ha => (good a ha).1)
    have htail: (∑ q ∈ S.filter (fun q => ¬ 2 ≤ (A q).card),(A q).card) ≤ S.card:=by
      calc
        _ ≤ ∑ _q ∈ S.filter (fun q => ¬ 2 ≤ (A q).card),1:=by
          apply sum_le_sum
          intro q hq
          have:= (mem_filter.mp hq).2
          omega
        _ = (S.filter (fun q => ¬ 2 ≤ (A q).card)).card:=by simp
        _ ≤ _:=card_le_card (filter_subset _ _)
    rw [hsum,← sum_filter_add_sum_filter_not S (fun q => 2 ≤ (A q).card)]
    rw [Nat.add_comm S.card]
    exact Nat.add_le_add_left htail _

section Charts
variable {k W V:Type*} [Field k] [Infinite k]
    [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]

/-- Constant linear combinations suffice, even with values in a larger
    vector space. At most one scalar per mark needs to be avoided. -/
theorem merge_regular (s:Finset α) (U:Submodule k W) (d:α → W →ₗ[k] V)
    (h: ∀ a ∈ s,∃ w ∈ U,d a w ≠ 0) :
    ∃ w ∈ U,∀ a ∈ s,d a w ≠ 0:=by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,U.zero_mem,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨v,hv,hva⟩:=h a (mem_insert_self _ _)
    obtain ⟨w,hw,hws⟩:=ih (fun b hb => h b (mem_insert_of_mem hb))
    let bad (b:α):=if ht: ∃ t:k,d b (w + t • v) = 0 then
        Classical.choose ht else 0
    obtain ⟨c,hc⟩:=Infinite.exists_notMem_finset ((insert a s).image bad)
    refine ⟨w + c • v,U.add_mem hw (U.smul_mem c hv),?_⟩
    intro b hb hz
    have ht: ∃ t:k,d b (w + t • v) = 0:= ⟨c,hz⟩
    have hbz:d b (w + bad b • v) = 0:=by
      dsimp only [bad]
      rw [dite_eq_left ht]
      exact Classical.choose_spec ht
    rw [map_add,map_smul] at hz hbz
    have hne:d b v ≠ 0:=by
      rcases mem_insert.mp hb with rfl | hbs
      · exact hva
      · intro h0
        apply hws b hbs
        simpa [h0] using hz
    have hmul: (bad b - c) • d b v = 0:=by
      rw [sub_smul,sub_eq_zero]
      exact add_left_cancel (hbz.trans hz.symm)
    have heq:bad b = c:=sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_right hne)
    exact hc (mem_image.mpr ⟨b,hb,heq⟩)

/-- U q can impose the common chart caps and membership in q. The maps
    d a test the separant at the actual marks. -/
theorem assign_regular [Nonempty β] (Γ:Finset α) (S:Finset β)
    (onPrime:α → β → Prop) (U:β → Submodule k W) (d:α → W →ₗ[k] V)
    (hsize:S.card ≤ 324 * (32160+325))
    (h: ∀ a ∈ Γ,∃ q ∈ S,onPrime a q ∧ ∃ w ∈ U q,d a w ≠ 0) :
    ∃ T ⊆ S,∃ (A:β → Finset α) (chart:β → W),
      Groups Γ T onPrime A ∧
      (∀ q ∈ T,chart q ∈ U q ∧ ∀ a ∈ A q,d a (chart q) ≠ 0) ∧
      Γ.card ≤ 10525140 + ∑ q ∈ T,(A q).card:=by
  classical
  obtain ⟨T,hT,A,⟨hg,hd⟩,hs⟩:=assign Γ S
    (fun a q => onPrime a q ∧ ∃ w ∈ U q,d a w ≠ 0) h
  have hex (q:β): ∃ w:W,q ∈ T → w ∈ U q ∧ ∀ a ∈ A q,d a w ≠ 0:=by
    by_cases hq:q ∈ T
    · obtain ⟨w,hw⟩:=merge_regular (A q) (U q) d fun a ha => ((hg q hq).2.2 a ha).2
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h' => (hq h').elim⟩
  let c:=fun q => Classical.choose (hex q)
  refine ⟨T,hT,A,c,⟨?_,hd⟩,fun q => Classical.choose_spec (hex q),?_⟩
  · intro q hq
    exact ⟨(hg q hq).1,(hg q hq).2.1,fun a ha => ((hg q hq).2.2 a ha).1⟩
  · exact hs.trans (Nat.add_le_add_right hsize _)
end Charts

/-- Sum the local orders before dividing by the common target order.
    Both companion and block-root assignments use this inequality. -/
theorem order_payment (T:Finset β) (s:Finset ι) (w:β → ℕ)
    (ord:ι → β → ℕ) (fee:ι → ℕ) (r:ℕ)
    (horder: ∀ q ∈ T,r ≤ ∑ a ∈ s,ord a q)
    (hcut: ∀ a ∈ s,(∑ q ∈ T,ord a q * w q) ≤ fee a) :
    r * (∑ q ∈ T,w q) ≤ ∑ a ∈ s,fee a:=by
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ T,(∑ a ∈ s,ord a q) * w q:=
      sum_le_sum fun q hq => Nat.mul_le_mul_right _ (horder q hq)
    _ = ∑ a ∈ s,∑ q ∈ T,ord a q * w q:=by
      simp only [sum_mul]
      rw [sum_comm]
    _ ≤ _:=sum_le_sum hcut

theorem prefix_payment (T:Finset β) (A:β → Finset α) (s:Finset ι)
    (ord:ι → β → ℕ) (j fee:ι → ℕ) (V limit:ℕ)
    (horder: ∀ q ∈ T,1 ≤ ∑ a ∈ s,ord a q)
    (hcut: ∀ a ∈ s,(∑ q ∈ T,ord a q * (A q).card) ≤ fee a)
    (hpos: ∀ a ∈ s,0 < j a) (hsum: (∑ a ∈ s,j a) ≤ V)
    (hprice: ∀ a ∈ s,V * fee a / j a ≤ limit) :
    (∑ q ∈ T,(A q).card) ≤ limit:=by
  have h:=order_payment T s (fun q => (A q).card) ord fee 1 horder hcut
  rw [one_mul] at h
  exact h.trans (index_price s j fee V limit hpos hsum hprice)

/-- A factor may pay a label more than once in the removal stages. Only
    the final uncharged labels need a disjoint assignment. -/
theorem low_window [DecidableEq α] (Γ seed live:Finset α)
    (early:Finset β) (del:Finset ι)
    (E:β → Finset α) (D:ι → Finset α)
    (he:β → ℕ) (hd:ι → ℕ) (headFee retained:ℕ)
    (cover:Γ ⊆ ((seed ∪ early.biUnion E) ∪ del.biUnion D) ∪ live)
    (hseed:seed.card ≤ 59600)
    (hE: ∀ a ∈ early,(E a).card ≤ he a)
    (hD: ∀ a ∈ del,(D a).card ≤ hd a)
    (hhead: (∑ a ∈ early,he a) ≤ headFee)
    (hdel: (∑ a ∈ del,hd a) ≤ 15895322471467925)
    (hlive:live.card ≤ 324 * (32160 + 325) + retained)
    (hsplit:headFee + retained ≤ 258887452339893021) :
    Γ.card ≤ 274782774821945686 ∧ Γ.card ≤ 280900760114180136:=by
  have h₁: (early.biUnion E).card ≤ headFee:=
    card_biUnion_le.trans ((sum_le_sum hE).trans hhead)
  have h₂: (del.biUnion D).card ≤ 15895322471467925:=
    card_biUnion_le.trans ((sum_le_sum hD).trans hdel)
  have h₃:=card_le_card cover
  have h₄:=card_union_le seed (early.biUnion E)
  have h₅:=card_union_le (seed ∪ early.biUnion E) (del.biUnion D)
  have h₆:=card_union_le ((seed ∪ early.biUnion E) ∪ del.biUnion D) live
  omega
end Assignment


end
end Koala6979.Part28
