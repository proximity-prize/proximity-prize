import ProximityPrize.SubmissionLower.ContactCharge7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

/-! Distinct irreducibles and their multiplicities in the first donor. -/

namespace Koala7024.Contact

open Koala7000.IsolatedJet22J (Poly4 BaseField)
open Finset
open scoped Classical

noncomputable section

structure Factors (P : Poly4) where
  s : Finset Poly4
  m : Poly4 → ℕ
  pos : ∀ p ∈ s, 1 ≤ m p
  irr : ∀ p ∈ s, Irreducible p
  sep : ∀ p ∈ s, ∀ q ∈ s, Associated p q → p = q
  repr : Associated (∏ p ∈ s, p ^ m p) P

theorem factors_exist {P : Poly4} (hP : P ≠ 0) : Nonempty (Factors P) := by
  classical
  obtain ⟨facs, hfacs_irr, hfacs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors P hP
  let normFac (p : Poly4) : Poly4 :=
    if h : ∃ q ∈ facs, Associated p q then Classical.choose h else p
  let Primes : Finset Poly4 := facs.toFinset.image normFac
  have hP_irr : ∀ θ ∈ Primes, Irreducible θ := fun θ hθ => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hθ
    have hex : ∃ q ∈ facs, Associated p q := ⟨p, Multiset.mem_toFinset.mp hp, Associated.refl p⟩
    dsimp only [normFac]; rw [dite_eq_left hex]
    exact (hfacs_irr _ (Classical.choose_spec hex).1).irreducible
  have hP_nonassoc : ∀ θ1 ∈ Primes, ∀ θ2 ∈ Primes, Associated θ1 θ2 → θ1 = θ2 := by
    intro θ1 h1 θ2 h2 hass
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp h2
    have hex1 : ∃ q ∈ facs, Associated p1 q := ⟨p1, Multiset.mem_toFinset.mp hp1, Associated.refl p1⟩
    have hex2 : ∃ q ∈ facs, Associated p2 q := ⟨p2, Multiset.mem_toFinset.mp hp2, Associated.refl p2⟩
    have ha1 : Associated p1 (normFac p1) := by dsimp only [normFac]; rw [dite_eq_left hex1]; exact (Classical.choose_spec hex1).2
    have ha2 : Associated p2 (normFac p2) := by dsimp only [normFac]; rw [dite_eq_left hex2]; exact (Classical.choose_spec hex2).2
    have h12 : Associated p1 p2 := ha1.trans (hass.trans ha2.symm)
    have hpred : (fun q => q ∈ facs ∧ Associated p1 q) = (fun q => q ∈ facs ∧ Associated p2 q) := by
      ext q; exact ⟨fun ⟨hq, ha⟩ => ⟨hq, h12.symm.trans ha⟩, fun ⟨hq, ha⟩ => ⟨hq, h12.trans ha⟩⟩
    dsimp only [normFac]; rw [dite_eq_left hex1, dite_eq_left hex2]
    have hch : ∀ (P Q : Poly4 → Prop) (hP : ∃ q, P q) (hQ : ∃ q, Q q), P = Q →
        Classical.choose hP = Classical.choose hQ := by rintro P _ hP hQ rfl; rfl
    exact hch _ _ hex1 hex2 hpred
  let m := fun p => (facs.map normFac).count p
  have hpos : ∀ p ∈ Primes, 1 ≤ m p := by
    intro p hp
    apply Multiset.count_pos.mpr
    rw [← Multiset.mem_toFinset, Multiset.toFinset_map]
    exact hp
  refine ⟨⟨Primes,m,hpos,hP_irr,hP_nonassoc,?_⟩⟩
  have assoc : ∀ t : Multiset Poly4, t ≤ facs → Associated (t.map normFac).prod t.prod := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro; simp
    | @cons a t ih =>
      intro ht
      have ha : a ∈ facs := Multiset.mem_of_le ht (Multiset.mem_cons_self _ _)
      have hex : ∃ q ∈ facs, Associated a q := ⟨a, ha, Associated.refl a⟩
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
      refine Associated.mul_mul ?_ (ih ((Multiset.le_cons_self _ _).trans ht))
      dsimp only [normFac]
      rw [dite_eq_left hex]
      exact (Classical.choose_spec hex).2.symm
  have h := (assoc facs le_rfl).trans hfacs_assoc
  rw [Finset.prod_multiset_count, Multiset.toFinset_map] at h
  exact h

namespace Factors

variable {P p q : Poly4} (A : Factors P)

lemma not_dvd (hp : p ∈ A.s) (hq : q ∈ A.s) (hne : p ≠ q) : ¬ p ∣ q :=
  fun hd => hne (A.sep _ hp _ hq ((A.irr _ hp).associated_of_dvd (A.irr _ hq) hd))

lemma cop (hp : p ∈ A.s) (hq : q ∈ A.s) (hne : p ≠ q) : IsRelPrime p q :=
  (A.irr _ hp).isRelPrime_iff_not_dvd.mpr (A.not_dvd hp hq hne)

lemma prod_dvd {t : Finset Poly4} (ht : t ⊆ A.s) (n : Poly4 → ℕ) {G : Poly4}
    (hd : ∀ p ∈ t, p ^ n p ∣ G) : (∏ p ∈ t, p ^ n p) ∣ G :=
  Finset.prod_dvd_of_isRelPrime
    (fun _ hp _ hq hne => (A.cop (ht hp) (ht hq) hne).pow) hd

lemma power (hp : p ∈ A.s) : p ^ A.m p ∣ P :=
  (Finset.dvd_prod_of_mem (fun q => q ^ A.m q) hp).trans A.repr.dvd

lemma dvd (hp : p ∈ A.s) : p ∣ P := (dvd_pow_self _ (Nat.ne_of_gt (A.pos p hp))).trans (A.power hp)

end Factors

/-! A leading nonzero term after formally translating the seed variable.
Only the product rule and the order-zero identity are needed here. -/

variable (D : ℕ → Poly4 →ₗ[BaseField] Poly4)
  (h0 : ∀ f, D 0 f = f)
  (hmul : ∀ (k : ℕ) (f g : Poly4), D k (f * g) =
    ∑ ij ∈ Finset.antidiagonal k, D ij.1 f * D ij.2 g)

def Leading (S : Ideal Poly4) (p : Poly4) (a : ℕ) : Prop :=
  (∀ i < a, D i p ∈ S) ∧ D a p ∉ S

variable {S : Ideal Poly4}

include h0 in
lemma leading_zero {f : Poly4} (hf : f ∉ S) : Leading D S f 0 :=
  ⟨by simp, by rwa [h0]⟩

include hmul in
lemma leading_mul (hS : S.IsPrime) {f g : Poly4} {a b : ℕ}
    (ha : Leading D S f a) (hb : Leading D S g b) : Leading D S (f*g) (a+b) := by
  classical
  have ht : ∀ k ≤ a+b, ∀ ij ∈ Finset.antidiagonal k, ij ≠ (a,b) →
      D ij.1 f * D ij.2 g ∈ S := by
    intro k hk ij hij hn
    have := Finset.mem_antidiagonal.mp hij
    by_cases h : ij.1 < a
    · exact S.mul_mem_right _ (ha.1 _ h)
    · by_cases h' : ij.2 < b
      · exact S.mul_mem_left _ (hb.1 _ h')
      · exact (hn (Prod.ext (by omega) (by omega))).elim
  constructor
  · intro k hk
    rw [hmul]
    exact S.sum_mem fun ij hij => ht k hk.le ij hij
      (by rintro rfl; exact hk.ne (Finset.mem_antidiagonal.mp hij).symm)
  · intro hm
    have hab : (a,b) ∈ Finset.antidiagonal (a+b) := Finset.mem_antidiagonal.mpr rfl
    rw [hmul, ← Finset.add_sum_erase _ _ hab] at hm
    have htail : ∑ ij ∈ (Finset.antidiagonal (a+b)).erase (a,b), D ij.1 f * D ij.2 g ∈ S :=
      S.sum_mem fun ij hij => ht _ le_rfl ij (Finset.mem_erase.mp hij).2 (Finset.mem_erase.mp hij).1
    have hp : D a f * D b g ∈ S := by
      simpa only [add_sub_cancel_right] using S.sub_mem hm htail
    exact (hS.mem_or_mem hp).elim ha.2 hb.2

include hmul h0 in
lemma leading_pow (hS : S.IsPrime) {f : Poly4} {a : ℕ} (ha : Leading D S f a)
    (m : ℕ) : Leading D S (f ^ m) (m*a) := by
  induction m with
  | zero =>
    rw [pow_zero,zero_mul]
    exact leading_zero D h0 (fun h => hS.ne_top (Ideal.eq_top_of_isUnit_mem S h isUnit_one))
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul]
    exact leading_mul D hmul hS ih ha

include hmul h0 in
lemma leading_prod (hS : S.IsPrime) (t : Finset Poly4) (m n : Poly4 → ℕ)
    (ht : ∀ p ∈ t, Leading D S p (n p)) :
    Leading D S (∏ p ∈ t, p ^ m p) (∑ p ∈ t, m p * n p) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact leading_zero D h0 (fun h => hS.ne_top (Ideal.eq_top_of_isUnit_mem S h isUnit_one))
  | insert p t hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    exact leading_mul D hmul hS (leading_pow D h0 hmul hS (ht p (Finset.mem_insert_self _ _)) _)
      (ih (fun q hq => ht q (Finset.mem_insert_of_mem hq)))

def seedWeight (depth : ℕ) (S : Ideal Poly4) (p : Poly4) : ℕ := weight (fun i => D (i+1) p) depth S

include hmul h0 in
theorem order_bound {depth : ℕ} {P : Poly4} (A : Factors P) (hS : S.IsPrime)
    (hvan : ∀ i ≤ depth, D i P ∈ S) :
    depth + 1 ≤ ∑ p ∈ A.s.filter (fun p => p ∈ S), A.m p * (seedWeight D depth S p + 1) := by
  classical
  let n (p : Poly4) := if p ∈ S then seedWeight D depth S p + 1 else 0
  have he : ∑ p ∈ A.s.filter (fun p => p ∈ S), A.m p * (seedWeight D depth S p + 1) =
      ∑ p ∈ A.s, A.m p * n p := by simp only [Finset.sum_filter, n, mul_ite, mul_zero]
  rw [he]
  by_contra! hlt
  have hlead : ∀ p ∈ A.s, Leading D S p (n p) := by
    intro p hp
    by_cases h : p ∈ S
    · have hle : n p ≤ ∑ q ∈ A.s, A.m q * n q :=
        (Nat.le_mul_of_pos_left _ (A.pos p hp)).trans
          (Finset.single_le_sum (f := fun q => A.m q * n q) (fun _ _ => Nat.zero_le _) hp)
      have hn : n p = seedWeight D depth S p + 1 := ite_eq_left h
      rw [hn] at hle ⊢
      have hd : seedWeight D depth S p < depth := by omega
      constructor
      · rintro (_|i) hi
        · rwa [h0]
        · exact weight_spec (fun j => D (j+1) p) depth S i (Nat.lt_of_succ_lt_succ hi)
      · intro he'
        have hle' : seedWeight D depth S p + 1 ≤ seedWeight D depth S p := by
          apply le_weight (D := fun j => D (j+1) p) (g := depth) (S := S) hd
          intro i hi
          by_cases hi' : i = seedWeight D depth S p
          · rwa [hi']
          · exact weight_spec _ _ _ i (show i < seedWeight D depth S p by omega)
        omega
    · rw [show n p = 0 from ite_eq_right h]
      exact leading_zero D h0 h
  obtain ⟨u,hu⟩ := A.repr
  have hunit : (u : Poly4) ∉ S := fun huS =>
    hS.ne_top (Ideal.eq_top_of_isUnit_mem S huS u.isUnit)
  have hl := leading_mul D hmul hS (leading_prod D h0 hmul hS A.s A.m n hlead)
    (leading_zero D h0 hunit)
  rw [hu,add_zero] at hl
  exact hl.2 (hvan _ (by omega))

end
end Koala7024.Contact
