import ProximityPrize.SubmissionLower.LowPoint6979
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace Koala6979.Join03
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row PoleData embed extend OrderAt InBox Shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (genToGeo orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_pos_of_mem orderAtPrimeGen_mul height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo
  exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two
  mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (Sym sym_iff PrimeCases)
open scoped BigOperators Classical
variable {w:Word} {Γ:Finset K} {s:Messages}
open MvPolynomial (pderiv)
variable {T:Finset Surface} {E:Jets}
variable {wt:Surface → ℕ}


section Exhaustion

/-- Maximality is expressed by divisibility so that any choice of
representatives for the associated irreducibles works. -/
def Head.Full (H:Head w):Prop:=
  ∀ f:Jets,Irreducible f → 0 < (shape4 f).t → delay w f ≤ (if 9 ≤ (shape4 f).j ∧ (shape4 f).j≠11 then 14 else 13) → f ∣ H.product

theorem Head.Full.delay_of_incidence {H:Head w} (h:H.Full)
    {P:Surface} (ha:H.product ∉ P) {f:Jets} (hf:Irreducible f)
    (ht:0 < (shape4 f).t) (hm:f ∈ P):10 < delay w f:=
  lt_of_not_ge fun hd => ha (P.mem_of_dvd (h f hf ht (by split <;> omega)) hm)

private theorem rel_insert {H:Head w} {f:Jets} (hf:Irreducible f)
    (hd: ¬ f ∣ H.product) :
    ∀ x ∈ insert f H.factors,∀ y ∈ insert f H.factors,x ≠ y → IsRelPrime x y:=by
  have h (g:Jets) (hg:g ∈ H.factors):IsRelPrime f g:=
    hf.isRelPrime_iff_not_dvd.mpr fun hfg =>
      hd (hfg.trans (dvd_prod_of_mem (fun x:Jets => x) hg))
  intro x hx y hy hne
  rcases mem_insert.mp hx with rfl | hxm
  · rcases mem_insert.mp hy with rfl | hy
    · exact (hne rfl).elim
    · exact h _ hy
  · rcases mem_insert.mp hy with rfl | hy
    · exact (h _ hxm).symm
    · exact H.rel _ hxm _ hy hne

theorem early_top {f:Jets} (hd:delay w f ≤ 14): (shape4 f).t < K1.p:=by
  obtain ⟨W,hn,hW,hu⟩:=Part21.deep_generator w
  have hn' :Part21.generic W ≠ 0:=by
    intro hz
    have hs:=Part21.generic_support W
    rw [hz,MvPolynomial.support_zero] at hs
    exact hn (MvPolynomial.support_eq_empty.mp hs.symm)
  have hv:f ∣ Part21.generic W:=
    (dvd_pow_self f (by omega:290-delay w f ≠ 0)).trans (delay_spec w f 290 W hW)
  have hb: (Part21.generic W).totalDegree ≤ 32160:= (bank_box 290 hu).1
  exact ((f.degreeOf_le_totalDegree 3).trans
    ((MvPolynomial.totalDegree_le_of_dvd_of_isDomain hv hn').trans hb)).trans_lt (by decide)

/-- Exhaust the positive-top factors using the integer budget from (6.1).
This also proves existence in the unit-product case. -/
theorem full_head (w:Word): ∃ H:Head w,H.Full:=by
  by_contra hnone
  have grow (n:ℕ): ∃ H:Head w,n ≤ ∑ f ∈ H.factors,ν f:=by
    induction n with
    | zero =>
      let H:Head w:= {
        factors:= ∅
        irr:=by simp
        top:=by simp
        rel:=by simp
        early:=by intro r W _; simp
        selected:=by simp
      }
      exact ⟨H,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨H,hn⟩:=ih
      have hm: ¬ H.Full:=fun h => hnone ⟨H,h⟩
      unfold Head.Full at hm
      push Not at hm
      obtain ⟨f,hf,ht,hs,hnf⟩:=hm
      have hd:delay w f ≤ 14:=hs.trans (by split <;> decide)
      have hnot:f ∉ H.factors:=fun h => hnf (dvd_prod_of_mem (fun x:Jets => x) h)
      have rel:=rel_insert (H:=H) hf hnf
      have hE:Early w (∏ g ∈ insert f H.factors,g):=by
        intro r W hW
        refine prod_power_dvd _ rel ?_
        intro g hg
        rcases mem_insert.mp hg with hgf | hg
        · subst g
          exact (pow_dvd_pow _ (by omega:r-14 ≤ r-delay w f)).trans (delay_spec w f r W hW)
        · have h:g ∣ H.product:=dvd_prod_of_mem (fun x:Jets => x) hg
          exact (pow_dvd_pow_of_dvd h _).trans (H.early r W hW)
      let J:Head w:= {
        factors:=insert f H.factors
        irr:=by
          intro g hg
          rcases mem_insert.mp hg with rfl | hg
          · exact hf
          · exact H.irr g hg
        top:=by
          intro g hg
          rcases mem_insert.mp hg with rfl | hg
          · exact ⟨ht,early_top hd⟩
          · exact H.top g hg
        rel:=rel
        early:=hE
        selected:=by
          intro g hg r W hW
          rcases mem_insert.mp hg with rfl | hg
          · exact (pow_dvd_pow _ (Nat.sub_le_sub_left hs _)).trans (delay_spec w g r W hW)
          · exact H.selected g hg r W hW
      }
      refine ⟨J,?_⟩
      change n+1 ≤ ∑ g ∈ insert f H.factors,ν g
      rw [sum_insert hnot]
      have hpos:0 < ν f:=
        (lt_of_lt_of_le ht (show (shape4 f).t ≤ (shape4 f).b from
          f.degreeOf_le_totalDegree 3)).trans_le (Nat.le_add_right _ _)
      omega
  obtain ⟨H,h⟩:=grow 79
  exact (by decide: ¬ (79:ℕ) ≤ 78) (h.trans H.weight_le)

/-- Numerical lower bound on the delay in the presence of the entire
early product. It uses the same mass, even for prefix pricing. -/
theorem Head.delay_test (H:Head w) {f:Jets} (hf:Irreducible f)
    (hd: ¬ f ∣ H.product) {v k:ℕ} (hv:v ≤ ν H.product)
    (ht:81 * 101794^5 < scale *
      (ν f * (Part28.mass - (k-1)*Part28.supportSize) +
        v * (Part28.mass - 14*Part28.supportSize))) :
    k ≤ delay w f:=by
  have hnot:f ∉ H.factors:=fun h => hd (dvd_prod_of_mem (fun x:Jets => x) h)
  have hn: ∀ g ∈ insert f H.factors,g ≠ 0:=by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact hf.ne_zero
    · exact (H.irr g hg).ne_zero
  have hb:=delay_budget _ (delay w) hn (rel_insert (H:=H) hf hd) (fun g _ => delay_spec w g)
  refine Part28.delay_test H.factors f hnot ν (delay w) hb H.delay_bound v k ?_ ht
  refine hv.trans (le_of_eq ?_)
  unfold ν
  rw [H.shape.1,H.shape.2.1,mul_sum,sum_add_distrib]


/-- A shape-only test for the direct derivative cost. The alternatives
are exclusion by the early product, (6.1), and the individual box test.
The last alternative also covers the exceptional small shapes. -/
def DelayCheck (H:Head w) (f:Jets) (e:ℕ):Prop:=
  e ≤ (if 9 ≤ (shape4 f).j ∧ (shape4 f).j≠11 then 15 else 14) ∨
  (81 * 101794^5 < scale *
    (ν f * (Part28.mass - (e-1)*Part28.supportSize) +
     ν H.product * (Part28.mass - 14*Part28.supportSize))) ∨
  (e-1 ≤ Part21.layers ∧
    (e-1) * Part28.supportSize +
      (∑ i ∈ range (Part21.layers-(e-1)),
        Part28.earlyLayer (shape4 f).b (shape4 f).j (i+1)) < Part28.mass)

theorem Small.of_test {H:Head w} (hH:H.Full) (ha: ∀ P ∈ T,H.product ∉ P)
    {f:Jets} (hi:Irreducible f) (ht:0 < (shape4 f).t) (hp: (shape4 f).t < K1.p)
    {e u cost:ℕ} (he:10 < e) (test:DelayCheck H f e)
    (hprice:u * B_A (Part41.chart (shape4 f)) (shape4 f)
      (Part41.clip (Part41.residual (shape4 H.product) (e-14))) ≤ (e-3)*cost) :
    Small H T u f cost:=by
  by_cases h: ∀ P ∈ T,f ∉ P
  · exact Or.inl h
  push Not at h
  obtain ⟨P,hP,hm⟩:=h
  refine Or.inr (Or.inr ⟨hi,ht,hp,Or.inl ⟨e,he,?_,hprice⟩⟩)
  rcases test with hfloor | hmass | ⟨hle,hbox⟩
  · have hh:(if 9 ≤ (shape4 f).j ∧ (shape4 f).j≠11 then 15 else 14) = (if 9 ≤ (shape4 f).j ∧ (shape4 f).j≠11 then 14 else 13)+1:=by split <;> decide
    rw [hh] at hfloor
    exact hfloor.trans (Nat.succ_le_of_lt (lt_of_not_ge fun hd => ha P hP (P.mem_of_dvd (hH f hi ht hd) hm)))
  · exact H.delay_test hi (fun h => ha P hP (P.mem_of_dvd h hm)) le_rfl hmass
  · have:=delay_box (w:=w) hi.ne_zero ht hle hbox
    omega

end Exhaustion


section Factors

/-- Repetitions and associates are removed while retaining the cover of
all prime incidences. -/
def RadicalFactors (W:Jets) (S:Finset Jets):Prop:=
  (∀ f ∈ S,Irreducible f) ∧
  (∀ f ∈ S,∀ g ∈ S,f ≠ g → IsRelPrime f g) ∧
  (∏ f ∈ S,f) ∣ W ∧
  ∀ P:Surface,P.IsPrime → W ∈ P → ∃ f ∈ S,f ∈ P

theorem radical_factors {W:Jets} (hn:W ≠ 0): ∃ S,RadicalFactors W S:=by
  induction W using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu =>
    refine ⟨∅,by simp,by simp,by simp,?_⟩
    intro P hP h
    exact (hP.ne_top (P.eq_top_of_isUnit_mem h hu)).elim
  | h₃ a p ha hp ih =>
    obtain ⟨S,hf,hr,hd,hc⟩:=ih ha
    by_cases h: ∃ f ∈ S,p ∣ f
    · obtain ⟨f,hm,hdiv⟩:=h
      refine ⟨S,hf,hr,hd.trans (dvd_mul_left _ _),?_⟩
      intro P hP hin
      rcases hP.mem_or_mem hin with h₁ | h₂
      · exact ⟨f,hm,P.mem_of_dvd hdiv h₁⟩
      · exact hc P hP h₂
    have hnot:p ∉ S:=fun h' => h ⟨p,h',dvd_refl _⟩
    have rel (f:Jets) (hf' :f ∈ S):IsRelPrime p f:=
      hp.irreducible.isRelPrime_iff_not_dvd.mpr (fun he => h ⟨f,hf',he⟩)
    refine ⟨insert p S,?_,?_,?_,?_⟩
    · intro g hg
      rcases mem_insert.mp hg with hgp | hg
      · subst g
        exact hp.irreducible
      · exact hf g hg
    · intro g hg f hmf hne
      rcases mem_insert.mp hg with hgp | hg
      · subst g
        rcases mem_insert.mp hmf with hfp | hmf
        · exact (hne hfp.symm).elim
        · exact rel _ hmf
      · rcases mem_insert.mp hmf with hfp | hmf
        · subst f
          exact (rel _ hg).symm
        · exact hr g hg f hmf hne
    · rw [prod_insert hnot]
      exact mul_dvd_mul (dvd_refl p) hd
    · intro P hP hin
      rcases hP.mem_or_mem hin with h₁ | h₂
      · exact ⟨p,mem_insert_self _ _,h₁⟩
      · obtain ⟨f,hf',hfp⟩:=hc P hP h₂
        exact ⟨f,mem_insert_of_mem hf',hfp⟩

theorem mark_prime (s:Messages) (a:K): (mark s a).IsPrime:=by
  letI: (K1_13_6.markIdeal (extend (s a))).IsPrime:=RingHom.ker_isPrime _
  exact Ideal.comap_isPrime Part25.base (K1_13_6.markIdeal (extend (s a)))

theorem point_factors {R:Row 4} (hp:Point Γ s R) :
    ∃ S,RadicalFactors (Part21.generic R) S ∧
      ∀ a ∈ Γ,∃ f ∈ S,f ∈ mark s a:=by
  have hn:Part21.generic R ≠ 0:=by
    intro hz
    have hs:=Part21.generic_support R
    rw [hz,MvPolynomial.support_zero] at hs
    exact hp.1 (MvPolynomial.support_eq_empty.mp hs.symm)
  obtain ⟨S,hS⟩:=radical_factors hn
  refine ⟨S,hS,fun a ha => hS.2.2.2 _ (mark_prime s a) ?_⟩
  change Part25.base (Part25.nativeRow R) ∈ K1_13_6.markIdeal (extend (s a))
  rw [Part25.base_row]
  exact K1_13_7_2.mem_markIdeal.mpr (hp.2.2.2 a ha)

end Factors


section LocalPayments

def incident (Γ seed:Finset K) (s:Messages) (f:Jets):Finset K:=
  (Γ \ seed).filter fun a => f ∈ mark s a

private theorem through_factor (S:Finset Jets) (P:Surface) (hp:P.IsPrime)
    (h: (∏ f ∈ S,f) ∈ P): ∃ f ∈ S,f ∈ P:=by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty] at h
    exact (hp.ne_top (P.eq_top_of_isUnit_mem h isUnit_one)).elim
  | @insert f S hf ih =>
    rw [prod_insert hf] at h
    rcases hp.mem_or_mem h with h₁ | h₂
    · exact ⟨f,mem_insert_self _ _,h₁⟩
    · obtain ⟨g,hg,hm⟩:=ih h₂
      exact ⟨g,mem_insert_of_mem hg,hm⟩

/-- Each point factor can be treated independently. The local cover is
only needed on its own marks outside the seed and early product. -/
structure LocalPayments (Γ:Finset K) (s:Messages) (H:Head w) (S:Finset Jets) where
  seed:Finset K
  seed_bound:seed.card ≤ 59600
  price:ℕ → ℕ → ℕ
  early_cost: ∀ f ∈ H.factors,(incident Γ seed s f).card ≤ price (shape4 f).b (shape4 f).j
  merge: ∀ x y u v,H.state x y → H.state u v → H.state (x+u) (y+v) →
    price x y + price u v ≤ price (x+u) (y+v)
  base:Jets → ℕ
  extra:Jets → ℕ
  base_rate: ∀ f ∈ S,121 * base f ≤
    250000000000000 * ((shape4 f).b + 36*(shape4 f).j)
  extra_rate: ∀ f ∈ S,delay w f ≤ 89 →
    63 * extra f ≤ 800000000000000 * ν f
  deleted:Jets → Finset K
  del_cost: ∀ f ∈ S,(deleted f).card ≤
    base f + if delay w f ≤ 89 then extra f else 0
  primes:Jets → Finset Surface
  count: ∀ f ∈ S,(primes f).card ≤ (shape4 f).b * (32160+(shape4 f).b+1)
  allowed:Jets → K → Surface → Prop
  assign: ∀ f ∈ S,∀ a ∈ Γ,a ∉ seed → H.product ∉ mark s a →
    f ∈ mark s a → a ∉ deleted f → ∃ P ∈ primes f,Branch w P ∧ Witness s a P ∧ allowed f a P

variable {S:Finset Jets} {H:Head w} {R:Row 4}

def LocalPayments.assemble (D:LocalPayments Γ s H S)
    (hs:RadicalFactors (Part21.generic R) S)
    (hc: ∀ a ∈ Γ,∃ f ∈ S,f ∈ mark s a):Removal w Γ s R where
  head:=H
  seed:=D.seed
  seed_bound:=D.seed_bound
  early:=incident Γ D.seed s
  price:=D.price
  early_cost:=D.early_cost
  merge:=D.merge
  factors:=S
  divisor:=hs.2.2.1
  rel:=hs.2.1
  base:=D.base
  extra:=D.extra
  base_rate:=D.base_rate
  extra_rate:=D.extra_rate
  deleted:=D.deleted
  del_cost:=D.del_cost
  candidates:=S.biUnion D.primes
  allowed:=fun a P => ∃ f ∈ S,f ∈ mark s a ∧ P ∈ D.primes f ∧ D.allowed f a P
  count:=card_biUnion_le.trans (sum_le_sum D.count)
  cover:=by
    intro a ha hn he hd
    have avoid:H.product ∉ mark s a:=by
      intro h
      obtain ⟨g,hg,hm⟩:=through_factor H.factors _ (mark_prime s a) h
      exact he (mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,hn⟩,hm⟩⟩)
    obtain ⟨f,hf,hm⟩:=hc a ha
    obtain ⟨P,hP,hb,hw,hal⟩:=D.assign f hf a ha hn avoid hm
      (fun h => hd (mem_biUnion.mpr ⟨f,hf,h⟩))
    exact ⟨avoid,P,mem_biUnion.mpr ⟨f,hf,hP⟩,hb,hw,f,hf,hm,hP,hal⟩

theorem LocalPayments.settle (D:LocalPayments Γ s H S)
    (hp:Point Γ s R) (hs:RadicalFactors (Part21.generic R) S)
    (hc: ∀ a ∈ Γ,∃ f ∈ S,f ∈ mark s a)
    (pay: (D.assemble hs hc).Payable) :
    Γ.card ≤ 274647642672309735 ∧ Γ.card ≤ 274647642672309735:=
  (D.assemble hs hc).settle hp pay

end LocalPayments

end
end Koala6979.Join03
