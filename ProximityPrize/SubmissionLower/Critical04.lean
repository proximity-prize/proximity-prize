import ProximityPrize.SubmissionLower.MidGlue

/-!
Allocation 01, middle window. The initial family of sections and the retained
factor set are propagated together. We bound each of the four coordinates of
the original section union as well as the charge on the actual passing subset.

This file only needs the declarations of MidGlue through the end of Fixed.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Crit04
noncomputable section
open Finset
open scoped Classical BigOperators
open K1 (I K p)
open K1_14 (Jet Shape jetAt graphEval seedHasse)
open K1_14_2 (Ambient ODE toJet jetMarkHom eval_toJet fixedAt OnJet)
open K1_14_2_2 (RowCaps FixedPart eval_fixed Fits mass sectionDegree
  mass_mono dot sum_dot sum_union_le)
open K1_14_2_2_2 (ordinaryBudget)
open P1_7_4 (introWeight degreeVector)
open P1_7_4_1 (IntroFactors SectionGeometry factorDegree factorMass weightedDegree
  weighted_factors factorTariff strip initial_factors retained_mass collect proper_cover
  irreducible_cut own_J_le_B own_caps residual_tariff terminal_piece ordinary_charge)
open Part31 (Genuine PairTest)
open Part32 (Pool Box marks Covered price)
open Join04 (Selection Chain Clean initial shapeMF reserveMF mh ml
  off off_sub AtMark odeFee ode_fee Sharp sharp_fixed CutCheck cut_checked
  sum4 dot_eq PairCheck paired_fit)

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34203 u del}
  {Γ:Finset K} {F:P1.FamilyAt 179506 M Γ}

abbrev Degrees:=Fin 3 → ℕ

def root (F:P1.FamilyAt 179506 M Γ) (D:Finset Jet) (x:K):Prop:=
  ∃ f ∈ D,jetAt f (M.label x) (F.scalar x) = 0

theorem zero_at {x:K} {l:ℕ} {P:Jet} (h:AtMark F x (l+1) P) :
    jetAt P (M.label x) (F.scalar x) = 0:=by
  rw [← eval_toJet]
  exact RingHom.mem_ker.mp (show toJet P ∈ RingHom.ker
    (jetMarkHom (M.label x) (F.scalar x)) from h [] (Nat.succ_pos _))

def hits (F:P1.FamilyAt 179506 M Γ) (G:ODE):Finset K:=
  Γ.filter fun x => fixedAt G (F.scalar x) = 0

def charge (t:Shape):ℕ:=odeFee t.B (min t.J (t.B+1))

private theorem hits_le (F:P1.FamilyAt 179506 M Γ) (hi:M.overhead.toNat ≤ 3062)
    {P:Jet} {t:Shape} (e:FixedPart P t) (legal:1 ≤ t.B ∧ t.B+1 < p) :
    (hits F e.equation).card ≤ charge t:=
  ode_fee F hi legal.1 legal.2 e.equation e.equation_caps

/-- Use a single fixed equation for each row over the entire family. In
particular R is paid separately, so no identification of fixed parts after
removing a power of the late prime is needed. -/
def cleanAt (s:Selection F) (A:Pool):Prop:=
  (∀ i,Clean A (s.P i) (shapeMF i)) ∧ Clean A s.H mh.shape ∧
    Clean A s.R (shapeMF 8) ∧ Clean A s.L' ml.shape

def supported (F:P1.FamilyAt 179506 M Γ) (paid:Finset K) (A:Pool):Prop:=
  ∀ J ∈ A,∃ x ∈ Γ,x ∉ paid ∧ OnJet J (M.label x) (F.scalar x)

private theorem clean_of_support {P:Jet} {t:Shape} (e:FixedPart P t)
    {paid:Finset K} {A:Pool} (supp:supported F paid A)
    (inside:hits F e.equation ⊆ paid):Clean A P t:=by
  refine ⟨e,?_⟩
  intro J hJ bad
  obtain ⟨x,hx,out,onJ⟩:=supp J hJ
  apply out
  apply inside
  refine mem_filter.mpr ⟨hx,?_⟩
  rw [← eval_fixed (M.label x)]
  exact RingHom.mem_ker.mp (onJ bad)

private theorem all_charges :
    (p+1)*1530 + ((∑ i:Fin 9,charge (shapeMF i)) +
      (charge mh.shape + (charge (shapeMF 8) + charge ml.shape))) ≤
      6702000000000:=by decide +kernel

/-- Factor the actual first row. Every mark off the early exceptional
graph either pays here or gives a root of a retained irreducible. -/
theorem first_forms (s:Selection F) (hi:M.overhead.toNat ≤ 3062) :
    ∃ (D:Finset Jet) (paid:Finset K),
      IntroFactors (s.P 0) D ∧ (∀ j,factorMass D j ≤ degreeVector (shapeMF 0) j) ∧
      paid.card ≤ 6702000000000 ∧
      (∀ x ∈ off F s.early,x ∈ paid ∨ root F D x) ∧
      ∀ A:Pool,supported F paid A → cleanAt s A:=by
  let E (i:Fin 9):FixedPart (s.P i) (shapeMF i):=
    Classical.choice (K1_14_2_2_1.proof _ _ (s.pn i) (s.pc i))
  obtain ⟨H⟩:=K1_14_2_2_1.proof _ _ s.hn s.hc
  obtain ⟨R⟩:=K1_14_2_2_1.proof _ _ s.rn s.rc
  obtain ⟨L⟩:=K1_14_2_2_1.proof _ _ s.ln s.lc
  obtain ⟨a⟩:=strip (s.pn 0) (s.pc 0) (E 0)
  obtain ⟨D,hD,cap,roots⟩:=initial_factors a
  let direct:=Γ.filter fun x => graphEval (M.label x) a.content = 0
  let rows:= (univ:Finset (Fin 9)).biUnion fun i => hits F (E i).equation
  let other:=hits F H.equation ∪ (hits F R.equation ∪ hits F L.equation)
  let paid:=direct ∪ (rows ∪ other)
  have pay (i:Fin 9):hits F (E i).equation ⊆ paid:=by
    intro x m
    exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,m⟩))
  refine ⟨D,paid,hD,cap,?_,?_,?_⟩
  · have seed:direct.card ≤ (p+1)*1530:=by
      let C:K1_14_3.SeedCover:= ⟨a.content,a.content_ne,∅⟩
      have small:a.content.totalDegree ≤ 1530:=a.content_le
      have γ:=K1_14_3.seed_count (T:=direct) (Part29.label_injective M).injOn C
        (small.trans_lt (by decide)) (fun _ m => Or.inl (mem_filter.mp m).2)
      have h:direct.card ≤ (p+1)*a.content.totalDegree:=by
        simpa only [C,card_empty,Nat.add_zero] using γ
      exact h.trans (Nat.mul_le_mul_left _ small)
    have legal: ∀ i:Fin 9,1 ≤ (shapeMF i).B ∧ (shapeMF i).B+1 < p:=
      by decide +kernel
    have rowCost:rows.card ≤ ∑ i:Fin 9,charge (shapeMF i):=
      card_biUnion_le.trans (sum_le_sum fun i _ => hits_le F hi (E i) (legal i))
    have otherCost:other.card ≤ charge mh.shape + (charge (shapeMF 8) + charge ml.shape):=
      (card_union_le _ _).trans (Nat.add_le_add (hits_le F hi H (by decide))
        ((card_union_le _ _).trans (Nat.add_le_add (hits_le F hi R (legal 8))
          (hits_le F hi L (by decide)))))
    exact (card_union_le _ _).trans ((Nat.add_le_add seed
      ((card_union_le _ _).trans (Nat.add_le_add rowCost otherCost))).trans all_charges)
  · intro x hx
    have m:=off_sub F s.early hx
    rcases a.covers _ _ (zero_at (l:=reserveMF 0) (s.contact x hx 0)) with h | h | h
    · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨m,h⟩))
    · exact Or.inl (pay 0 (mem_filter.mpr ⟨m,h⟩))
    · exact Or.inr (roots _ _ h)
  · intro A supp
    have sub:other ⊆ paid:=fun _ m => mem_union_right _ (mem_union_right _ m)
    refine ⟨fun i => clean_of_support (E i) supp (pay i),
      clean_of_support H supp ?_,clean_of_support R supp ?_,clean_of_support L supp ?_⟩
    · exact fun _ m => sub (mem_union_left _ m)
    · exact fun _ m => sub (mem_union_right _ (mem_union_left _ m))
    · exact fun _ m => sub (mem_union_right _ (mem_union_right _ m))


/-! ### The six geometric cuts -/

variable {s:Selection F} {D T:Finset Jet} {S:Pool}

/-- The bound for a visit depends on exactly the factors discarded there.
Only the final visit incurs the extra ordinary-component allowance. -/
def output (t:Shape) (D:Finset Jet) (extra:Box) (k:Fin 4):=
  weightedDegree (introWeight t k) D + extra k

structure Cut (s:Selection F) (D T:Finset Jet) (S:Pool)
    (t:Shape) (extra:Box):Prop where
  sub:T ⊆ D
  geom:SectionGeometry S
  size:Fits S (output t (D \ T) extra)
  cover: ∀ x ∈ off F s.early,root F D x →
    root F T x ∨ ∃ J ∈ S,OnJet J (M.label x) (F.scalar x)

/-- Retain exactly the factors dividing all the indicated first-row
Hasse forms. A failing form gives a proper cut through each incident mark. -/
theorem cut_free (s:Selection F) (i:Fin 9) (hd:IntroFactors (s.P 0) D) :
    ∃ (T:Finset Jet) (S:Pool),Cut s D T S (shapeMF i) (fun _ => 0) ∧
      ∀ j,factorMass T j ≤ degreeVector (shapeMF i) j / (reserveMF i+1):=by
  let t:=shapeMF i
  let r:=reserveMF i
  let tests (f:Jet):= ∀ j a,a ≤ r → f ∣ seedHasse j a (s.P i)
  let T:=D.filter tests
  have sub:T ⊆ D:=filter_subset _ _
  have legal: ∀ k:Fin 9,(shapeMF k).J ≤ (shapeMF k).B ∧
      (shapeMF k).U < p ∧ reserveMF k < p:=by decide +kernel
  obtain ⟨slope,seed,sm⟩:=legal i
  have small:=retained_mass (hd.mono sub) (s.pn i) (s.pc i) seed r
    (fun _ h => (mem_filter.mp h).2)
  obtain ⟨S,geom,size,cover⟩:=collect (D \ T)
    (fun f k => factorTariff t k f)
    (fun f z R => jetAt f z R = 0 ∧
      ∀ j a,a ≤ r → jetAt (seedHasse j a (s.P i)) z R = 0) (by
      intro f m
      obtain ⟨orig,out⟩:=mem_sdiff.mp m
      have bad: ¬ tests f:=fun ok => out (mem_filter.mpr ⟨orig,ok⟩)
      unfold tests at bad
      push Not at bad
      obtain ⟨j,a,le,avoid⟩:=bad
      have irr:= (hd.factors f orig).1
      obtain ⟨B,g,b,h⟩:=proper_cover (irreducible_cut irr avoid)
        (own_J_le_B irr.ne_zero) slope (own_caps f)
        (P1_7_4_1_2.proof t (s.P i) (s.pc i) j a)
      exact ⟨B,g,fun k => (b k).trans_eq (residual_tariff f t slope k),
        fun z R hz => h z R hz.1 (hz.2 j a le)⟩)
  refine ⟨T,S,⟨sub,geom,?_,?_⟩,small⟩
  · intro k
    unfold output
    rw [Nat.add_zero,weighted_factors]
    exact size k
  · rintro x hx ⟨f,m,z⟩
    by_cases keep:f ∈ T
    · exact Or.inl ⟨f,keep,z⟩
    refine Or.inr (cover f (mem_sdiff.mpr ⟨m,keep⟩) _ _ ⟨z,?_⟩)
    intro j a le
    exact Lower6960.MainPrefixSource.hasse_at_mark (r:=reserveMF i)
      (s.contact x hx i) j a le (le.trans_lt sm)

def ordinary (c:Degrees):=ordinaryBudget (c 2) (c 0)

/-- Account for every remaining factor, even when the row and the
helper share an ordinary irreducible. -/
theorem cut_helper (s:Selection F) (hd:IntroFactors (s.P 0) D)
    {c:Degrees} (bound: ∀ j,factorMass D j ≤ c j) :
    ∃ S:Pool,Cut s D ∅ S mh.shape (ordinary c):=by
  obtain ⟨S,g,b,h⟩:=collect D
    (fun f k => factorTariff mh.shape k f + ordinaryBudget (factorDegree f 2) (factorDegree f 0) k)
    (fun f z R => jetAt f z R = 0 ∧ jetAt s.H z R = 0)
    (terminal_piece hd (s.no_early 0) s.hc (by decide) (by decide) s.hn)
  refine ⟨S,empty_subset D,g,?_,?_⟩
  · intro k
    unfold output
    rw [sdiff_empty,weighted_factors]
    have hb:=b k
    change mass S k ≤ ∑ d ∈ D,(factorTariff mh.shape k d + ordinaryBudget (factorDegree d 2) (factorDegree d 0) k) at hb
    rw [sum_add_distrib] at hb
    exact hb.trans (Nat.add_le_add le_rfl (ordinary_charge D c bound k))
  · rintro x hx ⟨f,m,z⟩
    exact Or.inr (h f m _ _ ⟨z,zero_at (l:=5) (s.h_contact x (off_sub F s.early hx))⟩)


/-! ### Pay on the discarded ideals and keep the first pair -/

def passes (s:Selection F) (J:Ideal Ambient):Prop:=
  Genuine J ∧ PairTest (s.P 1) s.H 2 6 J

def kept (s:Selection F) (S:Pool):Pool:=S.filter (passes s)

def retired (s:Selection F) (S:Pool):Finset K:=
  (S \ kept s S).biUnion (marks F (off F s.early))

def priceOf (s:Selection F) (S:Pool):ℕ:=
  (retired s S).card + dot initial.old (mass (kept s S))

abbrev Prices (cap v:Box) (α β:ℕ):Prop:=
  (∀ k,cap k < p) ∧ Sharp cap v ∧ CutCheck mh.shape cap α β ∧
    (∀ k,price mh.shape α β k ≤ v k) ∧ ∀ k,initial.old k ≤ v k

private theorem first_failure (s:Selection F) (hi:M.overhead.toNat ≤ 3062)
    {cap v:Box} {α β:ℕ} (prices:Prices cap v α β)
    (geom:SectionGeometry S) (fit:Fits S cap)
    (J:Ideal Ambient) (m:J ∈ S \ kept s S) :
    (marks F (off F s.early) J).card ≤ dot v (sectionDegree J):=by
  obtain ⟨orig,out⟩:=mem_sdiff.mp m
  obtain ⟨small,sharp,rate,unitPrice,_⟩:=prices
  by_cases gen:Genuine J
  · have failed:J ∈ S \ S.filter (PairTest (s.P 1) s.H 2 6):=by
      refine mem_sdiff.mpr ⟨orig,?_⟩
      intro h
      exact out (mem_filter.mpr ⟨orig,gen,(mem_filter.mp h).2⟩)
    have caps:RowCaps (s.P 1) mh.shape:=by
      intro j i nz
      obtain ⟨b,jb,u⟩:=s.pc 1 j i nz
      exact ⟨b.trans (by decide),jb.trans (by decide),u.trans (by decide)⟩
    obtain ⟨Q,hQ,avoid,zero⟩:=Part31.pair_failure
      (F:=Part31.restrictFamily F (off_sub F s.early)) (A:=S)
      (P:=s.P 1) (Q:=s.H) (l:=2) (n:=6) (s:=mh.shape)
      (fun x hx => s.contact x hx 1)
      (fun x hx => s.h_contact x (off_sub F s.early hx))
      caps (s.pn 1) (by decide) (Or.inl s.hc) J failed
    obtain ⟨a,b,bound,good,le⟩:=cut_checked fit rate J orig
    have height:131071 + M.overhead.toNat ≤ Part32.middle.deg:=by
      change 131071 + M.overhead.toNat ≤ 134133
      omega
    have cr:=Part32.curve_bound (F:=F) height (off_sub F s.early) good
    refine (Part32.proper_count (F:=F) (Δ:=off F s.early) (s:=mh.shape)
      gen.1 (by decide) hQ avoid zero bound cr).trans ?_
    exact sum_le_sum fun k _ => Nat.mul_le_mul_right _ ((le k).trans (unitPrice k))
  · have cost:=sharp_fixed (Part31.restrictFamily F (off_sub F s.early)) hi sharp
    exact Part31.fixed_exit cost geom fit small orig gen

/-- Only charge marks on the current side of the exceptional split. All
successes keep their exact credit even when they coincide with earlier ideals. -/
theorem settle (s:Selection F) (hi:M.overhead.toNat ≤ 3062)
    {cap v:Box} {α β:ℕ} (prices:Prices cap v α β)
    (geom:SectionGeometry S) (fit:Fits S cap) :
    priceOf s S ≤ dot v (mass S):=by
  let B:=kept s S
  have sub:B ⊆ S:=filter_subset _ _
  have loss: (retired s S).card ≤ dot v (mass (S \ B)):=by
    rw [← sum_dot]
    exact card_biUnion_le.trans (sum_le_sum (first_failure s hi prices geom fit))
  have keep:dot initial.old (mass B) ≤ dot v (mass B):=
    sum_le_sum fun k _ => Nat.mul_le_mul_right _ (prices.2.2.2.2 k)
  refine (Nat.add_le_add loss keep).trans_eq ?_
  rw [← sum_dot,← sum_dot,← sum_dot]
  exact sum_sdiff sub


/-- A repeated ideal has the same test outcome at either visit. In
particular its rejected incidences and its retained mass each count once. -/
theorem price_union (s:Selection F) (R S:Pool) :
    priceOf s (R ∪ S) ≤ priceOf s R + priceOf s S:=by
  have pass:kept s (R ∪ S) = kept s R ∪ kept s S:=by
    ext J
    simp only [kept,mem_filter,mem_union]
    exact ⟨fun h => h.1.elim (fun a => Or.inl ⟨a,h.2⟩) (fun b => Or.inr ⟨b,h.2⟩),
      fun h => h.elim (fun a => ⟨Or.inl a.1,a.2⟩) (fun b => ⟨Or.inr b.1,b.2⟩)⟩
  have sub:retired s (R ∪ S) ⊆ retired s R ∪ retired s S:=by
    intro x hx
    obtain ⟨J,m,z⟩:=mem_biUnion.mp hx
    obtain ⟨h,lost⟩:=mem_sdiff.mp m
    rw [pass] at lost
    rcases mem_union.mp h with a | b
    · exact mem_union_left _ (mem_biUnion.mpr ⟨J,
        mem_sdiff.mpr ⟨a,fun ok => lost (mem_union_left _ ok)⟩,z⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨J,
        mem_sdiff.mpr ⟨b,fun ok => lost (mem_union_right _ ok)⟩,z⟩)
  have loss:= (card_le_card sub).trans (card_union_le _ _)
  have live:dot initial.old (mass (kept s (R ∪ S))) ≤
      dot initial.old (mass (kept s R)) + dot initial.old (mass (kept s S)):=by
    rw [pass,← sum_dot,← sum_dot,← sum_dot]
    exact sum_union_le (fun J => dot initial.old (sectionDegree J)) _ _
  exact (Nat.add_le_add loss live).trans_eq (by unfold priceOf; ac_rfl)

/-! ### Propagate the raw pool -/

def prod3 (w c:Degrees):=w 0 * c 0 + w 1 * c 1 + w 2 * c 2

def cross (t:Shape) (v:Box) (j:Fin 3):ℕ:=
  sum4 v (fun k => introWeight t k j)

def box (t:Shape) (c:Degrees) (e:Box) (k:Fin 4):ℕ:=
  prod3 (introWeight t k) c + e k

def rise (a b c:Degrees):=prod3 (fun j => b j - a j) c

private theorem prod3_eq (w c:Degrees):prod3 w c = ∑ j,w j * c j:=by
  simp only [Fin.sum_univ_three,prod3,Nat.add_assoc]

private theorem cross_eq (t:Shape) (v e:Box) (D:Finset Jet) :
    dot v (output t D e) = weightedDegree (cross t v) D + sum4 v e:=by
  have eq (j:Fin 3):cross t v j = ∑ k,v k * introWeight t k j:=
    (dot_eq v (fun k => introWeight t k j)).symm
  rw [← dot_eq v e]
  simp only [dot,output,weightedDegree,eq,mul_add,sum_add_distrib,mul_sum,sum_mul,mul_assoc]
  rw [Finset.sum_comm]

/-- Transfer from an old linear bound to a new one. The price of the
discarded factors need only be dominated by the new coefficients. -/
private theorem transfer {c a b w:Degrees} (sub:T ⊆ D)
    (cap: ∀ j,factorMass D j ≤ c j)
    (inc: ∀ j,a j ≤ b j ∧ w j ≤ b j) :
    weightedDegree w (D \ T) + weightedDegree b T ≤
      weightedDegree a D + rise a b c:=by
  have split:weightedDegree b (D \ T) + weightedDegree b T = weightedDegree b D:=by
    simp only [weighted_factors]
    exact sum_sdiff sub
  calc
    _ ≤ weightedDegree b (D \ T) + weightedDegree b T:=
      Nat.add_le_add (sum_le_sum fun j _ => Nat.mul_le_mul_right _ (inc j).2) le_rfl
    _ = weightedDegree b D:=split
    _ ≤ _:=by
      unfold rise weightedDegree
      rw [prod3_eq,← sum_add_distrib]
      refine sum_le_sum ?_
      intro j _
      calc
        b j * factorMass D j = (a j + (b j - a j)) * factorMass D j:=by
          rw [Nat.add_sub_of_le (inc j).1]
        _ ≤ _:=by
          rw [Nat.add_mul]
          exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (cap j))

/-- The four raw bounds are independent of which components eventually
pass. The fifth bound pays for failed incidences and for the passing mass. -/
structure Account where
  cap:Degrees
  axes:Fin 4 → Degrees
  gross:Box
  rate:Degrees
  limit:ℕ

abbrev Change (a b:Account) (t:Shape) (e v:Box):Prop:=
  (∀ k j,a.axes k j ≤ b.axes k j ∧ introWeight t k j ≤ b.axes k j) ∧
  (∀ k,a.gross k + rise (a.axes k) (b.axes k) a.cap + e k ≤ b.gross k) ∧
  (∀ j,a.rate j ≤ b.rate j ∧ cross t v j ≤ b.rate j) ∧
  a.limit + rise a.rate b.rate a.cap + sum4 v e ≤ b.limit

structure State (s:Selection F) (start:Finset Jet) (a:Account)
    (D:Finset Jet) (R:Pool):Prop where
  factors:IntroFactors (s.P 0) D
  cap: ∀ j,factorMass D j ≤ a.cap j
  geom:SectionGeometry R
  cover: ∀ x ∈ off F s.early,root F start x →
    root F D x ∨ ∃ J ∈ R,OnJet J (M.label x) (F.scalar x)
  bounds: ∀ k,mass R k + weightedDegree (a.axes k) D ≤ a.gross k
  cost:priceOf s R + weightedDegree a.rate D ≤ a.limit

variable {start:Finset Jet} {R:Pool} {a b:Account}

/-- Append precisely the proper sections of this visit, independently
of the current aggregate caps. Shrink the factor triple after charging. -/
theorem propagate (h:State s start a D R) (hi:M.overhead.toNat ≤ 3062)
    {t:Shape} {e v:Box} {α β:ℕ} (cut:Cut s D T S t e)
    (small: ∀ j,factorMass T j ≤ b.cap j)
    (rates:Prices (box t a.cap e) v α β) (step:Change a b t e v) :
    State s start b T (R ∪ S):=by
  obtain ⟨axes,gross,rate,lim⟩:=step
  refine ⟨h.factors.mono cut.sub,small,?_,?_,?_,?_⟩
  · intro J m
    exact (mem_union.mp m).elim (h.geom J) (cut.geom J)
  · intro x hx rootX
    rcases h.cover x hx rootX with d | ⟨J,m,onJ⟩
    · rcases cut.cover x hx d with t | ⟨J,m,onJ⟩
      · exact Or.inl t
      · exact Or.inr ⟨J,mem_union_right _ m,onJ⟩
    · exact Or.inr ⟨J,mem_union_left _ m,onJ⟩
  · intro k
    have union:mass (R ∪ S) k ≤ mass R k + mass S k:=
      sum_union_le (fun J => sectionDegree J k) R S
    have inc:=transfer (a:=a.axes k) (b:=b.axes k) (w:=introWeight t k)
      cut.sub h.cap (axes k)
    have prevBound:=h.bounds k
    have add:mass S k ≤ weightedDegree (introWeight t k) (D \ T) + e k:=cut.size k
    have nextBound:=gross k
    omega
  · have fit:Fits S (box t a.cap e):=by
      intro k
      change mass S k ≤ prod3 (introWeight t k) a.cap + e k
      refine (cut.size k).trans (Nat.add_le_add ?_ le_rfl)
      rw [prod3_eq]
      exact sum_le_sum fun j _ => Nat.mul_le_mul_left _
        ((P1_7_4_1.factorMass_mono (sdiff_subset:D \ T ⊆ D) j).trans (h.cap j))
    have one:priceOf s S ≤ dot v (output t (D \ T) e):=
      (settle s hi rates cut.geom fit).trans
        (sum_le_sum fun k _ => Nat.mul_le_mul_left _ (cut.size k))
    rw [cross_eq] at one
    have union:=price_union s R S
    have inc:=transfer (a:=a.rate) (b:=b.rate) (w:=cross t v) cut.sub h.cap rate
    have prev:=h.cost
    omega


/-! ### The actual visits -/

def beginAt:Account:=
  ⟨degreeVector (shapeMF 0),fun _ _ => 0,fun _ => 0,fun _ => 0,0⟩

def after1:Account:=
  ⟨![86,19,854],introWeight (shapeMF 1),![10808,117920,538148,2613240],
   ![171110681757428,618425043151636,14552119569136],71458439214031248⟩

def after2:Account:=
  ⟨![52,11,487],introWeight (shapeMF 2),![12085,129350,592266,2819908],
   ![171110681757428,618425043151636,14552119569136],71458439214031248⟩

def after3:Account:=
  ⟨![34,7,316],introWeight (shapeMF 3),![13341,142603,652880,3104803],
   ![171110681757428,618425043151636,14552119569136],71458439214031248⟩

def after4:Account:=
  ⟨![26,5,232],introWeight (shapeMF 4),![14876,157532,723090,3407847],
   ![171110681757428,653738490669494,17119183417134],72516825522623622⟩

def after5:Account:=
  ⟨![17,3,232],introWeight (shapeMF 5),![15357,181074,843838,4381783],
   ![296336360229450,1130610841021626,23290311574944],79588756647268774⟩

def afterH:Account:=
  ⟨![0,0,0],introWeight mh.shape,![16318,197240,933512,5057831],
   ![401285875757676,1577763593461146,32796692826680],85180709487136402⟩

def reached (s:Selection F) (start:Finset Jet) (a:Account):Prop:=
  ∃ (D:Finset Jet) (R:Pool),State s start a D R

private theorem begin_rows (s:Selection F) (hd:IntroFactors (s.P 0) D)
    (bound: ∀ j,factorMass D j ≤ degreeVector (shapeMF 0) j) :
    reached s D beginAt:=by
  refine ⟨D,∅,hd,bound,?_,?_,?_,?_⟩
  · intro J m
    exact False.elim (notMem_empty J m)
  · exact fun _ _ h => Or.inl h
  · intro k
    simp [beginAt,mass,weightedDegree]
  · simp [beginAt,priceOf,retired,kept,mass,dot,weightedDegree]

private theorem next_row (h:reached s start a) (hi:M.overhead.toNat ≤ 3062)
    (i:Fin 9) (b:Account) (v:Box) (α β:ℕ)
    (rates:Prices (box (shapeMF i) a.cap (fun _ => 0)) v α β)
    (step:Change a b (shapeMF i) (fun _ => 0) v)
    (shrink: ∀ j,min (a.cap j) (degreeVector (shapeMF i) j / (reserveMF i+1)) ≤ b.cap j) :
    reached s start b:=by
  obtain ⟨D,R,hR⟩:=h
  obtain ⟨T,S,cut,bound⟩:=cut_free s i hR.factors
  have next (j:Fin 3):factorMass T j ≤ b.cap j:=
    (le_min ((P1_7_4_1.factorMass_mono cut.sub j).trans (hR.cap j))
      (bound j)).trans (shrink j)
  exact ⟨T,R ∪ S,propagate hR hi cut next rates step⟩

private theorem visit1 (h:reached s start beginAt) (hi:M.overhead.toNat ≤ 3062) :
    reached s start after1:=
  next_row h hi 1 after1 ![2465777604654,168624616000,45322677272,204264444]
    237688220 1559266 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem visit2 (h:reached s start after1) (hi:M.overhead.toNat ≤ 3062) :
    reached s start after2:=
  next_row h hi 2 after2 ![1605730533498,109010237386,29330215636,327911545]
    154784126 2503137 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem visit3 (h:reached s start after2) (hi:M.overhead.toNat ≤ 3062) :
    reached s start after3:=
  next_row h hi 3 after3 ![1224403788426,89764957043,22025440941,437509813]
    118026198 3339765 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem visit4 (h:reached s start after3) (hi:M.overhead.toNat ≤ 3062) :
    reached s start after4:=
  next_row h hi 4 after4 ![1125135729354,88565242555,19973950878,478758962]
    108457270 3654644 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem visit5 (h:reached s start after4) (hi:M.overhead.toNat ≤ 3062) :
    reached s start after5:=
  next_row h hi 5 after5 ![1163555962842,94797716308,23852240228,461810051]
    112160782 3525263 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem visitH (h:reached s start after5) (hi:M.overhead.toNat ≤ 3062) :
    ∃ R:Pool,State s start afterH ∅ R:=by
  obtain ⟨D,R,hR⟩:=h
  obtain ⟨S,cut⟩:=cut_helper s hR.factors hR.cap
  have last (j:Fin 3):factorMass ∅ j ≤ afterH.cap j:=by simp [factorMass]
  exact ⟨R ∪ S,propagate hR hi (v:= ![1130343311370,101204286394,24408222669,476461746])
    (α:=108959254) (β:=3637108) cut last (by decide +kernel) (by decide +kernel)⟩

/-- The unfiltered union of the six groups covers every original factor
hit. The two bounds hold for this same union. -/
theorem raw_sections (s:Selection F) (hi:M.overhead.toNat ≤ 3062)
    (hd:IntroFactors (s.P 0) D) (bound: ∀ j,factorMass D j ≤ degreeVector (shapeMF 0) j) :
    ∃ R:Pool,SectionGeometry R ∧ Fits R ![16318,197240,933512,5057831] ∧
      priceOf s R ≤ 85180709487136402 ∧
      ∀ x ∈ off F s.early,root F D x → ∃ J ∈ R,OnJet J (M.label x) (F.scalar x):=by
  have h1:=visit1 (begin_rows s hd bound) hi
  have h2:=visit2 h1 hi
  have h3:=visit3 h2 hi
  have h4:=visit4 h3 hi
  have h5:=visit5 h4 hi
  obtain ⟨R,hR⟩:=visitH h5 hi
  refine ⟨R,hR.geom,fun k => (Nat.le_add_right _ _).trans (hR.bounds k),
    (Nat.le_add_right _ _).trans hR.cost,?_⟩
  intro x hx hit
  rcases hR.cover x hx hit with ⟨f,m,_⟩ | onJ
  · exact False.elim (notMem_empty f m)
  · exact onJ


/-! ### The first successful pair and support on unpaid marks -/

private theorem pair01 :
    PairCheck (shapeMF 1) mh.shape 2 6 3 1 5 ![0,0,2,2] initial.cap:=by
  decide +kernel

def activePool (s:Selection F) (R:Pool) (paid:Finset K):Pool:=
  (kept s R).filter fun J => ∃ x ∈ off F s.early,x ∉ paid ∧ OnJet J (M.label x) (F.scalar x)

/-- Retain only ideals witnessed on the unpaid part of the original
domain. Requiring incidence after the payment does not lose any unpaid mark. -/
theorem initial_pool (s:Selection F) (hi:M.overhead.toNat ≤ 3062) :
    ∃ (R A:Pool) (paid:Finset K),
      SectionGeometry R ∧ Fits R ![16318,197240,933512,5057831] ∧
      A = activePool s R paid ∧ A ⊆ R ∧ cleanAt s A ∧
      Covered F (off F s.early) paid A ∧
      paid.card + dot initial.old (mass A) ≤ 85187648116797724 ∧ Chain s initial A:=by
  obtain ⟨D,fixed,hd,bound,fee,first,clean⟩:=first_forms s hi
  obtain ⟨R,geom,gross,cost,cover⟩:=raw_sections s hi hd bound
  let paid:=fixed ∪ retired s R
  let A:=activePool s R paid
  have sub:A ⊆ kept s R:=filter_subset _ _
  have inR:A ⊆ R:=sub.trans (filter_subset _ _)
  have ready: ∀ J ∈ A,passes s J:=fun _ m => (mem_filter.mp (sub m)).2
  have allClean:cleanAt s A:=by
    apply clean A
    intro J m
    obtain ⟨x,hx,out,onJ⟩:= (mem_filter.mp m).2
    exact ⟨x,off_sub F s.early hx,fun p => out (mem_union_left _ p),onJ⟩
  have cov:Covered F (off F s.early) paid A:=by
    intro x hx
    by_cases p:x ∈ paid
    · exact Or.inl p
    have notFixed:x ∉ fixed:=fun m => p (mem_union_left _ m)
    obtain ⟨J,m,onJ⟩:=cover x hx ((first x hx).resolve_left notFixed)
    have ok:J ∈ kept s R:=by
      by_contra out
      have z:x ∈ retired s R:=mem_biUnion.mpr
        ⟨J,mem_sdiff.mpr ⟨m,out⟩,mem_filter.mpr ⟨hx,onJ⟩⟩
      exact p (mem_union_right _ z)
    exact Or.inr ⟨J,mem_filter.mpr ⟨ok,x,hx,p,onJ⟩,onJ⟩
  have budget:paid.card + dot initial.old (mass A) ≤ 85187648116797724:=by
    have saved:dot initial.old (mass A) ≤ dot initial.old (mass (kept s R)):=
      sum_le_sum fun k _ => Nat.mul_le_mul_left _ (mass_mono sub k)
    calc
      _ ≤ fixed.card + (retired s R).card + dot initial.old (mass (kept s R)):=
        Nat.add_le_add (card_union_le _ _) saved
      _ = fixed.card + priceOf s R:=Nat.add_assoc _ _ _
      _ ≤ _:=(Nat.add_le_add fee cost).trans (by decide)
  have live: ∀ J ∈ A,Genuine J:=fun J m => (ready J m).1
  have pass: ∀ J ∈ A,PairTest (s.P 1) s.H 2 6 J:=fun J m => (ready J m).2
  have fit:Fits A initial.cap:=paired_fit (s.pn 1) s.hn (s.pc 1) s.hc (s.no_early 1)
    live (allClean.1 1) allClean.2.1 pass pair01
  refine ⟨R,A,paid,geom,gross,rfl,inR,allClean,cov,budget,?_⟩
  exact ⟨⟨live,fit,paid,cov,budget.trans (by decide)⟩,
    fun i _ => allClean.1 i,allClean.2.1,allClean.2.2.1,allClean.2.2.2,
    fun J m => (pass J m).2.1⟩

theorem introduction (F:P1.FamilyAt 179506 M Γ) (hi:M.overhead.toNat ≤ 3062) :
    Join04.Introduction F:=by
  intro s
  obtain ⟨_,A,_,_,_,_,_,_,_,_,chain⟩:=initial_pool s hi
  exact ⟨A,chain⟩


end
end Koala6980.Crit04
