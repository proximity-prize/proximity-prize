import ProximityPrize.SubmissionLower.Focus27Big
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxSynthPendingDepth 24
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Rise09
noncomputable section
open Finset Polynomial
open scoped Polynomial Classical BigOperators
open K1 (K I p)
open K1_14 (Shape L Jet FX Seeds Equation atX graphEval jetAt liftPoly)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2 (mass Fits dot)
open K1_14_3 (SeedClosure SeedField Surface Parent ProjectedProduct)
open Research6966 Research6969
open Pade.Native (Sep sheets)
open Part31 (hits degreeCap terminal)
variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 33949 u del}
  {Γ T:Finset K}
open K1_14_2_2_2_1 (seedDegree seedDegree_le)
open Koala6978.NativeAffineShave (tightAffineFee price_floor_tight)
open K1 (node)
open Part31 (nodes Box Ideals Genuine incident MarkContact cutPrice PairTest losses)
open K1_14_2 (Ambient OnJet toJet eval_toJet ODE fixedAt)
open K1_14_2_2 (Active RowCaps FixedPart ODECaps fixedOn sectionDegree weight sum_dot fits_mono)
open K1_14_2_2_4 (pairCap)
open Lower6960.DifferentialContact (Native)
open Lower6960.HelperPrefix (dual_order_of_tests exceptional_history timesShape)
open Lower6960.PrefixRows (power_caps)
open K1_14_2_2_2_3 (jetEquiv jetEquiv_apply)
open K1_14_3 (NoMovingCommon)

open P1_7 (Bank debit)
open P3_7_1 (BankOK)
open K1_14 (triangle)
open K1_14_1 (evaluated evaluated_shape)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree rowCaps_iff)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Source (fullVolume Surplus layerLoss avoidLoss)
open Lower6960.PrefixRows (Common Prepared)

/- Finite accounting. The four products are expanded before evaluating
closed inequalities. -/
def val4 (v c:Box):=v 0*c 0 + v 1*c 1 + v 2*c 2 + v 3*c 3

theorem dot4 (v c:Box):dot v c = val4 v c:=by
  simp only [dot,Fin.sum_univ_four,val4,Nat.add_assoc]

theorem monotone_dot {a b x y:Box} (ab: ∀ i,a i ≤ b i) (xy: ∀ i,x i ≤ y i) :
    dot a x ≤ dot b y:=sum_le_sum fun i _ => Nat.mul_le_mul (ab i) (xy i)

def ceilingTest (a d:ℕ):Prop:=
  ∀ g:Fin 81,((p+1-g.val*a)*Part31.rateNum g.val + (p+1)*hits-1) /
    ((p+1)*hits) ≤ d

theorem beta_bound {a d:ℕ} (test:ceilingTest a d):Part31.beta a ≤ d:=by
  unfold Part31.beta
  apply Finset.sup_le
  intro g hg
  exact test ⟨g,mem_range.mp hg⟩

def priceAt (s:Shape) (a d:ℕ):Box:=
  fun k => (a+1)*weight s 0 k + d*weight s 1 k + weight s 2 k

theorem price_bound {s:Shape} {a d:ℕ} {v:Box}
    (hd:Part31.beta a ≤ d) (hv: ∀ k,priceAt s a d k ≤ v k) :
    ∀ k,cutPrice s a k ≤ v k:=fun k =>
  (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _) _).trans (hv k)

def Covered (F:P1.FamilyAt 179633 M Γ) (paid:Finset K) (A:Ideals):Prop:=
  ∀ γ ∈ Γ,γ ∈ paid ∨ ∃ J ∈ A,OnJet J (M.label γ) (F.scalar γ)

def Receipt (F:P1.FamilyAt 179633 M Γ) (amount:ℕ):Prop:=
  ∃ (G:Part31.Group) (paid:Finset K),G.cap 1 ≤ 3540 ∧
    paid.card + dot G.prior (mass G.live) + G.extra ≤ amount ∧ Covered F paid G.live

variable {F:P1.FamilyAt 179633 M Γ}

theorem next_cover {paid:Finset K} {A B:Ideals} (cov:Covered F paid A) :
    Covered F (paid ∪ losses F A B) B:=by
  intro γ m
  rcases cov γ m with h | ⟨J,hJ,onJ⟩
  · exact Or.inl (mem_union_left _ h)
  by_cases keep:J ∈ B
  · exact Or.inr ⟨J,keep,onJ⟩
  exact Or.inl (mem_union_right _ (mem_biUnion.mpr
    ⟨J,mem_sdiff.mpr ⟨hJ,keep⟩,mem_filter.mpr ⟨m,onJ⟩⟩))

theorem close_group {A:Ideals} {cap w v:Box} {old:Finset K} {fee budget a:ℕ}
    (geo: ∀ J ∈ A,Genuine J) (fit:Fits A cap) (cov:Covered F old A)
    (paid:old.card + dot w (mass A) ≤ fee) (hcap:cap 1 ≤ 3540)
    (alpha:max 100000000 (val4 (weight terminal 0) cap) = a) (hp:a < p)
    (hv: ∀ k,cutPrice terminal a k ≤ v k)
    (amount:fee + val4 (Part31.increase w v) cap ≤ budget):Receipt F budget:=by
  rw [← dot4] at alpha
  have small:dot (weight terminal 0) cap < p:=
    ((le_max_right _ _).trans_eq alpha).trans_lt hp
  let R:Part31.Group:= ⟨A,cap,w,geo,fit,small⟩
  refine ⟨R,old,hcap,?_,cov⟩
  rw [← dot4] at amount
  change old.card + dot w (mass A) +
    dot (Part31.increase w (cutPrice terminal (max 100000000 (dot (weight terminal 0) cap)))) cap ≤ budget
  apply le_trans _ amount
  refine Nat.add_le_add paid (monotone_dot ?_ (fun _ => le_rfl))
  intro k
  change max (w k) (cutPrice terminal (max 100000000 (dot (weight terminal 0) cap)) k) - w k ≤
    max (w k) (v k) - w k
  rw [alpha]
  exact Nat.sub_le_sub_right (max_le_max le_rfl (hv k)) _

theorem all_paid (F:P1.FamilyAt 179633 M Γ) {amount:ℕ}
    (h:Γ.card ≤ amount):Receipt F amount:=by
  let z:Box:=fun _ => 0
  let G:Part31.Group:= ⟨∅,z,z,by simp,by intro k; simp [mass,z],
    by rw [dot4]; unfold z; decide⟩
  refine ⟨G,Γ,by change (0:ℕ) ≤ 3540; decide,?_,fun _ m => Or.inl m⟩
  change Γ.card + dot z (mass ∅) + dot (Part31.increase z G.price) z ≤ amount
  simpa only [dot4,val4,z,zero_mul,mul_zero,Nat.add_zero] using h

theorem eval_zero {P:Jet} {r:ℕ} (contact:MarkContact F P (r+1))
    (γ:K) (m:γ ∈ Γ):jetAt P (M.label γ) (F.scalar γ) = 0:=by
  rw [← eval_toJet]
  exact RingHom.mem_ker.mp (contact γ m [] (Nat.succ_pos _))

/-- The paid set is a set of original labels. The account also records
the surviving part of each coordinate, at the old prices. -/
def History (F:P1.FamilyAt 179633 M Γ) (G:Jet) (cap w:Box) (fee:ℕ):Prop:=
  ∃ (A:Ideals) (paid:Finset K),(∀ J ∈ A,Genuine J ∧ toJet G ∈ J) ∧
    Fits A cap ∧ Covered F paid A ∧ paid.card + dot w (mass A) ≤ fee

theorem first_cut {G Q:Jet} {s t:Shape}
    {w cap:Box} {fee:ℕ} (irr:Irreducible G) (avoid: ¬ G ∣ Q)
    (cg:RowCaps G s) (cq:RowCaps Q t) (js:s.J ≤ s.B) (jt:t.J ≤ t.B)
    (zeros: ∀ γ ∈ Γ,jetAt G (M.label γ) (F.scalar γ) = 0)
    (marks:MarkContact F Q 1)
    (small: ∀ k,pairCap s t k < p) (le: ∀ k,pairCap s t k ≤ cap k)
    (cost:Part31.FixedCosts F (pairCap s t) w)
    (paid:val4 w cap ≤ fee):History F G cap w fee:=by
  obtain ⟨A,old,both,_,fit,geo,charge,keep⟩:=Part31.proper_introduction
    (P1_7_4_1.irreducible_cut irr avoid) js jt cg cq small cost
  refine ⟨A,old,fun J m => ⟨geo J m,(both J m).2.2.1⟩,fun k => (fit k).trans (le k),
    fun γ m => keep γ m (zeros γ m) (eval_zero (r:=0) marks γ m),?_⟩
  rw [← dot4] at paid
  exact charge.trans ((monotone_dot (a:=w) (b:=w) (fun _ => le_rfl) le).trans paid)

theorem one_cut (hi:M.overhead.toNat ≤ 33599) {G Q:Jet} {s t:Shape}
    {w cap v cap' :Box} {fee δ a r:ℕ} (h:History F G cap w fee)
    (irr:Irreducible G) (avoid: ¬ G ∣ Q) (gs:RowCaps G s) (qt:RowCaps Q t)
    (js:s.J ≤ s.B) (jt:t.J ≤ t.B) (contact:MarkContact F Q (r+1))
    (small:r < p) (newcap: ∀ k,pairCap s t k / (r+1) ≤ cap' k)
    (ha:p+1 ≤ 81*a) (bound:val4 (weight t 0) cap ≤ a) (hp:a < p)
    (price: ∀ k,cutPrice t a k ≤ v k) (raise: ∀ k,w k ≤ v k)
    (add:val4 (Part31.increase w v) cap ≤ δ):History F G cap' v (fee+δ):=by
  obtain ⟨A,paid,onG,fit,cov,cost⟩:=h
  let B:=A.filter fun J => Native J (r+1) Q
  have sub:B ⊆ A:=filter_subset _ _
  have data (J:Ideal Ambient) (m:J ∈ B) :
      Genuine J ∧ toJet G ∈ J ∧ Native J (r+1) Q:=
    ⟨(onG J (sub m)).1,(onG J (sub m)).2,(mem_filter.mp m).2⟩
  refine ⟨B,paid ∪ losses F A B,fun J m => onG J (sub m),?_,next_cover cov,?_⟩
  · have prime:Irreducible (toJet G):=by
      rw [← jetEquiv_apply]
      exact (MulEquiv.irreducible_iff jetEquiv).mpr irr
    have cop:IsRelPrime (toJet G) (toJet Q):=by
      apply prime.isRelPrime_iff_not_dvd.mpr
      rwa [← jetEquiv_apply,← jetEquiv_apply,map_dvd_iff]
    have ne:Q ≠ 0:=fun e => avoid (by rw [e]; exact dvd_zero _)
    intro k
    apply le_trans _ (newcap k)
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr
    rw [Nat.mul_comm]
    apply exceptional_history G Q s t B (r+1) (Nat.succ_pos _) k irr.ne_zero ne
      cop js jt (power_caps irr.ne_zero gs _) qt
    intro J m
    obtain ⟨geo,gJ,ok⟩:=data J m
    exact ⟨geo.1,geo.2.1,gJ,dual_order_of_tests geo.1 geo.2.1 Q r small
      (fun path len => ok path (Nat.lt_succ_of_le len))⟩
  · rw [← dot4] at bound add
    have pay (J:Ideal Ambient) (m:J ∈ A \ B) :
        (incident F J).card ≤ dot v (sectionDegree J):=by
      obtain ⟨inA,lost⟩:=mem_sdiff.mp m
      have fail: ¬Native J (r+1) Q:=fun ok => lost (mem_filter.mpr ⟨inA,ok⟩)
      obtain ⟨R,rc,out,zero⟩:=Part31.derivative_loss qt contact fail
      have limit:dot (weight t 0) (sectionDegree J) ≤ a:=
        (monotone_dot (a:=weight t 0) (b:=weight t 0) (x:=sectionDegree J) (y:=cap) (fun _ => le_rfl)
          (fun k => (K1_14_2_2_2.length_le_mass inA k).trans (fit k))).trans bound
      exact (Part31.proper_cut_bound F hi jt (onG J inA).1.1 rc out zero ha
        limit (limit.trans_lt hp)).trans (monotone_dot price (fun _ => le_rfl))
    have loss: (losses F A B).card ≤ dot v (mass (A \ B)):=
      card_biUnion_le.trans ((sum_le_sum pay).trans_eq (sum_dot _ _))
    have step:=Part31.reprice sub fit w v
    have eq:Part31.carry w v = v:=funext fun k => max_eq_right (raise k)
    rw [eq] at step
    have card:=card_union_le paid (losses F A B)
    omega

section Rescue

def asChart (C:Part31.Chart F):Source.Chart F:=
  ⟨C.poles,C.crt,C.regular,C.residues⟩

def rescueShape (v:ℕ):Shape:= ⟨0,7,1,v⟩

theorem beta100000000:Part31.beta 100000000 ≤ 4882905:=
  beta_bound (by unfold ceilingTest; decide +kernel)

def capsmall0:Box:= ![1661,28617,197841,192724]
def pricesmall0:Box:= ![1,190718724000,2130706434,1]

theorem beta124272954:Part31.beta 124272954 ≤ 3882045:=
  beta_bound (by unfold ceilingTest; decide +kernel)

def capsmall1:Box:= ![554,9599,66363,64659]
def pricesmall1:Box:= ![4591637141340,238751155145,25724538633,803584289]

def capsmall2:Box:= ![269,4431,30618,29790]
def pricesmall2:Box:= ![8511600085116,601913343843,50300085619,2456103581]

theorem beta105235653:Part31.beta 105235653 ≤ 4622078:=
  beta_bound (by unfold ceilingTest; decide +kernel)

def capsmall3:Box:= ![245,3538,24398,23644]
def pricesmall3:Box:= ![18839497250388,1300277441138,127756262978,5611208399]

theorem beta120213064:Part31.beta 120213064 ≤ 4022175:=
  beta_bound (by unfold ceilingTest; decide +kernel)

def pricesmallend:Box:= ![48085226000000,1872857890740,127756262978,5611208399]

def capbig0:Box:= ![1661,27257,171683,1019898]
def pricebig0:Box:= ![1,165502412000,2130706434,1]

def capbig1:Box:= ![554,9124,57455,341793]
def pricebig1:Box:= ![2531800025318,200325389557,20700025525,1010762309]

def capbig2:Box:= ![269,4279,26840,157771]
def pricebig2:Box:= ![5843400058434,471627672633,50300058937,2456103581]

def capbig3:Box:= ![209,3479,21924,130787]
def pricebig3:Box:= ![15016300150163,1182531668008,121400151377,5927852377]

theorem beta104218892:Part31.beta 104218892 ≤ 4665659:=
  beta_bound (by unfold ceilingTest; decide +kernel)

def pricebigend:Box:= ![41687557200000,2095128289028,121400151377,5927852377]

def capC:Box:= ![6606,67618,307751,1397877]
def priceC:Box:= ![568500005685,321139248000,10700005792,522471328]

def capD:Box:= ![5556,65862,333132,1757826]

def capX:Box:= ![588,7028,91016,455793]
def priceX:Box:= ![1200400012004,128514392319,20200012206,986347711]

theorem beta118803364:Part31.beta 118803364 ≤ 4070832:=
  beta_bound (by unfold ceilingTest; decide +kernel)

def capY:Box:= ![235,3285,29712,191079]
def priceY:Box:= ![47521346000000,1889224989540,70331992080,2409935332]

theorem small_rescue (C:Part31.Chart F) (lo:2734 ≤ M.overhead.toNat)
    (hi:M.overhead.toNat ≤ 33599) {G:Jet} (irr:Irreducible G)
    (seeded:UsesSeed G) (ja:2 ≤ jetDegree G) (jb:jetDegree G ≤ 7)
    (slope:G.natDegree = 1) (sv:1 ≤ seedDegree G) (su:seedDegree G ≤ 7)
    (zeros: ∀ γ ∈ Γ,jetAt G (M.label γ) (F.scalar γ) = 0) :
    Receipt F 47000000000000000:=by
  have gs:RowCaps G (rescueShape 7):= (rowCaps_iff ..).mpr ⟨jb,slope.le,su⟩
  have hp:0 < M.overhead.toNat:=by omega
  obtain ⟨Q0,_,av0,caps0,contact0⟩:= (asChart C).avoiding_contact small0 small0_ok
    (A:=179633) (r:=0) (a:=2) (d:=1) (v:=1) le_rfl hp (by decide)
    (small0_width lo hi).1 (small0_width lo hi).2 (by decide) (by decide)
    (small0_margin2 lo hi) irr seeded ja slope.ge sv
  have history0:History F G capsmall0 pricesmall0 5879338816511379:=
    first_cut (F:=F) (s:=rescueShape 7) (t:=small0.shape)
      (w:=pricesmall0) (cap:=capsmall0) (fee:=5879338816511379)
      irr av0 gs caps0 (by decide) (by decide) zeros contact0
      (by decide +kernel) (by decide +kernel)
      (fixed_costs F hi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide)
  obtain ⟨Q1,_,av1,caps1,contact1⟩:= (asChart C).avoiding_contact small1 small1_ok
    (A:=179633) (r:=3) (a:=2) (d:=1) (v:=1) le_rfl hp (by decide)
    (small1_width lo hi).1 (small1_width lo hi).2 (by decide) (by decide)
    (small1_margin2 lo hi) irr seeded ja slope.ge sv
  have history1:=one_cut (s:=rescueShape 7) (t:=small1.shape)
    (cap' :=capsmall1) (v:=pricesmall1) (r:=3)
    (a:=124272954) (δ:=13823950708243415) hi history0 irr av1 gs caps1 (by decide)
    (by decide) contact1 (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide) (price_bound beta124272954 (by decide +kernel)) (by decide +kernel) (by decide)
  obtain ⟨Q2,_,av2,caps2,contact2⟩:= (asChart C).avoiding_contact small2 small2_ok
    (A:=179633) (r:=19) (a:=2) (d:=1) (v:=1) le_rfl hp (by decide)
    (small2_width lo hi).1 (small2_width lo hi).2 (by decide) (by decide)
    (small2_margin2 lo hi) irr seeded ja slope.ge sv
  have history2:=one_cut (s:=rescueShape 7) (t:=small2.shape)
    (cap' :=capsmall2) (v:=pricesmall2) (r:=19)
    (a:=100000000) (δ:=7395410589697352) hi history1 irr av2 gs caps2 (by decide)
    (by decide) contact2 (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide) (price_bound beta100000000 (by decide +kernel)) (by decide +kernel) (by decide)
  obtain ⟨Q3,_,av3,caps3,contact3⟩:= (asChart C).avoiding_contact small3 small3_ok
    (A:=179633) (r:=52) (a:=2) (d:=1) (v:=1) le_rfl hp (by decide)
    (small3_width lo hi).1 (small3_width lo hi).2 (by decide) (by decide)
    (small3_margin2 lo hi) irr seeded ja slope.ge sv
  have history3:=one_cut (s:=rescueShape 7) (t:=small3.shape)
    (cap' :=capsmall3) (v:=pricesmall3) (r:=52)
    (a:=105235653) (δ:=8338199463478395) hi history2 irr av3 gs caps3 (by decide)
    (by decide) contact3 (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide) (price_bound beta105235653 (by decide +kernel)) (by decide +kernel) (by decide)
  obtain ⟨A,paid,geo,fit,cover,charge⟩:=history3
  exact close_group (v:=pricesmallend) (a:=120213064) (fun J m => (geo J m).1)
    fit cover charge (by decide) (by decide) (by decide)
    (price_bound beta120213064 (by decide +kernel)) (by decide)

theorem big_rescue (C:Part31.Chart F) (lo:2734 ≤ M.overhead.toNat)
    (hi:M.overhead.toNat ≤ 33599) {G:Jet} (irr:Irreducible G)
    (seeded:UsesSeed G) (ja:2 ≤ jetDegree G) (jb:jetDegree G ≤ 7)
    (slope:G.natDegree = 1) (sv:8 ≤ seedDegree G) (su:seedDegree G ≤ 54)
    (zeros: ∀ γ ∈ Γ,jetAt G (M.label γ) (F.scalar γ) = 0) :
    Receipt F 47000000000000000:=by
  have gs:RowCaps G (rescueShape 54):= (rowCaps_iff ..).mpr ⟨jb,slope.le,su⟩
  have hp:0 < M.overhead.toNat:=by omega
  obtain ⟨Q0,_,av0,caps0,contact0⟩:= (asChart C).avoiding_contact big0 big0_ok
    (A:=179633) (r:=0) (a:=2) (d:=1) (v:=8) le_rfl hp (by decide)
    (big0_width lo hi).1 (big0_width lo hi).2 (by decide) (by decide)
    (big0_margin2 lo hi) irr seeded ja slope.ge sv
  have history0:History F G capbig0 pricebig0 4876905317613981:=
    first_cut (F:=F) (s:=rescueShape 54) (t:=big0.shape)
      (w:=pricebig0) (cap:=capbig0) (fee:=4876905317613981)
      irr av0 gs caps0 (by decide) (by decide) zeros contact0
      (by decide +kernel) (by decide +kernel)
      (fixed_costs F hi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide)
  obtain ⟨Q1,_,av1,caps1,contact1⟩:= (asChart C).avoiding_contact big1 big1_ok
    (A:=179633) (r:=3) (a:=2) (d:=1) (v:=8) le_rfl hp (by decide)
    (big1_width lo hi).1 (big1_width lo hi).2 (by decide) (by decide)
    (big1_margin2 lo hi) irr seeded ja slope.ge sv
  have history1:=one_cut (s:=rescueShape 54) (t:=big1.shape)
    (cap' :=capbig1) (v:=pricebig1) (r:=3)
    (a:=100000000) (δ:=9373400607227423) hi history0 irr av1 gs caps1 (by decide)
    (by decide) contact1 (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide) (price_bound beta100000000 (by decide +kernel)) (by decide +kernel) (by decide)
  obtain ⟨Q2,_,av2,caps2,contact2⟩:= (asChart C).avoiding_contact big2 big2_ok
    (A:=179633) (r:=19) (a:=2) (d:=1) (v:=8) le_rfl hp (by decide)
    (big2_width lo hi).1 (big2_width lo hi).2 (by decide) (by decide)
    (big2_margin2 lo hi) irr seeded ja slope.ge sv
  have history2:=one_cut (s:=rescueShape 54) (t:=big2.shape)
    (cap' :=capbig2) (v:=pricebig2) (r:=19)
    (a:=100000000) (δ:=6504665898198844) hi history1 irr av2 gs caps2 (by decide)
    (by decide) contact2 (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide) (price_bound beta100000000 (by decide +kernel)) (by decide +kernel) (by decide)
  obtain ⟨Q3,_,av3,caps3,contact3⟩:= (asChart C).avoiding_contact big3 big3_ok
    (A:=179633) (r:=61) (a:=2) (d:=1) (v:=8) le_rfl hp (by decide)
    (big3_width lo hi).1 (big3_width lo hi).2 (by decide) (by decide)
    (big3_margin2 lo hi) irr seeded ja slope.ge sv
  have history3:=one_cut (s:=rescueShape 54) (t:=big3.shape)
    (cap' :=capbig3) (v:=pricebig3) (r:=61)
    (a:=100000000) (δ:=7965536081268042) hi history2 irr av3 gs caps3 (by decide)
    (by decide) contact3 (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide) (price_bound beta100000000 (by decide +kernel)) (by decide +kernel) (by decide)
  obtain ⟨A,paid,geo,fit,cover,charge⟩:=history3
  exact close_group (v:=pricebigend) (a:=104218892) (fun J m => (geo J m).1)
    fit cover charge (by decide) (by decide) (by decide)
    (price_bound beta104218892 (by decide +kernel)) (by decide)

theorem affine_rescue (F:P1.FamilyAt 179633 M Γ) (hi:M.overhead.toNat ≤ 33599)
    {G:Jet} (irr:Irreducible G) (slope:G.natDegree = 1) (affine:jetDegree G = 1)
    (width:seedDegree G ≤ 54) (roots: ∀ γ ∈ Γ,jetAt G (M.label γ) (F.scalar γ) = 0) :
    Receipt F 47000000000000000:=by
  let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let:UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let:UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  obtain ⟨graph,N,gp,eq,deg⟩:=HelperGraph.of_prime irr.prime slope
  let ev (γ:K):=eval₂RingHom (eval₂RingHom (graphEval (M.label γ)) (atX (F.scalar γ)))
    (atX (F.scalar γ).derivative)
  let q (γ:K):Surface:= ⟨RingHom.ker (ev γ),RingHom.ker_isPrime _⟩
  have own:NativeAffineRows.Owned F Γ (Γ.image q) N:=by
    intro z hz
    refine ⟨q z,mem_image.mpr ⟨z,hz,rfl⟩,?_,fun _ h => h⟩
    rw [eq]
    exact roots z hz
  have width' :seedDegree N.poly ≤ 54:=by rw [eq]; exact width
  exact all_paid F ((affine_count F (fun _ h => h) hi gp (deg.trans affine)
    width' (by decide) own).trans (by decide))

def helperSpace (C:Part31.Chart F):=
  evaluated C.crt (Part31.word M) helper.shape (entry helper M.overhead.toNat 10 - 1)

theorem rescue (C:Part31.Chart F) (lo:2734 ≤ M.overhead.toNat)
    (hi:M.overhead.toNat ≤ 33599) {G:Jet}
    (kind:G = 1 ∨ Common (helperSpace C) G)
    (zeros: ∀ γ ∈ Γ,jetAt G (M.label γ) (F.scalar γ) = 0) :
    Receipt F 47000000000000000:=by
  rcases kind with unit | ⟨irr,slope,seeded,shared⟩
  · have emp:Γ = ∅ :=by
      apply eq_empty_iff_forall_notMem.mpr
      intro γ m
      have h:=zeros γ m
      rw [unit] at h
      simpa [jetAt] using h
    apply all_paid
    rw [emp,card_empty]
    exact Nat.zero_le _
  have test {a d v:ℕ} (hd:0 < d)
      (margin:Surplus helper M.overhead.toNat (entry helper M.overhead.toNat 10) a d v)
      (ja:a ≤ jetDegree G) (sd:d ≤ G.natDegree) (sv:v ≤ seedDegree G):False:=by
    obtain ⟨Q,mem,avoid⟩:=Source.avoiding_row C.crt (Part31.word M) helper helper_ok
      (cutN:=entry helper M.overhead.toNat 10) (by omega) (by decide)
      (helper_width lo hi).1 (helper_width lo hi).2 (by decide) hd margin irr seeded ja sd sv
    exact avoid (shared Q mem)
  have low:G.natDegree ≤ jetDegree G:=by
    have live: (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0:=by
      rw [Polynomial.coeff_natDegree,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr irr.ne_zero)
    have bound:= (K1_14_2_2_2_1.jetDegree_le G _).mp le_rfl _ _ live
    omega
  have sv:1 ≤ seedDegree G:=by
    obtain ⟨j,i,pos⟩:=seeded
    exact pos.trans_le ((seedDegree_le G _).mp le_rfl j i)
  have one:G.natDegree = 1:=by
    by_contra ne
    exact test (by decide:0 < 2) (helper_margin2 lo hi) (by omega) (by omega) sv
  have jb:jetDegree G ≤ 7:=by
    by_contra! big
    exact test (by decide:0 < 1) (helper_margin8 lo hi) big slope sv
  have su:seedDegree G ≤ 54:=by
    by_contra! big
    exact test (by decide:0 < 1) (helper_margin1 lo hi) (by omega) slope big
  by_cases affine:jetDegree G = 1
  · exact affine_rescue F hi irr one affine su zeros
  by_cases small:seedDegree G ≤ 7
  · exact small_rescue C lo hi irr seeded (by omega) jb one sv small zeros
  · exact big_rescue C lo hi irr seeded (by omega) jb one (by omega) su zeros

end Rescue

section Main

open K1_14 (seedHasse)
open K1_14_2_2_2 (ordinaryBudget length_le_mass)
open P1_7_4 (introWeight degreeVector cornerBound pairedCap)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono
  factorTariff weightedDegree weighted_factors ordinary_charge residual_tariff collect
  proper_cover own_J_le_B own_caps retained_mass initial_factors strip irreducible_cut terminal_piece)

structure MainRows (F:P1.FamilyAt 179633 M Γ) where
  P:Jet
  E:Jet
  Lr:Jet
  Q:Jet
  np:P ≠ 0
  ne:E ≠ 0
  nl:Lr ≠ 0
  nq:Q ≠ 0
  cp:RowCaps P start.shape
  ce:RowCaps E early.shape
  cl:RowCaps Lr late.shape
  cq:RowCaps Q helper.shape
  mp:MarkContact F P 1
  me:MarkContact F E 5
  ml:MarkContact F Lr 77
  mq:MarkContact F Q 11
  noP:NoMovingCommon P Q
  noE:NoMovingCommon E Q
  noL:NoMovingCommon Lr Q

def fixedMarks (F:P1.FamilyAt 179633 M Γ) (f:ODE):=
  Γ.filter fun γ => fixedAt f (F.scalar γ) = 0

def fixedFee (s:Shape):=964000 * s.B * s.J + (p+1)*s.B

theorem fixed_paid (F:P1.FamilyAt 179633 M Γ) (hi:M.overhead.toNat ≤ 33599)
    {P:Jet} {s:Shape} (A:FixedPart P s) (large:2 ≤ s.B) (small:s.B ≤ 400000) :
    (fixedMarks F A.equation).card ≤ fixedFee s:=
  ode_price F hi large small le_rfl _ A.equation_caps

theorem content_paid (F:P1.FamilyAt 179633 M Γ) {a:Seeds} (nz:a ≠ 0)
    (h:a.totalDegree ≤ 949) :
    (Γ.filter fun γ => graphEval (M.label γ) a = 0).card ≤ (p+1)*949:=by
  let C:K1_14_3.SeedCover:= ⟨a,nz,∅⟩
  have bound:=K1_14_3.seed_count
    (T:=Γ.filter fun γ => graphEval (M.label γ) a = 0) (Source.label_injective M).injOn C
    (h.trans_lt (by decide)) (fun _ m => Or.inl (mem_filter.mp m).2)
  exact (by simpa only [C,card_empty,Nat.add_zero] using bound :
    (Γ.filter (fun γ => graphEval (M.label γ) a = 0)).card ≤ (p+1)*a.totalDegree)
    |>.trans (Nat.mul_le_mul_left _ h)

def tariff (s:Shape) (cap:Fin 3 → ℕ) (k:Fin 4):ℕ:=
  introWeight s k 0 * cap 0 + introWeight s k 1 * cap 1 + introWeight s k 2 * cap 2

theorem tariff_bound (s:Shape) {D:Finset Jet} (c:Fin 3 → ℕ)
    (fit: ∀ j,factorMass D j ≤ c j) (k:Fin 4) :
    (∑ f ∈ D,factorTariff s k f) ≤ tariff s c k:=by
  change (∑ f ∈ D,∑ j,introWeight s k j * factorDegree f j) ≤ _
  rw [← weighted_factors,weightedDegree]
  calc
    _ ≤ ∑ j,introWeight s k j * c j:=sum_le_sum fun j _ => Nat.mul_le_mul_left _ (fit j)
    _ = _:=by simp only [Fin.sum_univ_three,tariff,Nat.add_assoc]

def residualCap (j:Fin 3):=degreeVector early.shape j / 5

/-- A first cut at the early row and a second cut at the helper. We
do not transfer unused credit between the two factor sets. -/
theorem intro_sections (R:MainRows F) (hi:M.overhead.toNat ≤ 33599) :
    ∃ (A B:Ideals) (old:Finset K),SectionGeometry A ∧ SectionGeometry B ∧
      Fits A capC ∧ Fits B capD ∧ old.card ≤ fixedFee start.shape + (p+1)*949 ∧
      Covered F old (A ∪ B):=by
  obtain ⟨part⟩:=K1_14_2_2_1.proof _ _ R.np R.cp
  obtain ⟨red⟩:=strip R.np R.cp part
  obtain ⟨D,hD,md,cover⟩:=initial_factors red
  let retainedFactor:Jet → Prop:=fun f => ∀ (j:Fin 2) (a:ℕ),a ≤ 4 → f ∣ seedHasse j a R.E
  let T:=D.filter retainedFactor
  have sub:T ⊆ D:=filter_subset _ _
  have mt (j:Fin 3):factorMass T j ≤ residualCap j:=
    retained_mass (hD.mono sub) R.ne R.ce (by decide) 4 (fun _ hf => (mem_filter.mp hf).2) j
  obtain ⟨A,ga,fa,ca⟩:=collect (D \ T) (fun f k => factorTariff early.shape k f)
    (fun f z S => jetAt f z S = 0 ∧ ∀ j a,a ≤ 4 → jetAt (seedHasse j a R.E) z S = 0) (by
      intro f hf
      obtain ⟨hd,nt⟩:=mem_sdiff.mp hf
      have hn: ¬ ∀ j a,a ≤ 4 → f ∣ seedHasse j a R.E:=
        fun all => nt (mem_filter.mpr ⟨hd,all⟩)
      push Not at hn
      obtain ⟨j,a,ha,hcut⟩:=hn
      have irr:= (hD.factors f hd).1
      have jb:early.shape.J ≤ early.shape.B:=by decide
      obtain ⟨S,geom,fit,cov⟩:=proper_cover (irreducible_cut irr hcut)
        (own_J_le_B irr.ne_zero) jb (own_caps f) (P1_7_4_1_2.proof early.shape R.E R.ce j a)
      exact ⟨S,geom,fun k => (fit k).trans_eq (residual_tariff f early.shape jb k),
        fun z g hr => cov z g hr.1 (hr.2 j a ha)⟩)
  obtain ⟨B,gb,fb,cb⟩:=collect T
    (fun f k => factorTariff helper.shape k f + ordinaryBudget (factorDegree f 2) (factorDegree f 0) k)
    (fun f z S => jetAt f z S = 0 ∧ jetAt R.Q z S = 0)
    (terminal_piece (hD.mono sub) R.noP R.cq (by decide) (by decide) R.nq)
  let old:=fixedMarks F part.equation ∪ Γ.filter fun γ => graphEval (M.label γ) red.content = 0
  refine ⟨A,B,old,ga,gb,?_,?_,?_,?_⟩
  · intro k
    have arith: ∀ i,tariff early.shape (degreeVector start.shape) i ≤ capC i:=by decide +kernel
    exact (fa k).trans ((tariff_bound early.shape (D:=D \ T) _
      (fun j => (factorMass_mono sdiff_subset j).trans (md j)) k).trans (arith k))
  · intro k
    have arith: ∀ i,tariff helper.shape residualCap i +
        ordinaryBudget (residualCap 2) (residualCap 0) i ≤ capD i:=by decide +kernel
    apply (fb k).trans
    change (∑ d ∈ T,(factorTariff helper.shape k d + ordinaryBudget (factorDegree d 2) (factorDegree d 0) k)) ≤ capD k
    rw [sum_add_distrib]
    exact (Nat.add_le_add (tariff_bound helper.shape residualCap mt k)
      (ordinary_charge T residualCap mt k)).trans (arith k)
  · exact (card_union_le _ _).trans (Nat.add_le_add (fixed_paid F hi part (by decide) (by decide))
      (content_paid F red.content_ne red.content_le))
  · intro γ m
    rcases red.covers _ _ (eval_zero (r:=0) R.mp γ m) with content | fixed | row
    · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨m,content⟩))
    · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨m,fixed⟩))
    obtain ⟨f,hf,zero⟩:=cover _ _ row
    right
    by_cases retained:f ∈ T
    · obtain ⟨J,mem,onJ⟩:=cb f retained _ _ ⟨zero,eval_zero (r:=10) R.mq γ m⟩
      exact ⟨J,mem_union_right _ mem,onJ⟩
    · have hs (j:Fin 2) (a:ℕ) (ha:a ≤ 4) :
          jetAt (seedHasse j a R.E) (M.label γ) (F.scalar γ) = 0:=
        Lower6960.MainPrefixSource.hasse_at_mark (r:=4) (R.me γ m) j a ha
          (ha.trans_lt (by decide))
      obtain ⟨J,mem,onJ⟩:=ca f (mem_sdiff.mpr ⟨hf,retained⟩) _ _ ⟨zero,hs⟩
      exact ⟨J,mem_union_left _ mem,onJ⟩


def accepted (R:MainRows F) (J:Ideal Ambient):=
  Genuine J ∧ PairTest R.E R.Q 5 11 J

theorem early_loss (R:MainRows F) (hi:M.overhead.toNat ≤ 33599) {A:Ideals}
    {cap:Box} (geom:SectionGeometry A) (fit:Fits A cap)
    (small: ∀ k,cap k < p) (bound:val4 (weight helper.shape 0) cap ≤ 100000000)
    (cost:Part31.FixedCosts F cap priceC) :
    (losses F A (A.filter (accepted R))).card ≤ val4 priceC cap:=by
  have ce:RowCaps R.E helper.shape:=by
    obtain ⟨a,b,c⟩:= (rowCaps_iff ..).mp R.ce
    exact (rowCaps_iff ..).mpr ⟨a.trans (by decide),b.trans (by decide),c.trans (by decide)⟩
  have price: ∀ k,cutPrice helper.shape 100000000 k ≤ priceC k:=
    price_bound beta100000000 (by decide +kernel)
  rw [← dot4] at bound ⊢
  have pay (J:Ideal Ambient) (m:J ∈ A \ A.filter (accepted R)) :
      (incident F J).card ≤ dot priceC (sectionDegree J):=by
    obtain ⟨inA,out⟩:=mem_sdiff.mp m
    by_cases real:Genuine J
    · have fail:J ∈ A \ A.filter (PairTest R.E R.Q 5 11):=
        mem_sdiff.mpr ⟨inA,fun ok => out (mem_filter.mpr ⟨inA,real,(mem_filter.mp ok).2⟩)⟩
      obtain ⟨P,caps,proper,zero⟩:=Part31.pair_failure (A:=A) (s:=helper.shape)
        R.me R.mq ce R.ne (by decide)
        (Or.inl R.cq) J fail
      have le:dot (weight helper.shape 0) (sectionDegree J) ≤ 100000000:=
        (monotone_dot (a:=weight helper.shape 0) (b:=weight helper.shape 0)
          (x:=sectionDegree J) (y:=cap) (fun _ => le_rfl)
          (fun k => (length_le_mass inA k).trans (fit k))).trans bound
      exact (Part31.proper_cut_bound F hi (s:=helper.shape) (by decide) real.1 caps proper zero
        (a:=100000000) (by decide) le (le.trans_lt (by decide))).trans
        (monotone_dot price (fun _ => le_rfl))
    · exact Part31.fixed_exit cost geom fit small inA real
  calc
    _ ≤ ∑ J ∈ A \ A.filter (accepted R),dot priceC (sectionDegree J):=
      card_biUnion_le.trans (sum_le_sum pay)
    _ = dot priceC (mass (A \ A.filter (accepted R))):=sum_dot _ _
    _ ≤ _:=monotone_dot (fun _ => le_rfl) (fits_mono sdiff_subset fit)

theorem trim (R:MainRows F) (hi:M.overhead.toNat ≤ 33599) :
    ∃ (A:Ideals) (paid:Finset K),(∀ J ∈ A,accepted R J) ∧ Covered F paid A ∧
      paid.card ≤ fixedFee start.shape + (p+1)*949 + (val4 priceC capC + val4 priceC capD):=by
  obtain ⟨A,B,old,ga,gb,fa,fb,charge,cov⟩:=intro_sections R hi
  have xa:=early_loss R hi ga fa (by decide +kernel) (by decide)
    (fixed_costs F hi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have xb:=early_loss R hi gb fb (by decide +kernel) (by decide)
    (fixed_costs F hi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  let live:= (A ∪ B).filter (accepted R)
  let paidX:=losses F A (A.filter (accepted R))
  let paidY:=losses F B (B.filter (accepted R))
  refine ⟨live,old ∪ (paidX ∪ paidY),fun _ h => (mem_filter.mp h).2,?_,
    (card_union_le _ _).trans (Nat.add_le_add charge
      ((card_union_le _ _).trans (Nat.add_le_add xa xb)))⟩
  intro γ m
  rcases cov γ m with paid | ⟨J,hJ,onJ⟩
  · exact Or.inl (mem_union_left _ paid)
  by_cases ok:accepted R J
  · exact Or.inr ⟨J,mem_filter.mpr ⟨hJ,ok⟩,onJ⟩
  left
  apply mem_union_right
  have lose (S:Ideals) (mem:J ∈ S):γ ∈ losses F S (S.filter (accepted R)):=
    mem_biUnion.mpr ⟨J,mem_sdiff.mpr ⟨mem,fun h => ok (mem_filter.mp h).2⟩,
      mem_filter.mpr ⟨m,onJ⟩⟩
  rcases mem_union.mp hJ with ha | hb
  · exact mem_union_left _ (lose A ha)
  · exact mem_union_right _ (lose B hb)

private theorem fold_bound (f:ℕ → ℚ) (L:List ℕ) (init:ℚ) :
    L.foldl (fun a j => min a (f j)) init ≤ init ∧
    ∀ j ∈ L,L.foldl (fun a j => min a (f j)) init ≤ f j:=by
  induction L generalizing init with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons j l ih =>
    obtain ⟨head,tail⟩:=ih (min init (f j))
    refine ⟨head.trans (min_le_left _ _),?_⟩
    intro i m
    rcases List.mem_cons.mp m with eq | mem
    · subst i
      exact head.trans (min_le_right _ _)
    · exact tail i mem

theorem corners {s t:Shape} {r:ℕ} {A:Ideals} {c:Box}
    (massBound: ∀ i,P1_7_4.massQ A i ≤ pairedCap s t r true i) (j:Box)
    (index: ∀ i,j i < r+1)
    (tariffs: ∀ i,cornerBound s t (j i + 1) (r+1) true i < ((c i + 1:ℕ):ℚ)) :
    Fits A c:=by
  intro i
  have upper:pairedCap s t r true i ≤ cornerBound s t (j i + 1) (r+1) true i:=
    (fold_bound (fun k => cornerBound s t (k+1) (r+1) true i)
      (List.range (r+1)) (cornerBound s t 1 (r+1) true i)).2 _ (List.mem_range.mpr (index i))
  have h: (mass A i:ℚ) < ((c i + 1:ℕ):ℚ):=
    (massBound i).trans_lt (upper.trans_lt (tariffs i))
  have h' :mass A i < c i + 1:=by exact_mod_cast h
  exact Nat.le_of_lt_succ h'

/- Use the integer pair representing the maximum of the eight corners.
Its denominator is positive because the chosen index is in 1..m. -/
private theorem square_corner (s t:Shape) (r m:ℕ) (i:Fin 4) (c:ℕ)
    (hr:0 < r) (hm:r ≤ m)
    (h: (ZGen.Hist.cornerF s t r m true i).1 <
      (c+1) * (ZGen.Hist.cornerF s t r m true i).2) :
    cornerBound s t r m true i < ((c+1:ℕ):ℚ):=by
  obtain ⟨eq,pos⟩:=ZGen.Hist.corner_eq s t r m true i hr hm
  have hp: (0:ℚ) < ((ZGen.Hist.cornerF s t r m true i).2:ℚ):=by
    exact_mod_cast pos
  rw [eq,ZGen.Hist.qf,div_lt_iff₀ hp]
  exact_mod_cast h


private theorem costX: ∀ i,cornerBound (timesShape 11 early.shape) (timesShape 5 helper.shape)
    ((![2,2,24,23]:Box) i + 1) 55 true i < ((capX i + 1:ℕ):ℚ):=by
  intro i
  refine square_corner _ _ _ _ _ _ (Nat.succ_pos _) ?_ ?_
  all_goals fin_cases i <;> decide +kernel

private theorem costY: ∀ i,cornerBound (timesShape 1 late.shape) (timesShape 7 helper.shape)
    ((![5,5,26,27]:Box) i + 1) 77 true i < ((capY i + 1:ℕ):ℚ):=by
  intro i
  refine square_corner _ _ _ _ _ _ (Nat.succ_pos _) ?_ ?_
  all_goals fin_cases i <;> decide +kernel


def clean (E D H:ODE) (J:Ideal Ambient):Prop:=
  ¬ fixedOn E J ∧ ¬ fixedOn D J ∧ ¬ fixedOn H J

theorem no_fixed {f:ODE} {γ:K} (m:γ ∈ Γ) {J:Ideal Ambient}
    (onJ:OnJet J (M.label γ) (F.scalar γ))
    (miss:γ ∉ fixedMarks F f): ¬ fixedOn f J:=by
  intro eq
  apply miss
  refine mem_filter.mpr ⟨m,?_⟩
  simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (onJ eq)

theorem clean_cover (R:MainRows F) (hi:M.overhead.toNat ≤ 33599)
    (E:FixedPart R.E early.shape) (D:FixedPart R.Lr late.shape)
    (H:FixedPart R.Q helper.shape) :
    ∃ (A:Ideals) (paid:Finset K),
      (∀ J ∈ A,accepted R J ∧ clean E.equation D.equation H.equation J) ∧
      Covered F paid A ∧ paid.card ≤ 58300000000000000:=by
  obtain ⟨A,paid,good,cov,charge⟩:=trim R hi
  let paidX:=fixedMarks F E.equation
  let paidY:=fixedMarks F D.equation
  let lastSet:=fixedMarks F H.equation
  refine ⟨A.filter (clean E.equation D.equation H.equation),paid ∪ (paidX ∪ (paidY ∪ lastSet)),?_,?_,?_⟩
  · intro J m
    exact ⟨good J (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  · intro γ m
    rcases cov γ m with h | ⟨J,hJ,onJ⟩
    · exact Or.inl (mem_union_left _ h)
    by_cases h:γ ∈ paidX ∪ (paidY ∪ lastSet)
    · exact Or.inl (mem_union_right _ h)
    have cx:γ ∉ paidX:=fun hx => h (mem_union_left _ hx)
    have cy:γ ∉ paidY:=fun hy => h (mem_union_right _ (mem_union_left _ hy))
    have cz:γ ∉ lastSet:=fun hz => h (mem_union_right _ (mem_union_right _ hz))
    exact Or.inr ⟨J,mem_filter.mpr ⟨hJ,no_fixed m onJ cx,no_fixed m onJ cy,no_fixed m onJ cz⟩,onJ⟩
  · have x:=fixed_paid F hi E (by decide) (by decide)
    have y:=fixed_paid F hi D (by decide) (by decide)
    have z:=fixed_paid F hi H (by decide) (by decide)
    exact ((card_union_le _ _).trans (Nat.add_le_add charge
      ((card_union_le _ _).trans (Nat.add_le_add x
        ((card_union_le _ _).trans (Nat.add_le_add y z)))))).trans (by decide)

def noPrice:Box:=fun _ => 0
theorem zero_price (x:Box):dot noPrice x = 0:=by simp [dot,noPrice]

theorem main_receipt (R:MainRows F) (hi:M.overhead.toNat ≤ 33599) :
    Receipt F 82200000000000000:=by
  obtain ⟨E⟩:=K1_14_2_2_1.proof _ _ R.ne R.ce
  obtain ⟨D⟩:=K1_14_2_2_1.proof _ _ R.nl R.cl
  obtain ⟨H⟩:=K1_14_2_2_1.proof _ _ R.nq R.cq
  obtain ⟨A,paid,ok,cov,charge⟩:=clean_cover R hi E D H
  have geo (J:Ideal Ambient) (m:J ∈ A):= (ok J m).1.1
  have mass1:=Part31.pair_mass (A:=A) (l:=5) (n:=11) R.ne R.nq R.ce R.cq (by decide) (by decide) R.noE E H
    geo (fun J m => ⟨(ok J m).2.1,(ok J m).2.2.2⟩) (fun J m => (ok J m).1.2)
    11 5 54 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have fit:Fits A capX:=corners mass1 ![2,2,24,23] (by decide +kernel) costX
  let B:=A.filter (PairTest R.Lr R.Q 77 11)
  have sub:B ⊆ A:=filter_subset _ _
  have geo' (J:Ideal Ambient) (m:J ∈ B):=geo J (sub m)
  have mass2:=Part31.pair_mass (A:=B) (l:=77) (n:=11) R.nl R.nq R.cl R.cq (by decide) (by decide) R.noL D H
    geo' (fun J m => (ok J (sub m)).2.2) (fun _ m => (mem_filter.mp m).2)
    1 7 76 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have fit' :Fits B capY:=corners mass2 ![5,5,26,27] (by decide +kernel) costY
  have bound:dot (weight late.shape 0) capX ≤ 100000000:=by rw [dot4]; decide
  have step:=Part31.pair_visit (A:=A) hi R.ml R.mq R.cl R.nl (by decide) (by decide)
    (Or.inr (fun J m => (ok J m).1.2.2.1)) geo fit (a:=100000000) (by decide)
    bound (bound.trans_lt (by decide)) noPrice
  have price: ∀ k,cutPrice late.shape 100000000 k ≤ priceX k:=
    price_bound beta100000000 (by decide +kernel)
  have charge' : (losses F A B).card ≤ 3900000000000000:=by
    have le: (losses F A B).card ≤
        dot noPrice (mass A) + dot (Part31.increase noPrice (cutPrice late.shape 100000000)) capX:=
      (Nat.le_add_right _ _).trans step
    rw [zero_price,Nat.zero_add] at le
    have lim:dot priceX capX ≤ 3900000000000000:=by rw [dot4]; decide
    apply le.trans
    apply le_trans _ lim
    apply monotone_dot _ (fun _ => le_rfl)
    intro k
    simpa only [Part31.increase,Part31.carry,noPrice,Nat.zero_max,Nat.sub_zero] using price k
  have fee: (paid ∪ losses F A B).card + dot noPrice (mass B) ≤ 62200000000000000:=by
    rw [zero_price,Nat.add_zero]
    exact (card_union_le _ _).trans (Nat.add_le_add charge charge')
  exact close_group (v:=priceY) (a:=118803364) geo' fit' (next_cover cov) fee
    (by decide) (by decide) (by decide) (price_bound beta118803364 (by decide +kernel))
    (by decide)

end Main


def stages:Fin 3 → Shape:= ![start.shape,early.shape,late.shape]
def reserves:Fin 3 → ℕ:= ![0,4,76]
def repeats:Fin 3 → ℕ:= ![1,1,7]
def limits (h:ℕ) (i:Fin 3):ℕ:=cutoffCount (stages i) 179633 h (reserves i) - 1

theorem divide (C:Part31.Chart F) (lo:2734 ≤ M.overhead.toNat)
    (hi:M.overhead.toNat ≤ 33599) :
    ∃ (U V:Finset K) (su:U ⊆ Γ) (sv:V ⊆ Γ),(∀ γ ∈ Γ,γ ∈ U ∨ γ ∈ V) ∧
      Receipt (Part31.restrictFamily F su) 82200000000000000 ∧
      Receipt (Part31.restrictFamily F sv) 47000000000000000:=by
  have hp:0 < M.overhead.toNat:=by omega
  obtain ⟨P,pm,pn,_⟩:= (asChart C).free_row start start_ok (A:=179633) (r:=0)
    le_rfl hp (by decide) (start_width lo hi).1 (start_width lo hi).2 (start_margin lo hi)
  obtain ⟨E,em,en,_⟩:= (asChart C).free_row early early_ok (A:=179633) (r:=4)
    le_rfl hp (by decide) (early_width lo hi).1 (early_width lo hi).2 (early_margin lo hi)
  obtain ⟨D,dm,dn,_⟩:= (asChart C).free_row late late_ok (A:=179633) (r:=76)
    le_rfl hp (by decide) (late_width lo hi).1 (late_width lo hi).2 (late_margin lo hi)
  let ps:Fin 3 → Jet:= ![P,E,D]
  have nz: ∀ i,ps i ≠ 0:=by
    intro i
    fin_cases i
    · exact pn
    · exact en
    · exact dn
  have mem: ∀ i,ps i ∈ evaluated C.crt (Part31.word M) (stages i) (limits M.overhead.toNat i):=by
    intro i
    fin_cases i
    · exact pm
    · exact em
    · exact dm
  have width: ∀ i,limits M.overhead.toNat i + 2*M.overhead.toNat*reserves i <
      (stages i).m*179633:=by
    intro i
    fin_cases i
    · exact Lower6960.FreeSource.buffered_fit start 179633 _ 0 (start_width lo hi).2
    · exact Lower6960.FreeSource.buffered_fit early 179633 _ 4 (early_width lo hi).2
    · exact Lower6960.FreeSource.buffered_fit late 179633 _ 76 (late_width lo hi).2
  obtain ⟨out,contact⟩:= (asChart C).prepare_rows ps stages (limits M.overhead.toNat)
    reserves repeats helper helper_ok (A:=179633) (t:=10) le_rfl hp (by decide)
    (helper_width lo hi).1 (helper_width lo hi).2 (by decide) (helper_margin2 lo hi)
    nz mem width (by decide +kernel)
  let U:=Γ.filter fun γ => jetAt out.exception (M.label γ) (F.scalar γ) ≠ 0
  let V:=Γ.filter fun γ => jetAt out.exception (M.label γ) (F.scalar γ) = 0
  have su:U ⊆ Γ:=filter_subset _ _
  have sv:V ⊆ Γ:=filter_subset _ _
  refine ⟨U,V,su,sv,?_,?_,?_⟩
  · intro γ m
    by_cases h:jetAt out.exception (M.label γ) (F.scalar γ) = 0
    · exact Or.inr (mem_filter.mpr ⟨m,h⟩)
    · exact Or.inl (mem_filter.mpr ⟨m,h⟩)
  · have nc (i:Fin 3):NoMovingCommon (out.free i) out.helper:=by
      intro g ir left right
      have pos:repeats i ≠ 0:= (by decide +kernel: ∀ j,repeats j ≠ 0) i
      exact out.no_moving i g ir left (right.trans (dvd_pow_self _ pos))
    have mark (i:Fin 3) :
        MarkContact (Part31.restrictFamily F su) (out.free i) (reserves i+1):=
      fun γ m => ((contact γ (su m)).2 (mem_filter.mp m).2 i).1
    have helperCaps:RowCaps out.helper helper.shape:=
      evaluated_shape C.crt (Part31.word M) out.helper_mem
    have good:MainRows (Part31.restrictFamily F su):=
      ⟨out.free 0,out.free 1,out.free 2,out.helper,out.free_ne 0,out.free_ne 1,
        out.free_ne 2,out.helper_ne,out.free_caps 0,out.free_caps 1,out.free_caps 2,helperCaps,
        mark 0,mark 1,mark 2,fun γ m => (contact γ (su m)).1,nc 0,nc 1,nc 2⟩
    exact main_receipt good hi
  · exact rescue (C.restrict sv) lo hi (G:=out.exception) out.kind
      (fun _ m => (mem_filter.mp m).2)

theorem upper_family (F:P1.FamilyAt 179633 M Γ) (lo:2734 ≤ M.overhead.toNat)
    (hi:M.overhead.toNat ≤ 33599):Γ.card ≤ 231539364085623242:=by
  obtain ⟨C⟩:=Part31.chart_exists F
  obtain ⟨U,V,su,sv,split,⟨A,paidX,xa,billA,main⟩,⟨B,paidY,xb,billB,other⟩⟩:=divide C lo hi
  have cover:Covered F (paidX ∪ paidY) (A.live ∪ B.live):=by
    intro γ m
    rcases split γ m with l | r
    · rcases main γ l with paid | ⟨J,inA,onJ⟩
      · exact Or.inl (mem_union_left _ paid)
      exact Or.inr ⟨J,mem_union_left _ inA,onJ⟩
    · rcases other γ r with paid | ⟨J,inB,onJ⟩
      · exact Or.inl (mem_union_right _ paid)
      exact Or.inr ⟨J,mem_union_right _ inB,onJ⟩
  have bound:=of_groups F C lo hi A B (paidX ∪ paidY)
    (budget:= (paidX ∪ paidY).card + dot A.prior (mass A.live) + dot B.prior (mass B.live))
    le_rfl cover (by omega)
  have tail:terminalFee (A.cap 1) (B.cap 1) ≤ 102339364085623242:=by
    unfold terminalFee
    apply max_le _ (by decide)
    have le:=max_le xa xb
    exact le_trans (b:=fullCost 3540)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 13568 (Nat.mul_le_mul_left p le)) 1482) (by decide)
  have add:=card_union_le paidX paidY
  omega

/-- Bound from the two receipts and the larger terminal charge. -/
theorem upper_tight (u:P1.Words) (del:Finset I) (M:P1.ModelAt 33949 u del)
    (Γ:Finset K) (F:P1.FamilyAt 179633 M Γ)
    (lo:2734 ≤ M.overhead) (hi:M.overhead ≤ 33599) :
    Γ.card ≤ 231539364085623242:=
  upper_family F (by omega) (by omega)

/-- The paper ceiling for the signed upper window on the actual 69.80 model. -/
theorem upper (u:P1.Words) (del:Finset I) (M:P1.ModelAt 33949 u del)
    (Γ:Finset K) (F:P1.FamilyAt 179633 M Γ)
    (lo:2734 ≤ M.overhead) (hi:M.overhead ≤ 33599) :
    Γ.card ≤ 233309551063208219:=
  (upper_tight u del M Γ F lo hi).trans (by decide)


end
end Koala6980.Rise09
