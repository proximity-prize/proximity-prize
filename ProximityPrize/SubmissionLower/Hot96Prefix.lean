import ProximityPrize.SubmissionLower.Ridge91
import ProximityPrize.SubmissionLower.Tail95Pay
import ProximityPrize.SubmissionLower.Slice96
import ProximityPrize.SubmissionLower.Hot96Plans
import ProximityPrize.SubmissionLower.Solve12Rates
import ProximityPrize.SubmissionLower.Proof05
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
namespace Koala6979.Solve12
noncomputable section

open Finset Join03
open P1 (K)
open K1_13 (Shape InBox Row extend)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Koala6978.Jet4.Subcase2b (genToGeo)
open Proof07 (Eligible Packing smallCost debit dot)
open Part41 (bank ch clip residual)
open scoped Classical BigOperators

variable {z root «X» v:Shape} {m n u p d cap:ℕ}
  {w:Word} {Γ:Finset K} {s:Messages} {hm:Part19.Messages6979 w Γ s}
  {H:Head w} {f W G:Jets}

theorem small (D:Proof07.Retained hm) (full:H.Full)
    (avoid: ∀ P ∈ D.T,H.product ∉ P) (hi:Irreducible f) (hp: (shape4 f).b < K1.p)
    (safe:0<(shape4 f).t → Crit01.live91 (shape4 f) → 8≤ν H.product ∨ 15≤delay w f)
    (rate:D.meets f → Direct (shape4 H.product) (shape4 f) u n) :
    Small H D.T u f n:=by
  by_cases meet:D.meets f
  · by_cases hz: (shape4 f).t = 0
    · obtain ⟨g,_,ht,hb,hreg⟩:=D.lower_lift hi hz hp meet
      exact Or.inr (Or.inl ⟨hz,⟨g,ht,hb,hreg⟩,(rate meet).1 hz⟩)
    have ht:=Nat.pos_of_ne_zero hz
    rcases (rate meet).2 ht with ⟨e,he,hcut,hpay⟩ | hesc
    case inr =>
      exact Or.inr (Or.inr ⟨hi,ht,(f.degreeOf_le_totalDegree 3).trans_lt hp,Or.inr ⟨hp,hesc⟩⟩)
    obtain ⟨P,hP,hf⟩:=meet
    letI : ContactRegime87:=⟨0⟩
    have hd:=standard96 full hi ht
      (fun dvd => avoid P hP (P.mem_of_dvd dvd hf)) (safe ht) le_rfl
    exact Or.inr (Or.inr ⟨hi,ht,(f.degreeOf_le_totalDegree 3).trans_lt hp,
      Or.inl ⟨e,he,hcut.trans hd,hpay⟩⟩)
  exact Or.inl fun P hP hf => meet ⟨P,hP,hf⟩

theorem eligible (D:Proof07.Retained hm) (hi:Irreducible f)
    (hb:InBox (shape4 f) «X») (meet:D.meets f):Eligible «X» (shape4 f):=by
  obtain ⟨P,hP,hf⟩:=meet
  obtain ⟨hj,hb'⟩:=D.indices hP hi.ne_zero hf
  exact ⟨hb,hb',hj,(Proof07.index_range f).2,(Proof07.index_range f).1⟩

theorem cut (D:Proof07.Retained hm) (full:H.Full)
    (avoid: ∀ P ∈ D.T,H.product ∉ P)
    (prior:∀ g:Jets, Irreducible g → D.meets g → Crit01.live91 (shape4 g) →
      8≤ν H.product ∨ 15≤delay w g)
    (test:PrefixTest (shape4 H.product) root cap):PrefixPrices H D.T root cap:=by
  have fees (f:Jets): ∃ k:ℕ,Irreducible f → Part27.Fits root.b root.j root.t f →
      2 ≤ Part27.wd Part27.idx f →
      Small H D.T 1 f (1920*k+1919) ∧ root.j*k/Part27.wd Part27.idx f ≤ cap:=by
    by_cases h:Irreducible f ∧ Part27.Fits root.b root.j root.t f ∧ D.meets f
    · have hb:=Proof07.fits_shape (s:=root) h.2.1
      obtain ⟨k,hk,hr⟩:=test.2 _ (eligible D h.1 hb h.2.2)
      refine ⟨k,fun _ _ _ => ⟨small D full avoid h.1 (hb.1.trans_lt test.1) (fun _ => prior f h.1 h.2.2) (fun _ => hk),?_⟩⟩
      rwa [← (shape_eq f).2.1]
    refine ⟨0,fun hi hf _ => ⟨Or.inl ?_,by simp⟩⟩
    exact fun P hP hm' => h ⟨hi,hf,P,hP,hm'⟩
  exact ⟨fun f => (fees f).choose,fun f => (fees f).choose_spec⟩


open Proof08 (Certified LowCertified)

theorem priceFlat96 {l cap:ℕ} (r:Shape)
    (cert:Certified (Proof08.flat96 r.b r.j r.t l) ∧ LowCertified (Proof08.flat96 r.b r.j r.t l))
    (hbr:r.b<K1.p) 
    (hz:z.b+5*z.j ≤ 80) (hle:l ≤ cap):PrefixTest z r cap:=by
  let p:=Proof08.flat96 r.b r.j r.t l
  refine ⟨hbr,?_⟩
  intro x hx
  have hfit:Eligible ⟨p.X,p.Y,p.Z⟩ x:=hx
  have hm:x.b+5*x.j ≤ p.M:=
    Nat.add_le_add hfit.1.1 (Nat.mul_le_mul_left 5 hfit.1.2.1)
  have hv:p.v ≤ z.b+5*z.j:=Nat.zero_le _
  have hcut:InBox p.cut z:= ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨k,ha,h⟩:=ticket cert hfit hm (by intro h; exact (by decide : (0:ℕ) ≠ 1) h |>.elim) (fun u => absurd u (by decide:(0:ℕ)≠1)) hv hz hcut
  have h₀:p.u = 0:=rfl
  have hq:= (Or.resolve_right ha (fun h => h.1.ne' h₀)).2
  refine ⟨k,h,le_trans ?_ hle⟩
  have hidx:=hx.2.2.1
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega:0 < x.j),Nat.mul_comm (l+1)]
  exact hq


def off96 (D:Proof07.Retained hm) (f:Jets): Proof07.Retained hm where
  T:=D.T.filter (fun P=>f∉P)
  bin:=D.bin
  «over»:=D.over
  back:=fun P hP=>D.back P (mem_filter.mp hP).1
  good:=fun P hP=>D.good P (mem_filter.mp hP).1
  many:=fun P hP=>D.many P (mem_filter.mp hP).1
  disj:=D.disj

theorem off96_count (D:Proof07.Retained hm) (hf:f≠0) :
    D.paid.card ≤ (off96 D f).paid.card + Part41.mass D.data D.data.T f:=by
  rw [D.paid_card,(off96 D f).paid_card]
  refine le_trans (le_of_eq (Finset.sum_filter_add_sum_filter_not D.T (fun P=>f∉P)
    (fun P=>(D.bin P).card)).symm) (Nat.add_le_add_left ?_ _)
  unfold Part41.mass
  apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.filter_subset (fun P=>¬ f∉P) D.T))
  apply Finset.sum_le_sum
  intro P hP
  obtain ⟨hp,hfP⟩:=Finset.mem_filter.mp hP
  letI:P.IsPrime:=D.prime P hp
  have pos:=Koala6978.Jet4.Subcase2b.orderAtPrimeGen_pos_of_mem P (not_not.mp hfP) hf
  change (D.bin P).card ≤ Koala6978.Jet4.Subcase2b.orderAtPrimeGen0 P f * (D.bin P).card
  rw [Koala6978.Jet4.Subcase2b.orderAtPrimeGen0_of_isPrime]
  exact Nat.le_mul_of_pos_left _ pos

open Part41.Slices88

/-- A second live factor meeting the residual family cannot share the early prefix. -/
private theorem off_late99 (D:Proof07.Retained hm) (off:∀ P∈D.T,f∉P)
    (hn:f≠0) (early:Early w f) (heavy:8≤ν f)
    (g:Jets) (hg:Irreducible g) (hit:D.meets g) (live:Crit01.live91 (shape4 g)) :
    15≤delay w g := by
  obtain ⟨P,hP,hgP⟩:=hit
  have cop:IsRelPrime g f:=hg.isRelPrime_iff_not_dvd.mpr
    (fun d => off P hP (P.mem_of_dvd d hgP))
  by_contra! h
  have ef:Proof08.ByDelay (Part21.U w) f 14:=fun i _ hx => early.span i hx
  have eg:Proof08.ByDelay (Part21.U w) g 14:=by
    apply Proof08.ByDelay.mono (a:=delay w g) _ (by omega)
    exact fun i _ hx => (delay_spec w g).span i hx
  let v : Bool → Jets:=fun z => if z then g else f
  have hb:=Proof08.delay_budget (source w) (insert true {false}) v (fun _ => 14)
    (by intro t _; cases t; exact hn; exact hg.ne_zero)
    (by
      intro t _ u _ hne
      cases t <;> cases u
      · exact (hne rfl).elim
      · exact cop.symm
      · exact cop
      · exact (hne rfl).elim)
    (by intro t _; cases t; exact ef; exact eg)
  have size := Part28.early_weight _ _ _ hb (fun _ _ => le_rfl)
  rw [sum_insert (by simp),sum_singleton] at size
  change ν g+ν f≤80 at size
  unfold ν at size heavy
  unfold Crit01.live91 at live
  omega

theorem pay_off96 (D:Proof07.Retained hm) (full:H.Full)
    (branches:∀ P∈D.T,Branch w P)
    (avoid:∀ P∈D.T,H.product∉P)
    (off:∀ P∈D.T,f∉P)
    (hn:f≠0) (early:Early w f) (ht:1≤(shape4 f).t)
    {a y b n r₀:ℕ} (hj:(shape4 f).j=y)
    (ha:a≤(shape4 f).b) (hb:b<K1.p) (heavy:8≤ν f)
    (fit:test96 ⟨a,y,1⟩ ⟨b,r₀,1⟩ n=true)
    (cert:Certified (Proof08.flat96 b r₀ 1 52700000000000000) ∧
        LowCertified (Proof08.flat96 b r₀ 1 52700000000000000)) :
    D.paid.card≤52700000000000000:=by
  subst y
  let r:Shape:=⟨b,r₀,1⟩
  obtain ⟨G,hg,hgB,hon⟩:=delayedChart96 (fun P => (D.bin P).card) branches f hn early
    off ht (Proof07.index_range f).2 ha fit
  have paid:=cut (cap:=52700000000000000) (root:=r) D full avoid (fun g hg hit live => Or.inr (off_late99 D off hn early heavy g hg hit live))
    (priceFlat96 r cert hb (head_weight H) le_rfl)
  obtain ⟨fee,cuts⟩:=paid.cuts branches avoid D.mixed
  have fits:Part27.Fits r.b r.j r.t G:=by
    obtain ⟨a,b,c⟩:=Proof07.wd_shape G
    rw [Part27.fits_iff,←a,←b,←c]
    exact hgB
  rw [D.paid_card]
  exact Part27.root_assignment D.T D.prime D.free hg fits hon (fun P=>(D.bin P).card) fee _
    (fun g hi hf he => (cuts g hi hf he).1)
    (fun g hi hf he => (cuts g hi hf he).2)

theorem exceptional96 (D:Proof07.Retained hm) (full:H.Full)
    (branches:∀ P∈D.T,Branch w P)
    (avoid:∀ P∈D.T,H.product∉P)
    (hf:Irreducible f) (ht:0<(shape4 f).t) (hp:(shape4 f).t<K1.p)
    (hot:Tail95.Hot (shape4 f).b (shape4 f).j)
    (early:delay w f≤14) : D.paid.card ≤256800000000000000:=by
  let E:=off96 D f
  have branch : ∀ P∈E.T,Branch w P:=fun P hP=>branches P (mem_filter.mp hP).1
  have away : ∀ P∈E.T,H.product∉P:=fun P hP=>avoid P (mem_filter.mp hP).1
  have far:∀ P∈E.T,f∉P:=fun P hP=>(mem_filter.mp hP).2
  have htarget:Early w f:=by
    intro k W hW
    exact (pow_dvd_pow _ (Nat.sub_le_sub_left early k)).trans (delay_spec w f k W hW)
  have he:E.paid.card≤52700000000000000:=by
    have heavy:8≤ν f:=by unfold ν; unfold Tail95.Hot at hot;omega
    have cand:(32≤(shape4 f).b ∧ (shape4 f).j=9) ∨ (28≤(shape4 f).b ∧ (shape4 f).j=10) ∨ (22≤(shape4 f).b ∧ (shape4 f).j=11) ∨ (17≤(shape4 f).b ∧ (shape4 f).j=12) ∨ (11≤(shape4 f).b ∧ (shape4 f).j=13):=by unfold Tail95.Hot at hot;omega
    rcases cand with ⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩
    · exact pay_off96 E full branch away far hf.ne_zero htarget ht hj hb
        (by decide:29<K1.p) heavy fit96_32 Proof08.free96_29_cert
    · exact pay_off96 E full branch away far hf.ne_zero htarget ht hj hb
        (by decide:29<K1.p) heavy fit96_28 Proof08.free96_29_cert
    · exact pay_off96 E full branch away far hf.ne_zero htarget ht hj hb
        (by decide:29<K1.p) heavy fit96_22 Proof08.free96_29_cert
    · exact pay_off96 E full branch away far hf.ne_zero htarget ht hj hb
        (by decide:29<K1.p) heavy fit96_17 Proof08.free96_29_cert
    · exact pay_off96 E full branch away far hf.ne_zero htarget ht hj hb
        (by decide:29<K1.p) heavy fit96_11 Proof08.free96_29_cert
  have hi:=hot_price95 D branches hf ht hp hot
  unfold Tail95.fee at hi
  have hmass:Part41.mass D.data D.data.T f≤204000000000000000:=Nat.le_of_mul_le_mul_left hi (by decide)
  exact (off96_count D hf.ne_zero).trans ((Nat.add_le_add he hmass).trans (by decide))

end
end Koala6979.Solve12
