import ProximityPrize.SubmissionLower.FareBook2
import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.AxisBook4
import ProximityPrize.SubmissionLower.FareBook1
import ProximityPrize.SubmissionLower.AxisBook3
import ProximityPrize.SubmissionLower.PriceLeaves13
import ProximityPrize.SubmissionLower.FareBook0
import ProximityPrize.SubmissionLower.Frost093
import ProximityPrize.SubmissionLower.RevisedInvoice
import ProximityPrize.SubmissionLower.RevisedClosing
set_option Elab.async false
set_option linter.all false

section
section
section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
namespace FareDivide4

def piece (F : ℕ → Bounds) : List Bool → ℕ → ℕ → Bool
  | [], n, x => inspect F n x
  | _::_, 0, _ => false
  | b::bs, n+1, x =>
    let a := F x
    decide a.ready && (decide (a.l = 0) ||
      (decide (a.coarser (F a.l) ∧ a.coarser (F a.r)) &&
       piece F bs n (if b then a.r else a.l)))

theorem glue (F : ℕ → Bounds) (bs : List Bool) (n x : ℕ)
    (p : piece F (bs ++ [false]) n x = true)
    (q : piece F (bs ++ [true]) n x = true) :
    piece F bs n x = true := by
  induction bs generalizing n x with
  | nil =>
    cases n with
    | zero => simp [piece] at p
    | succ n =>
      simp only [List.nil_append,piece,inspect,Bool.false_eq_true,if_false,if_true,
        Bool.and_eq_true,Bool.or_eq_true] at p q ⊢
      refine ⟨p.1,?_⟩
      rcases p.2 with h|⟨a,b⟩
      · exact Or.inl h
      rcases q.2 with h|⟨_,c⟩
      · exact Or.inl h
      exact Or.inr ⟨⟨a,b⟩,c⟩
  | cons b bs ih =>
    cases n with
    | zero => simp [piece] at p
    | succ n =>
      simp only [List.cons_append,piece,Bool.and_eq_true,Bool.or_eq_true] at p q ⊢
      refine ⟨p.1,?_⟩
      rcases p.2 with h|⟨a,b⟩
      · exact Or.inl h
      rcases q.2 with h|⟨_,c⟩
      · exact Or.inl h
      exact Or.inr ⟨a,ih _ _ b c⟩
private theorem n0_root : piece forest4 [] 16 0 = true := by decide +kernel
private theorem n9_0 : piece forest4 [false] 16 9 = true := by decide +kernel
private theorem n9_1 : piece forest4 [true] 16 9 = true := by decide +kernel
private theorem n9_root : piece forest4 [] 16 9 = true :=
  glue forest4 [] 16 9 n9_0 n9_1
private theorem n422_0 : piece forest4 [false] 16 422 = true := by decide +kernel
private theorem n422_1 : piece forest4 [true] 16 422 = true := by decide +kernel
private theorem n422_root : piece forest4 [] 16 422 = true :=
  glue forest4 [] 16 422 n422_0 n422_1
private theorem n605_000 : piece forest4 [false,false,false] 16 605 = true := by decide +kernel
private theorem n605_001 : piece forest4 [false,false,true] 16 605 = true := by decide +kernel
private theorem n605_00 : piece forest4 [false,false] 16 605 = true :=
  glue forest4 [false,false] 16 605 n605_000 n605_001
private theorem n605_010 : piece forest4 [false,true,false] 16 605 = true := by decide +kernel
private theorem n605_011 : piece forest4 [false,true,true] 16 605 = true := by decide +kernel
private theorem n605_01 : piece forest4 [false,true] 16 605 = true :=
  glue forest4 [false,true] 16 605 n605_010 n605_011
private theorem n605_0 : piece forest4 [false] 16 605 = true :=
  glue forest4 [false] 16 605 n605_00 n605_01
private theorem n605_100 : piece forest4 [true,false,false] 16 605 = true := by decide +kernel
private theorem n605_101 : piece forest4 [true,false,true] 16 605 = true := by decide +kernel
private theorem n605_10 : piece forest4 [true,false] 16 605 = true :=
  glue forest4 [true,false] 16 605 n605_100 n605_101
private theorem n605_110 : piece forest4 [true,true,false] 16 605 = true := by decide +kernel
private theorem n605_111 : piece forest4 [true,true,true] 16 605 = true := by decide +kernel
private theorem n605_11 : piece forest4 [true,true] 16 605 = true :=
  glue forest4 [true,true] 16 605 n605_110 n605_111
private theorem n605_1 : piece forest4 [true] 16 605 = true :=
  glue forest4 [true] 16 605 n605_10 n605_11
private theorem n605_root : piece forest4 [] 16 605 = true :=
  glue forest4 [] 16 605 n605_0 n605_1
end FareDivide4
open FareDivide4
theorem audited4 : Licensed forest4 :=
  ⟨n0_root,n9_root,n422_root,n605_root⟩
end Iris71.Certificate.Corridor.Auction
end

section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
namespace FareDivide3

def piece (F : ℕ → Bounds) : List Bool → ℕ → ℕ → Bool
  | [], n, x => inspect F n x
  | _::_, 0, _ => false
  | b::bs, n+1, x =>
    let a := F x
    decide a.ready && (decide (a.l = 0) ||
      (decide (a.coarser (F a.l) ∧ a.coarser (F a.r)) &&
       piece F bs n (if b then a.r else a.l)))

theorem glue (F : ℕ → Bounds) (bs : List Bool) (n x : ℕ)
    (p : piece F (bs ++ [false]) n x = true)
    (q : piece F (bs ++ [true]) n x = true) :
    piece F bs n x = true := by
  induction bs generalizing n x with
  | nil =>
    cases n with
    | zero => simp [piece] at p
    | succ n =>
      simp only [List.nil_append,piece,inspect,Bool.false_eq_true,if_false,if_true,
        Bool.and_eq_true,Bool.or_eq_true] at p q ⊢
      refine ⟨p.1,?_⟩
      rcases p.2 with h|⟨a,b⟩
      · exact Or.inl h
      rcases q.2 with h|⟨_,c⟩
      · exact Or.inl h
      exact Or.inr ⟨⟨a,b⟩,c⟩
  | cons b bs ih =>
    cases n with
    | zero => simp [piece] at p
    | succ n =>
      simp only [List.cons_append,piece,Bool.and_eq_true,Bool.or_eq_true] at p q ⊢
      refine ⟨p.1,?_⟩
      rcases p.2 with h|⟨a,b⟩
      · exact Or.inl h
      rcases q.2 with h|⟨_,c⟩
      · exact Or.inl h
      exact Or.inr ⟨a,ih _ _ b c⟩
private theorem n0_root : piece forest3 [] 16 0 = true := by decide +kernel
private theorem n9_0 : piece forest3 [false] 16 9 = true := by decide +kernel
private theorem n9_1 : piece forest3 [true] 16 9 = true := by decide +kernel
private theorem n9_root : piece forest3 [] 16 9 = true :=
  glue forest3 [] 16 9 n9_0 n9_1
private theorem n422_0 : piece forest3 [false] 16 422 = true := by decide +kernel
private theorem n422_1 : piece forest3 [true] 16 422 = true := by decide +kernel
private theorem n422_root : piece forest3 [] 16 422 = true :=
  glue forest3 [] 16 422 n422_0 n422_1
private theorem n605_000 : piece forest3 [false,false,false] 16 605 = true := by decide +kernel
private theorem n605_001 : piece forest3 [false,false,true] 16 605 = true := by decide +kernel
private theorem n605_00 : piece forest3 [false,false] 16 605 = true :=
  glue forest3 [false,false] 16 605 n605_000 n605_001
private theorem n605_010 : piece forest3 [false,true,false] 16 605 = true := by decide +kernel
private theorem n605_011 : piece forest3 [false,true,true] 16 605 = true := by decide +kernel
private theorem n605_01 : piece forest3 [false,true] 16 605 = true :=
  glue forest3 [false,true] 16 605 n605_010 n605_011
private theorem n605_0 : piece forest3 [false] 16 605 = true :=
  glue forest3 [false] 16 605 n605_00 n605_01
private theorem n605_100 : piece forest3 [true,false,false] 16 605 = true := by decide +kernel
private theorem n605_101 : piece forest3 [true,false,true] 16 605 = true := by decide +kernel
private theorem n605_10 : piece forest3 [true,false] 16 605 = true :=
  glue forest3 [true,false] 16 605 n605_100 n605_101
private theorem n605_110 : piece forest3 [true,true,false] 16 605 = true := by decide +kernel
private theorem n605_111 : piece forest3 [true,true,true] 16 605 = true := by decide +kernel
private theorem n605_11 : piece forest3 [true,true] 16 605 = true :=
  glue forest3 [true,true] 16 605 n605_110 n605_111
private theorem n605_1 : piece forest3 [true] 16 605 = true :=
  glue forest3 [true] 16 605 n605_10 n605_11
private theorem n605_root : piece forest3 [] 16 605 = true :=
  glue forest3 [] 16 605 n605_0 n605_1
end FareDivide3
open FareDivide3
theorem audited3 : Licensed forest3 :=
  ⟨n0_root,n9_root,n422_root,n605_root⟩
end Iris71.Certificate.Corridor.Auction
end

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 45000000
set_option maxRecDepth 45000

def Surveyed (p : QuotePanel) := p.well = true ∧ Licensed p.sheet.book ∧ p.indexed = true

theorem consSurvey {k : ℕ} {l : List Bin} {i : Bin}
    (h : Surveyed (venue k i)) (ht : ∀ j ∈ l, Surveyed (venue k j)) :
    ∀ j ∈ i::l, Surveyed (venue k j) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|h'
  · exact h
  exact ht j h'
theorem atPanel16 : Surveyed panel16 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel17 : Surveyed panel17 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel18 : Surveyed panel18 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel19 : Surveyed panel19 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel20 : Surveyed panel20 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel21 : Surveyed panel21 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel22 : Surveyed panel22 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel23 : Surveyed panel23 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel24 : Surveyed panel24 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel42 : Surveyed panel42 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel43 : Surveyed panel43 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel44 : Surveyed panel44 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel45 : Surveyed panel45 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel46 : Surveyed panel46 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel47 : Surveyed panel47 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel48 : Surveyed panel48 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel49 : Surveyed panel49 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel50 : Surveyed panel50 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel67 : Surveyed panel67 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel68 : Surveyed panel68 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel69 : Surveyed panel69 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel70 : Surveyed panel70 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel71 : Surveyed panel71 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel72 : Surveyed panel72 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel73 : Surveyed panel73 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel74 : Surveyed panel74 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel75 : Surveyed panel75 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel76 : Surveyed panel76 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel93 : Surveyed panel93 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel94 : Surveyed panel94 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel95 : Surveyed panel95 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel96 : Surveyed panel96 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel97 : Surveyed panel97 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel98 : Surveyed panel98 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel99 : Surveyed panel99 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel100 : Surveyed panel100 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel101 : Surveyed panel101 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel102 : Surveyed panel102 := ⟨by decide +kernel,audited4,by decide +kernel⟩
theorem survey0 : ∀ i ∈ Settlement.lane 0, Surveyed (venue 0 i) :=
  fun _ h => by simp [Settlement.lane] at h
theorem survey1 : ∀ i ∈ Settlement.lane 1, Surveyed (venue 1 i) :=
  consSurvey atPanel67 <|
  consSurvey atPanel93 <|
  consSurvey atPanel16 <|
  consSurvey atPanel42 <|
  consSurvey atPanel68 <|
  consSurvey atPanel94 <|
  consSurvey atPanel17 <|
  consSurvey atPanel43 <|
  consSurvey atPanel69 <|
  consSurvey atPanel95 <|
  consSurvey atPanel18 <|
  consSurvey atPanel44 <|
  consSurvey atPanel70 <|
  (by simp)
theorem survey2 : ∀ i ∈ Settlement.lane 2, Surveyed (venue 2 i) :=
  consSurvey atPanel96 <|
  consSurvey atPanel19 <|
  consSurvey atPanel45 <|
  consSurvey atPanel71 <|
  consSurvey atPanel97 <|
  consSurvey atPanel20 <|
  consSurvey atPanel46 <|
  consSurvey atPanel72 <|
  consSurvey atPanel98 <|
  consSurvey atPanel21 <|
  consSurvey atPanel47 <|
  (by simp)
theorem survey3 : ∀ i ∈ Settlement.lane 3, Surveyed (venue 3 i) :=
  consSurvey atPanel73 <|
  consSurvey atPanel99 <|
  consSurvey atPanel22 <|
  consSurvey atPanel48 <|
  consSurvey atPanel74 <|
  consSurvey atPanel100 <|
  consSurvey atPanel23 <|
  consSurvey atPanel49 <|
  consSurvey atPanel75 <|
  consSurvey atPanel101 <|
  consSurvey atPanel24 <|
  consSurvey atPanel50 <|
  consSurvey atPanel76 <|
  (by simp)
theorem survey4 : ∀ i ∈ Settlement.lane 4, Surveyed (venue 4 i) :=
  consSurvey atPanel102 <|
  (by simp [lane4])

theorem Item.atVenue {i : Bin} {k : ℕ} {e : Dual.Entry}
    (hk : k ≤ 4) (hi : i ∈ Settlement.lane k) (o : Observed (venue k i) e)
    (a : Item (venue k i) e) : (venue k i).Assessed e := by
  have h : Surveyed (venue k i) := by
    interval_cases k
    · exact survey0 i hi
    · exact survey1 i hi
    · exact survey2 i hi
    · exact survey3 i hi
    exact survey4 i hi
  exact a.assessed o h.1 h.2.1 h.2.2
end Iris71.Certificate.Corridor.Auction
end

section
section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Auction
variable {i j : Bin} {k f : ℕ} {L : Layers (value M)}
theorem quoted_at (hk : k ≤ 4) (hi : i ∈ Settlement.lane k) : Quoted k i := by
  interval_cases k
  · exact Auction.approved0 i hi
  · exact Auction.approved1 i hi
  · exact Auction.approved2 i hi
  · exact Auction.approved3 i hi
  · exact Auction.approved4 i hi

theorem Regular.quotes (q : Regular N C i j g w₀ Γ Δ cut)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (pick : Ideal R → Dual.Family)
    (p : QuotePanel) (hv : Verified p) (hi : p.sheet.law.hi = i.hi)
    (hf : p.sheet.rate = fees k i)
    (hs : ∀ P ∈ sponsors N C i Δ cut, p.Classified (registerRow N C i E Δ cut pick P)) :
    ∀ P ∈ sponsors N C i Δ cut, ∃ x : Quote,
      x.Applies (registerRow N C i E Δ cut pick P) ∧ 10000000000000000 ≤ x.score (fees k i) := by
  let row := registerRow N C i E Δ cut pick
  have positive (P) (hp : P ∈ sponsors N C i Δ cut) : 0 ≤ (row P).Q := by
    obtain ⟨x,hx,_⟩ := hv.covered (hs P hp)
    exact le_trans (mul_nonneg (Dual.val_nn _) hx.nonneg) hx.child
  intro P hp
  obtain ⟨x,hx,hc⟩ := hv.covered (hs P hp)
  unfold Auction.Sheet.earned at hc
  rw [hi,hf] at hc
  refine ⟨x.quote i.hi,hx.applies ?_,of_decide_eq_true hc⟩
  have hh : (row P).Q ≤ ∑ a ∈ sponsors N C i Δ cut, (row a).Q := single_le_sum positive hp
  exact hh.trans ((q.credit_total _ pick).le.trans (max_lt_iff.mp (q.children.both s)).1.le)
end Iris71.Certificate.Corridor.Section
end
end
end

set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 21500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction
open scoped Classical
variable {N : Net Ω (Fin 5)} {C M G h k e f : ℕ} {i j : Bin} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {pick : Ideal R → Dual.Family}

structure Allocation (N : Net Ω (Fin 5)) (C : ℕ) {M h e k : ℕ} (plan : Pricing h M e k)
    (L : Layers (value M)) (i j : Bin) (g : Decoders) (w : K) (Γ : Finset K) (cut : K → Ideal R) where
  remaining : Finset K
  full : remaining = keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  active : ActiveDirections plan.terms (sponsors N C i remaining cut)
    (registerRow N C i (e/1000) remaining cut pick)
  prices : ∀ P ∈ sponsors N C i remaining cut,
    (venue k i).Assessed (registerRow N C i (e/1000) remaining cut pick P)
  moments : FourSources plan.terms N C L i (sponsors N C i remaining cut)
      (registerRow N C i (e/1000) remaining cut pick) →
    ∀ a ∈ (fees k i).lots, WindowRows.serves k i a.slot = false → GridBound (sponsors N C i remaining cut) (registerRow N C i (e/1000) remaining cut pick) a

theorem Allocation.report {plan : Pricing h M e k}
    (alloc : Allocation N C plan L i j g w Γ cut)
    (sel : Assignment N C (gateTime j) g w Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f (Settlement.lane k) i j)
    (hs : (Settlement.mkFrame M e i j).safe (Settlement.price k i))
    (hk : k ≤ 4) (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) :
    Nonempty (Report N C e k i j Γ cut) := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have sub : alloc.remaining ⊆ keepOnly N C i Γ cut := alloc.full.subset
  have q : Regular N C i j g w Γ alloc.remaining cut :=
    ⟨sel,ht,sub.trans keep.sub,fun z hz => keep.ok z (sub hz)⟩
  obtain ⟨d,hc,hd⟩ := plan.bound
  have inv := q.invoices u hn hh hc _ plan.limit hd (e/1000) alloc.pick
  have reg := q.register (e/1000) alloc.pick s.located.gap
  have src := reg.sources s.survey s.located
    (show Screening plan.terms _ _ from ⟨inv,alloc.active.base,alloc.active.projected⟩)
    (baseProjection.rebate_free (by rw [plan.weakGOne];norm_num))
    (firstProjection.lens.rebate_free (by rw [plan.weakHOne];norm_num))
  have paid := quoted_at hk s.located.row
  have paidCount := q.net_total s plan.limits hs.2.1 alloc.pick
  have debit : remain (940/1000) N C i Γ cut
      (∑ P ∈ sponsors N C i alloc.remaining cut, (registerRow N C i (e/1000) alloc.remaining cut alloc.pick P).N) := by
    unfold remain jobs
    rw [alloc.full] at paidCount ⊢
    exact paidCount
  refine ⟨⟨alloc.remaining,sub,alloc.pick,debit,?_,
    q.quotes s alloc.pick (venue k i) paid.verified paid.ceiling paid.sheet (fun _ hP => (alloc.prices _ hP).classified),?_⟩⟩
  · intro a ha
    by_cases he : WindowRows.serves k i a.slot = true
    · exact WindowRows.receipt (plan.booked i s.located.row) s.survey s.located src reg a ha he
    exact alloc.moments src a ha (Bool.eq_false_iff.mpr he)
  exact fun tag a _ => plan.trim reg s.survey s.located src tag a
end Iris71.Certificate.Corridor.Section
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section

def Allocated72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    Nonempty (Allocation N ((panel h m).cost h*1000) (pricing72 h m s.high) rows i j g w t cut)

theorem reported (a : Allocated72) : Reported72 := by
  intro g w t h m N rows i j s cut sel
  obtain ⟨r⟩ := a s cut sel
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band; split_ifs <;> decide
  exact r.report sel s.sel s.safe hk s.data ⟨by have := s.low;omega,s.high⟩ s.count
end Atlas71.Physical.Mixed.Numeric
end
end
end

section
set_option autoImplicit false
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def AllRows (k M : ℕ) :=
  ∀ i ∈ Settlement.lane k, (book72 k i).Complete k M i

structure Pressure72 : Prop where
  first : AllRows 0 11912438
  second : AllRows 1 12176043
  third : AllRows 2 12559854
  fourth : AllRows 3 12096628
  last : AllRows 4 13706000

theorem Pressure72.applies (u : Pressure72) (h m : ℕ) :
    AllRows (band h m) (panel h m).mass := by
  unfold Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs
  · exact u.first
  · exact u.second
  · exact u.third
  · exact u.fourth
  exact u.last

def Prices72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut, (venue (band h m) i).Assessed (postedRow N C i plan.terms Δ cut P)

theorem assembled (u : Pressure72) (p : Prices72) : Allocated72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  let pick := choose N C i plan.terms Δ cut
  refine ⟨⟨Δ,rfl,pick,postings_active N C i plan.terms Δ cut,p s cut sel,?_⟩⟩
  intro src a ha hs
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have loc := s.sel.located
  have reg := q.register ((panel h m).slope/1000) pick loc.gap
  exact (u.applies h m i loc.row).receipt (plan.ordered i loc.row) plan.limits loc.row
    s.sel.survey loc src reg a ha hs
end Atlas71.Physical.Mixed.Numeric
end
end
end

-- Source module RevisedField
section
set_option autoImplicit false
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
theorem audited {k : ℕ} {i : Bin} (hk : k ≤ 4) (hi : i ∈ Settlement.lane k) :
    Surveyed (venue k i) := by
  interval_cases k
  · exact survey0 i hi
  · exact survey1 i hi
  · exact survey2 i hi
  · exact survey3 i hi
  exact survey4 i hi
end Iris71.Certificate.Corridor.Auction
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Field72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      0 < r.N → Witness (venue (band h m) i) r

theorem prices72 (f : Field72) : Prices72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hs := quoted_at hk s.sel.located.row
  have hc := audited hk s.sel.located.row
  intro _ _ _ P hp
  exact q.spot (D:=plan.terms) s.sel s.count hs.stop hs.ceiling hc.1 hc.2.1 hc.2.2 hp (f s cut sel P hp)
end Atlas71.Physical.Mixed.Numeric
end
end
end

-- Source module RevisedAccord
section
set_option autoImplicit false
section
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000
namespace Iris71.Certificate.Corridor.Auction
def Enables (p : QuotePanel) (slope cap : ℕ) : Prop :=
  Qualified p ((slope:ℚ)/1000) cap ∧ Lines.Ready p.sheet.law ((slope:ℚ)/1000)
theorem morePanels {k slope cap : ℕ} {l : List Bin} {i : Bin}
    (h : Enables (venue k i) slope cap)
    (next : ∀ j ∈ l, Enables (venue k j) slope cap) :
    ∀ j ∈ i::l, Enables (venue k j) slope cap := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact h
  exact next j u
theorem enablesBand0 : ∀ i ∈ Settlement.lane 0, Enables (venue 0 i) 15959 1165 :=
  fun _ h => by simp [Settlement.lane] at h
theorem enables67 : Enables panel67 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables93 : Enables panel93 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables16 : Enables panel16 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables42 : Enables panel42 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables68 : Enables panel68 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables94 : Enables panel94 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables17 : Enables panel17 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables43 : Enables panel43 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables69 : Enables panel69 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables95 : Enables panel95 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables18 : Enables panel18 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables44 : Enables panel44 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables70 : Enables panel70 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand1 : ∀ i ∈ Settlement.lane 1, Enables (venue 1 i) 16374 1165 :=
  morePanels (i:=b1_0) enables67 <|
  morePanels (i:=b1_1) enables93 <|
  morePanels (i:=b1_2) enables16 <|
  morePanels (i:=b1_3) enables42 <|
  morePanels (i:=b1_4) enables68 <|
  morePanels (i:=b1_5) enables94 <|
  morePanels (i:=b1_6) enables17 <|
  morePanels (i:=b1_7) enables43 <|
  morePanels (i:=b1_8) enables69 <|
  morePanels (i:=b1_9) enables95 <|
  morePanels (i:=b1_10) enables18 <|
  morePanels (i:=b1_11) enables44 <|
  morePanels (i:=b1_12) enables70 <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem enables96 : Enables panel96 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables19 : Enables panel19 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables45 : Enables panel45 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables71 : Enables panel71 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables97 : Enables panel97 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables20 : Enables panel20 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables46 : Enables panel46 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables72 : Enables panel72 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables98 : Enables panel98 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables21 : Enables panel21 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables47 : Enables panel47 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand2 : ∀ i ∈ Settlement.lane 2, Enables (venue 2 i) 17555 1165 :=
  morePanels (i:=b2_0) enables96 <|
  morePanels (i:=b2_1) enables19 <|
  morePanels (i:=b2_2) enables45 <|
  morePanels (i:=b2_3) enables71 <|
  morePanels (i:=b2_4) enables97 <|
  morePanels (i:=b2_5) enables20 <|
  morePanels (i:=b2_6) enables46 <|
  morePanels (i:=b2_7) enables72 <|
  morePanels (i:=b2_8) enables98 <|
  morePanels (i:=b2_9) enables21 <|
  morePanels (i:=b2_10) enables47 <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem enables73 : Enables panel73 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables99 : Enables panel99 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables22 : Enables panel22 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables48 : Enables panel48 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables74 : Enables panel74 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables100 : Enables panel100 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables23 : Enables panel23 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables49 : Enables panel49 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables75 : Enables panel75 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables101 : Enables panel101 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables24 : Enables panel24 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables50 : Enables panel50 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables76 : Enables panel76 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand3 : ∀ i ∈ Settlement.lane 3, Enables (venue 3 i) 16095 1626 :=
  morePanels (i:=b3_0) enables73 <|
  morePanels (i:=b3_1) enables99 <|
  morePanels (i:=b3_2) enables22 <|
  morePanels (i:=b3_3) enables48 <|
  morePanels (i:=b3_4) enables74 <|
  morePanels (i:=b3_5) enables100 <|
  morePanels (i:=b3_6) enables23 <|
  morePanels (i:=b3_7) enables49 <|
  morePanels (i:=b3_8) enables75 <|
  morePanels (i:=b3_9) enables101 <|
  morePanels (i:=b3_10) enables24 <|
  morePanels (i:=b3_11) enables50 <|
  morePanels (i:=b3_12) enables76 <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem enables102 : Enables panel102 10751 5505 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand4 : ∀ i ∈ Settlement.lane 4, Enables (venue 4 i) 10751 5505 :=
  morePanels (i:=b4_0) enables102 <|
  (by simp [Iris71.Certificate.Corridor.lane4])
end Iris71.Certificate.Corridor.Auction
end

section
set_option maxHeartbeats 3500000
set_option maxRecDepth 33000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

theorem bandService (h m : ℕ) (hi : h ≤ 5505) :
    5411000 ≤ (panel h m).mass ∧ ∃ cap, h ≤ cap ∧
      ∀ i ∈ Settlement.lane (band h m), Enables (venue (band h m) i) (panel h m).slope cap := by
  unfold Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs
  · exact ⟨by decide,1165,by omega,enablesBand0⟩
  · exact ⟨by decide,1165,by omega,enablesBand1⟩
  · exact ⟨by decide,1165,by omega,enablesBand2⟩
  · exact ⟨by decide,1626,by omega,enablesBand3⟩
  · exact ⟨by decide,5505,by omega,enablesBand4⟩
theorem Scene.service {g w t h m N rows i j} (s : Scene g w t h m N rows i j) :
    Service g w t N ((panel h m).cost h*1000) i j ((panel h m).slope/1000)
      (venue (band h m) i) := by
  obtain ⟨hm,c,hc,ready⟩ := bandService h m s.high
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hq := quoted_at hk s.sel.located.row
  have a := audited hk s.sel.located.row
  have v := ready i s.sel.located.row
  exact v.1.service (by have := s.low;omega) s.high hc s.data s.sel
    ⟨hq.ceiling,hq.sheet,hq.stop,a.1,a.2.1,a.2.2,v.2,hq.verified⟩ hm
end Atlas71.Physical.Mixed.Numeric
end
end
end
end

section
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {D : Certificate.Interval.Terms E}

/-- At a late time all samples are already attached to a child of dimension
    one or two, and a sample can be attached to only one child. -/
theorem Regular.late_sum (q : Regular N C i j g w Γ Δ cut) (P : Ideal R)
    (ht : value 900000 < closeTime i N C P) :
    ((fiber Δ (home N C i cut) P).card : ℚ) ≤
      ∑ A ∈ mine (kids Δ cut) (seating N C i) P, ((fiber Δ cut A).card : ℚ) := by
  let B := fiber Δ (home N C i cut) P
  let U := mine (kids Δ cut) (seating N C i) P
  have cov : ∀ z ∈ B, cut z ∈ U := by
    intro z hz
    obtain ⟨hv,he⟩ := fiber_mem.mp hz
    change seating N C i (cut z) = P at he
    have hu := (q.ok z hv).2.1
    have hd : dim (cut z) ≤ 2 := by
      by_contra! bad
      have h₀ := (seated N C i (cut z)).high3 (q.has z (q.sub hv)) (by omega)
      rw [he] at h₀
      exact ht.not_ge h₀
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem cut hv,hd⟩,he⟩
  have hsum := fiber_sum B cut cov
  apply hsum.ge.trans
  apply sum_le_sum
  intro A _
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hv,he⟩ := fiber_mem.mp hz
  exact fiber_mem.mpr ⟨(fiber_mem.mp hv).1,he⟩

def adjustedChild (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin)
    (Δ : Finset K) (cut : K → Ideal R) (A : Ideal R) :=
  max 0 ((((fiber Δ cut A).card : ℚ) - adjustment N C i A)/scale)

theorem Regular.family_size {lanes : List Bin} (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f lanes i j)
    (P : Ideal R) (hp : P ∈ sponsors N C i Δ cut)
    (ht : value 900000 < closeTime i N C P) :
    (postedRow N C i D Δ cut P).N ≤
      ∑ A ∈ mine (kids Δ cut) (seating N C i) P, adjustedChild N C i Δ cut A := by
  have hp' : 0 ≤ reserveAt E P := by
    by_cases hn : P = ⊥
    · simp [reserveAt,posted,hn]
    have h₀ := (q.sponsor hp hn).1
    have h₁ := firstProjection.actual_nn s.survey.scale.large h₀
    have h₂ := secondProjection.actual_nn s.survey.scale.large h₀
    simp only [reserveAt,posted,ite_eq_right hn]
    exact add_nonneg (mul_nonneg (by norm_num) h₁) (mul_nonneg (by norm_num) h₂)
  let U := mine (kids Δ cut) (seating N C i) P
  have h : (∑ A ∈ U, ((((fiber Δ cut A).card : ℚ)-adjustment N C i A)/scale)) ≤
      ∑ A ∈ U, adjustedChild N C i Δ cut A := sum_le_sum fun _ _ => le_max_right ..
  rw [← Finset.sum_div,sum_sub_distrib] at h
  apply max_le (sum_nonneg fun _ _ => le_max_left ..)
  apply le_trans _ h
  exact div_le_div_of_nonneg_right
    (sub_le_sub (q.late_sum P ht) ((le_add_of_nonneg_left hp').trans (le_max_right ..))) Frame.scale_pos.le

def ChildRates (p : Tariff) (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ)
    (Δ : Finset K) (cut : K → Ideal R) :=
  ∀ A ∈ kids Δ cut, ∀ r : ℚ, 0 < r → r ≤ closeTime i N C (seating N C i A) - value 215000 →
    p.receipt 0 r * adjustedChild N C i Δ cut A ≤ nodeDebit N C i E A

theorem Regular.base_charge (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j)
    (P : Ideal R) (hp : P ∈ sponsors N C i Δ cut)
    (p : Tariff) (fees : ChildRates p N C i E Δ cut) :
    p.Paid (postedRow N C i D Δ cut P) (fun _ => 0) := by
  intro r h
  have hi := q.family_size (D:=D) s P hp h.1
  by_cases hz : 0 ≤ p.receipt 0 r
  · apply le_trans (mul_le_mul_of_nonneg_left hi hz)
    rw [mul_sum]
    change _ ≤ ∑ A ∈ mine (kids Δ cut) (seating N C i) P, nodeDebit N C i E A
    apply sum_le_sum
    intro A ha
    obtain ⟨hA,he⟩ := mem_filter.mp ha
    apply fees A hA r h.2.1
    rw [he]
    exact h.2.2
  apply le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) (le_max_left ..))
  change 0 ≤ ∑ A ∈ mine (kids Δ cut) (seating N C i) P, nodeDebit N C i E A
  apply sum_nonneg
  intro A ha
  have hA := (mem_filter.mp ha).1
  exact firstProjection.pay_nn s.survey.scale.large (Dual.val_nn _) (q.children.nonneg A hA)
    (q.kid hA).2.2.2

end Iris71.Certificate.Corridor.Section
end
end
end

-- Source module RevisedOrigin
section
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {D : Certificate.Interval.Terms E}

open Iris71.Dual

theorem clock_eq (t : ℚ) : t-value 215000+Lines.gap = timeL t := by
  norm_num [timeL,lastAt,value,rat,Lines.gap]
  ring

theorem Regular.loss_eq (q : Regular N C i j g w Γ Δ cut) (J : Ideal R) :
    q.children.loss J = adjustment N C i J := by
  change (if rankKid J = 1 then surfaceLoss J else
    Lines.charge J (closeTime i N C (seating N C i J)-value 215000)) = _
  rw [Lines.charge,clock_eq]
  rfl

def Regular.batch {lanes : List Bin} (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f lanes i j) (hp : P ∈ sponsors N C i Δ cut) :
    Batch q.children g w Γ E (postedRow N C i D Δ cut P) where
  nodes := mine (kids Δ cut) (seating N C i) P
  some := fun _ hx => (mem_filter.mp hx).1
  fibre := fiber Δ cut
  subset := fun _ _ _ hz => q.sub (fiber_mem.mp hz).1
  onCurve := fun _ _ => q.toAssignment.fiber_on q.sub
  time := by
    intro J hJ
    change closeTime i N C (seating N C i J)-value 215000 = closeTime i N C P-value 215000
    rw [(mem_filter.mp hJ).2]
  count := by
    intro ht
    apply (q.family_size (D:=D) s P hp ht).trans
    apply sum_le_sum
    intro J _
    rw [Children.samples,q.loss_eq]
    exact le_rfl
  price := le_rfl
def Early (b : QuotePanel) (r : Entry) : Prop :=
  r.Q < val b.free.q*r.N → r.t < val b.stop →
    val b.sheet.law.tax.s * r.Q ≤ r.H ∧ Item b r ∧
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val (if r.family = .front then z.J else z.H) ∧ r.sJ ≤ val z.J ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C

end Iris71.Certificate.Corridor.Section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Early72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      0 < r.N → Early (venue (band h m) i) r

theorem field_of_early (f : Early72) : Field72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  intro _ _ _ P hp _ hn
  exact ⟨(q.batch (D:=plan.terms) s.sel hp).plain s.service,f s cut sel P hp hn⟩
end Atlas71.Physical.Mixed.Numeric
end
end
end

-- Source module RevisedControl
section
set_option autoImplicit false
/- AtlasFamily71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Projection
variable (p : Projection)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem W_positive : (0:ℚ) < p.W := by
  rw [p.W_expr]
  have := p.β_pos
  have := Dual.V_pos
  positivity
theorem inside (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 ≤ s) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hF : Clocked N p.π p.D (unitC C))
    (hP : Parent P axis) (ha : z+r ≤ age N C P)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b r)
    (hh : ∀ i ∈ U₀, P ≤ M i) :
    (∑ i ∈ U₀, p.payment E b r (M i) (d₀ i)) ≤ p.actual E axis P / (E*Dual.V) := by
  have hi := p.ind hP.prime hP.seeds
  have hd : dim (p.image P) = 2 := Nat.succ.inj ((p.dimension hP.prime hi).trans hP.size)
  have hz (i : ι) : baseTime z b (d₀ i) ≤ z := by unfold baseTime;split <;> linarith
  have he := hF.inside (W:=p.W) (a:=z+r) (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀)
    (z:=fun i => baseTime z b (d₀ i)) (low:=fun _ => childFloor (z+r) z s r)
    (g:=normal2 axis G C) p.W_positive (padded_good ..) (p.prime hP.prime hi) hd
    (by decide) (Fintype.card_fin _) (p.child_compare hn hp)
    (fun i h => p.site_child q hs (hp i h) (ht i h) (z+r))
    (by
      intro i h
      obtain ⟨Q,hQ⟩ := p.child_probe q (hp i h)
      exact ⟨_,Q,(p.weight_child hs (hp i h)).le,p.parent_mass q hP (hp i h) (hh i h) hQ⟩)
    (by
      intro i h j hj _
      apply (hz i).trans
      interval_cases j <;> simp [childFloor] <;> linarith)
    (by
      intro i h
      rw [p.height_eq hP.prime hi]
      exact ha) (fun i _ => (hz i).trans (by linarith))
  have hfix : (∑ i ∈ U₀, rise (z+r) (baseTime z b (d₀ i)) (childFloor (z+r) z s r)
      (p.cost E (M i) (d₀ i)) (d₀ i) 2) = ∑ i ∈ U₀, p.payment E b r (M i) (d₀ i) :=
    sum_congr rfl (fun i h => Pane.cash_eq hr (hp i h).small)
  rw [hfix,←p.weight_parent hs hP] at he
  exact (le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right (pow_pos hs.fac 2)).mp
    (le_of_mul_le_mul_right he (Pane.mass_positive hs axis))) p.W_positive)
end Projection
end Iris71.Geo
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {D : Certificate.Interval.Terms E}

open Iris71.Dual
/-- Each nonempty group of children is paid by the height of its common parent. -/
theorem Regular.control {lanes : List Bin} (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f lanes i j)
    (hp : P ∈ sponsors N C i Δ cut) (hne : P ≠ ⊥) {price : ℚ}
    (side : price ≤ Lines.V*E) :
    price * (postedRow N C i D Δ cut P).Q ≤ (postedRow N C i D Δ cut P).H := by
  let U := mine (kids Δ cut) (seating N C i) P
  let r := closeTime i N C P-value 215000
  have he := s.survey.scale.large
  have hu := (q.sponsor hp hne).1
  have ht (a : Ideal R) (ha : a ∈ U) : q.children.hours a = r := by
    change closeTime i N C (seating N C i a)-value 215000 = _
    rw [(mem_filter.mp ha).2]
  have hval (a : Ideal R) (ha : a ∈ U) : Child a (rankKid a) :=
    q.children.valid a (mem_filter.mp ha).1
  have hz : 0 ≤ r := by
    apply sub_nonneg.mpr
    rw [closeTime,ite_eq_right hne]
    exact le_max_left ..
  have hQ : (postedRow N C i D Δ cut P).Q =
      ∑ a ∈ U, firstProjection.payment E (value 170000) r a (rankKid a) := by
    apply sum_congr rfl
    intro a ha
    change firstProjection.payment E _ (q.children.hours a) a _ = _
    rw [ht a ha]
  have hH : (postedRow N C i D Δ cut P).H = firstProjection.actual E (isAxis P) P :=
    ite_eq_right hne
  rw [hQ,hH]
  rcases U.eq_empty_or_nonempty with ho|⟨a,ha⟩
  · rw [ho,sum_empty,mul_zero]
    exact firstProjection.actual_nn he hu
  have high : value 215000 + r ≤ age N C P := by
    have hx := q.kid (mem_filter.mp ha).1
    have hh := (seated N C i a).low q.time hx.1 hx.2.2.1
    rw [(mem_filter.mp ha).2,closeTime,ite_eq_right hne] at hh
    have h : value 215000 < value 900000 := by norm_num [value,rat]
    have hv := (lt_max_iff.mp hh).resolve_left h.not_gt
    unfold r
    rw [closeTime,ite_eq_right hne,max_eq_right (h.trans hv).le,add_sub_cancel]
  have hfee := firstProjection.inside (z:=value 215000) (s:=value j.gap)
    (b:=value 170000) (r:=r) (d₀:=rankKid) (M:=id) (U₀:=U) s.survey.weights s.survey.scale
    (val_nn _) (val_nn _) hz s.survey.left.clock hu high
    (fun u h v h' => q.children.separate u (mem_filter.mp h).1 v (mem_filter.mp h').1)
    hval (fun u h => by rw [←ht u h];exact q.children.later u (mem_filter.mp h).1)
    (fun u h => by rw [← (mem_filter.mp h).2];exact (seated N C i u).cover)
  have nn : 0 ≤ ∑ a ∈ U, firstProjection.payment E (value 170000) r a (rankKid a) :=
    sum_nonneg fun t ht => firstProjection.pay_nn he (val_nn _) hz (hval t ht)
  apply le_trans (mul_le_mul_of_nonneg_right side nn)
  change Dual.V*E*_ ≤ _
  rw [mul_comm Dual.V,mul_comm]
  exact (le_div_iff₀ (mul_pos he Dual.V_pos)).mp hfee

def PricedEarly (b : QuotePanel) (r : Entry) : Prop :=
  r.Q < val b.free.q*r.N → r.t < val b.stop →
    Item b r ∧
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val (if r.family = .front then z.J else z.H) ∧ r.sJ ≤ val z.J ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C

end Iris71.Certificate.Corridor.Section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Parents72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → 0 < r.N → PricedEarly (venue (band h m) i) r

theorem early_of_parents (f : Parents72) : Early72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  intro _ _ _ P hp _ hn cost stop
  obtain ⟨_,_,_,ready⟩ := bandService h m s.high
  have hside := (Sheets.frame (ready i s.sel.located.row).1.1).side
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hstop := (quoted_at hk s.sel.located.row).stop
  have hne : P ≠ ⊥ := by
    intro he
    change closeTime i N C P < value (venue (band h m) i).stop at stop
    rw [closeTime,if_pos he,hstop] at stop
    exact (lt_irrefl _ stop)
  exact ⟨q.control (D:=plan.terms) s.sel hp hne hside,f s cut sel P hp hne hn cost stop⟩
end Atlas71.Physical.Mixed.Numeric
end
end
end

-- Source module RevisedDeal
section
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {D : Certificate.Interval.Terms E}

open Iris71.Dual
variable {b : QuotePanel} {r : Entry} {v : Family}

/-- These are the local data that do not depend on the choice of family. -/
structure Measured (b : QuotePanel) (r : Entry) : Prop where
  start : val 215000 ≤ r.t
  stop : r.t ≤ val b.stop
  count : 0 ≤ r.N
  ceiling : r.N ≤ 265
  debit : 0 ≤ r.Q
  pay : r.Q ≤ rat 200 b.sheet.law.hi
  degree : 0 ≤ r.G
  height : 0 ≤ r.H
  other : 0 ≤ r.J
  low : r.G/2 ≤ r.H
  half : r.G/2 ≤ r.J
  plain : b.sheet.law.Paid r (fun _ => 0)

/-- Small groups need no single-parent motion estimate. -/
theorem Measured.minor (h : Measured b r) (a : b.well = true)
    (side : val b.sheet.law.tax.s * r.Q ≤ r.H) {kind : ℕ}
    (hk : kind = 1 ∨ kind = 2) (h₁ : kind = 1 → r.N ≤ val 6000000*r.H)
    (h₂ : kind = 2 → r.N ≤ val 3030000*r.J) :
    b.Assessed r := by
  have mem : kind ∈ kinds := by rcases hk with rfl|rfl <;> decide
  have hu : kind ≤ 3 := by omega
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a mem
  obtain ⟨h₀,ht,_,hc⟩ := QuotePanel.setup a
  refine Or.inr ⟨s,hs,fun _ => True,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg Dual.val h₀).le.trans h.start,
      h.stop.trans (congrArg Dual.val ht).ge,trivial,fun l => by omega,fun l => by omega⟩
  · intro i hi;omega
  · intro t _ ht;omega
  · intro t _ ht;omega
  · exact fun _ u => ⟨h.count,h.ceiling,u.after,h.pay,side,h.degree,h.height,h.other,h.half⟩
  intro t v y hw _
  simp only [Evaluated,if_pos hu]
  refine ⟨h.plain.local (w:=b.sheet.window t) hc h.count h.debit hw.before (fun _ => val_zero.le),
    ?_,fun hj => inverse_charge h.other (h₂ hj),?_⟩
  · intro hj
    exact inverse_charge h.height ((h₁ hj).trans
      (mul_le_mul_of_nonneg_right (val_le.mpr (le_max_left ..)) h.height))
  intro hx hy;omega

def CapsAt (b : QuotePanel) (r : Entry) : Prop :=
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val (if r.family = .front then z.J else z.H) ∧ r.sJ ≤ val z.J ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C


def AdmitGrade (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Entry) : Prop :=
  (r.g ≠ 0 → baseProjection.Screen D.g P ∧ D.g.f*r.g ≤ r.N) ∧
  (r.h ≠ 0 → firstProjection.lens.Screen D.h P ∧ D.h.f*r.h ≤ r.N)
def WithGrade (r : Entry) (v : Family) := {r with family := v}

def OpenGroup (b : QuotePanel) (r : Entry) : Prop :=
  r.Q < val b.free.q*r.N ∧ r.t < val b.stop ∧
  val 6000000*r.H < r.N ∧ val 3030000*r.J < r.N

def Offer (b : QuotePanel) (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Entry) :=
  ∃ v : Family, let y := WithGrade r v
    (y.family.useG → baseProjection.Screen D.g P) ∧
    (y.family.useH → firstProjection.lens.Screen D.h P) ∧
    Item b y ∧ CapsAt b y

theorem Measured.deal (h : Measured b r) (a : b.well = true)
    (l : Auction.Licensed b.sheet.book) (i : b.indexed = true)
    (side : r.t < val b.stop → val b.sheet.law.tax.s * r.Q ≤ r.H)
    (fg : D.g.f = 3/100) (fh : D.h.f = 303/10000)
    (handle : OpenGroup b r → Offer b D P r) :
    ∃ v : Family, AdmitGrade D P (WithGrade r v) ∧ b.Assessed (WithGrade r v) := by
  have base : AdmitGrade D P (WithGrade r .base) := by
    simp [AdmitGrade,WithGrade,Entry.g,Entry.h,Family.useG,Family.useH]
  have free (hh : val b.free.q*r.N ≤ r.Q) :
      b.Assessed (WithGrade r .base) :=
    Or.inl ⟨h.count,h.ceiling,h.stop,hh,(show 0 ≤ (0:ℚ) from le_rfl),le_rfl,h.height,h.other⟩
  rcases le_or_gt (val b.free.q*r.N) r.Q with cost|cost
  · exact ⟨.base,base,free cost⟩
  rcases h.stop.eq_or_lt with he|he
  · let z : Span := ⟨b.stop,b.stop,0,0,0,0,0,0⟩
    obtain ⟨_,_,hu,hc⟩ := QuotePanel.setup a
    have hv := h.plain.local (w:=z) (q:=0) hc h.count h.debit he.ge (fun _ => val_zero.le)
    rw [show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
    refine ⟨.base,base,free ?_⟩
    simp only [QuotePanel.free]
    exact hv
  have hm (v : Family) : Measured b (WithGrade r v) :=
    ⟨h.start,h.stop,h.count,h.ceiling,h.debit,h.pay,h.degree,h.height,h.other,h.low,h.half,h.plain⟩
  rcases le_or_gt r.N (val 6000000*r.H) with hf|hf
  · exact ⟨.base,base,(hm .base).minor a (side he) (kind:=1) (.inl rfl)
      (fun _ => hf) (by intro;omega)⟩
  rcases le_or_gt r.N (val 3030000*r.J) with hb|hb
  · exact ⟨.base,base,(hm .base).minor a (side he) (kind:=2) (.inr rfl)
      (by intro;omega) (fun _ => hb)⟩
  obtain ⟨v,hg,hh,it,caps⟩ := handle ⟨cost,he,hf,hb⟩
  refine ⟨v,⟨?_,?_⟩,it.assessed ⟨h.start,h.stop,h.count,h.ceiling,h.debit,h.pay,side he,
    h.degree,h.height,h.other,h.low,h.half,h.plain,caps⟩ a l i⟩
  · unfold Entry.g
    split
    · next h₀ =>
        intro _
        refine ⟨hg h₀,?_⟩
        rw [fg]
        change 3/100*r.G ≤ r.N
        norm_num [Dual.val,Dual.unit,rat] at hf
        linarith only [hf,h.low]
    exact fun h₀ => (h₀ rfl).elim
  unfold Entry.h
  split
  · next h₀ =>
      intro _
      refine ⟨hh h₀,?_⟩
      rw [fh]
      change 303/10000*r.H ≤ r.N
      norm_num [Dual.val,Dual.unit,rat] at hf
      linarith only [hf,h.height]
  exact fun h₀ => (h₀ rfl).elim

end Iris71.Certificate.Corridor.Section
end
end
end

-- Source module RevisedPool
section
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A : Ideal R} {E : ℚ}

open Iris71.Dual
variable {b : QuotePanel} {r : Entry} {D : Certificate.Interval.Terms E} {P : Ideal R}

theorem Regular.measured {lanes : List Bin} (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f lanes i j)
    (hn : 264940000000000000 = Γ.card) (hb : b.stop = i.stop)
    (hi : b.sheet.law.hi = i.hi) (hp : P ∈ sponsors N C i Δ cut)
    (srv : Service g w Γ N C i j E b) :
    Measured b (postedRow N C i D Δ cut P) := by
  let pick := choose N C i D Δ cut
  let row := postedRow N C i D Δ cut
  have he := s.survey.scale.large
  have reg := q.register E pick s.located.gap
  have hq (A : Ideal R) (_ : A ∈ sponsors N C i Δ cut) : 0 ≤ (row A).Q := by
    apply sum_nonneg
    intro a ha
    have ha' : a ∈ q.children.nodes := (mem_filter.mp ha).1
    exact firstProjection.pay_nn he (rat_nonneg _ _) (q.children.nonneg a ha') (q.children.valid a ha')
  have degree : 0 ≤ (row P).G ∧ (row P).G/2 ≤ (row P).H ∧ (row P).G/2 ≤ (row P).J := by
    by_cases h : P = ⊥
    · simp [row,postedRow,registerRow,h]
    have u := reg.parent P hp h
    simp only [row,postedRow,registerRow,ite_eq_right h]
    exact ⟨mul_nonneg (mult_pos he _).le (degreeG_nn u),first_half P _ he u,second_half P _ he u⟩
  have nh : 0 ≤ (row P).G/2 := div_nonneg degree.1 (by norm_num)
  refine ⟨reg.time P hp,?_,reg.samples P hp,?_,hq P hp,?_,degree.1,nh.trans degree.2.1,
    nh.trans degree.2.2,degree.2.1,degree.2.2,(q.batch (D:=D) s hp).plain srv⟩
  · rw [hb]; exact reg.stop P hp
  · refine (netSamples_le _ _).trans ?_
    have hc : (fiber Δ (home N C i cut) P).card ≤ 264940000000000000 :=
      (card_le_card (show fiber Δ (home N C i cut) P ⊆ Γ from
        fun z hz => q.sub (fiber_mem.mp hz).1)).trans_eq hn.symm
    have hc' := (Nat.cast_le (α:=ℚ)).mpr hc
    exact (div_le_div_of_nonneg_right hc' Frame.scale_pos.le).trans (by norm_num [Settlement.scale])
  rw [hi]
  exact (single_le_sum hq hp).trans ((q.credit_total E pick).le.trans (max_lt_iff.mp (q.children.bothList s)).1.le)

theorem Regular.negotiate (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j)
    (hn : 264940000000000000 = Γ.card) (hb : b.stop = i.stop)
    (hi : b.sheet.law.hi = i.hi) (ok : b.well = true) (hl : Auction.Licensed b.sheet.book)
    (ha : b.indexed = true) (srv : Service g w Γ N C i j E b)
    (side : val b.sheet.law.tax.s ≤ Lines.V*E) (fg : D.g.f = 3/100) (fh : D.h.f = 303/10000)
    (handle : ∀ P ∈ sponsors N C i Δ cut, P ≠ ⊥ →
      OpenGroup b (postedRow N C i D Δ cut P) → Offer b D P (postedRow N C i D Δ cut P)) :
    ∃ pick : Ideal R → Family, let row := registerRow N C i E Δ cut pick
      ActiveDirections D (sponsors N C i Δ cut) row ∧
      ∀ P ∈ sponsors N C i Δ cut, b.Assessed (row P) := by
  let row := postedRow N C i D Δ cut
  have each (P : Ideal R) : ∃ v : Family, P ∈ sponsors N C i Δ cut →
      let y := registerRow N C i E Δ cut (fun _ => v) P
      AdmitGrade D P y ∧ b.Assessed y := by
    by_cases hp : P ∈ sponsors N C i Δ cut
    · have meas := q.measured (D:=D) s hn hb hi hp srv
      have real : (row P).t < val b.stop → P ≠ ⊥ := by
        intro h he
        change closeTime i N C P < value b.stop at h
        rw [closeTime,if_pos he,hb] at h
        exact (lt_irrefl _ h).elim
      obtain ⟨v,hy⟩ := meas.deal (D:=D) (P:=P) ok hl ha
        (fun h => q.control (D:=D) s hp (real h) side) fg fh
        (fun o => handle P hp (real o.2.1) o)
      refine ⟨if P = ⊥ then .base else v,fun _ => ?_⟩
      by_cases he : P = ⊥
      · have last : (row P).t = val b.stop := by
          change closeTime i N C P = value b.stop
          rw [closeTime,if_pos he,hb]
        obtain ⟨_,_,hu,hc⟩ := QuotePanel.setup ok
        let z : Span := ⟨b.stop,b.stop,0,0,0,0,0,0⟩
        have hv := meas.plain.local (w:=z) (q:=0) hc meas.count meas.debit last.ge (fun _ => val_zero.le)
        rw [show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
        have equ : registerRow N C i E Δ cut (fun _ => if P = ⊥ then .base else v) P =
            WithGrade (row P) .base := by simp [row,registerRow,WithGrade,he,postedRow]
        dsimp only
        rw [equ]
        refine ⟨by simp [AdmitGrade,WithGrade,Entry.g,Entry.h,Family.useG,Family.useH],
          Or.inl ⟨meas.count,meas.ceiling,meas.stop,?_,le_rfl,le_rfl,meas.height,meas.other⟩⟩
        simp only [QuotePanel.free,WithGrade]
        exact hv
      have equ : registerRow N C i E Δ cut (fun _ => if P = ⊥ then .base else v) P =
          WithGrade (row P) v := by simp only [row,registerRow,WithGrade,ite_eq_right he,postedRow]
      dsimp only
      rw [equ]
      exact hy
    exact ⟨.base,fun h => (hp h).elim⟩
  choose pick spec using each
  exact ⟨pick,⟨fun P hp => (spec P hp).1.1,fun P hp => (spec P hp).1.2⟩,fun P hp => (spec P hp).2⟩
end Iris71.Certificate.Corridor.Section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Groups72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → OpenGroup (venue (band h m) i) r → Offer (venue (band h m) i) plan.terms P r

theorem fee_ratios (h m : ℕ) (hi : h ≤ 5505) :
    (pricing72 h m hi).terms.g.f = 3/100 ∧ (pricing72 h m hi).terms.h.f = 303/10000 := by
  exact (pricing72 h m hi).ratios

theorem group_allocated (f : Groups72) : Allocated72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  obtain ⟨_,_,_,ready⟩ := bandService h m s.high
  have hside := (Sheets.frame (ready i s.sel.located.row).1.1).side
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have bill := quoted_at hk s.sel.located.row
  have ok := audited hk s.sel.located.row
  have rates := fee_ratios h m s.high
  obtain ⟨pick,active,paid⟩ := q.negotiate (D:=plan.terms) s.sel s.count bill.stop bill.ceiling
    ok.1 ok.2.1 ok.2.2 s.service hside rates.1 rates.2 (f s cut sel)
  refine ⟨⟨Δ,rfl,pick,active,paid,?_⟩⟩
  intro src a ha hs
  have loc := s.sel.located
  have reg := q.register ((panel h m).slope/1000) pick loc.gap
  exact (plan.stamped i loc.row).receipt (plan.ordered i loc.row) plan.limits loc.row
    s.sel.survey loc src reg a ha hs
end Atlas71.Physical.Mixed.Numeric
end
end
end

-- Source module RevisedCatalog
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
variable {C J : Ideal R} {P : Phase} {b : K} {G : Decoders} {Γ t : Finset K}
variable {k : Bool} {h d w : ℕ} {D : ℚ}
section Curve
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E] {f : R →ₐ[Ω] E}
variable {E' : Type} [Field E'] [Algebra Ω E'] [Algebra (Generic 1) E']
variable [IsScalarTower Ω (Generic 1) E'] {g : R →ₐ[Ω] E'}
theorem Fibre.flat_price72 (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G b J Γ) (pk : Packet72 G b t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hp : 1 ≤ d) (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D)
    (hg : Fibre (projected k J) g) (hspan : lifted g d w = ⊤) :
    reciprocal (P.L*D) * Γ.card ≤ D*lineH J := by
  have h₀ := (Nat.cast_nonneg _).trans hD
  let n := max d w
  have hx : (n:ℚ) ≤ D := by
    rw [show n = max d w from rfl,Nat.cast_max]
    exact max_le hD (by linarith only [hw,h₀])
  have hs : lifted g n w = ⊤ :=
    top_unique (hspan.ge.trans (lifted_order (le_max_left _ _) le_rfl))
  have hw' : 88024*((if k then w else 0:ℕ) : ℚ) ≤ 28896*D := by
    split
    · exact hw
    simp only [Nat.cast_zero,mul_zero];positivity
  apply le_trans _ (mixed_frame_line hd hx hw')
  have hh : Chamber4 (flatCaps k n w) := flat_chamber k (le_max_right _ _)
  exact hf.weighted72 hd hu hz pk ht hΓ hn hh (hp.trans (le_max_left _ _))
    (ht.jet_lam hh ⟨rfl,Or.inl rfl⟩ hx hw') (frame_good ..) (frame_value f (flatCaps k n w))
    (hf.flat_span hg hs)
end Curve
theorem Reading.flat72 (q : Reading (projected k C) D) (hp : C.IsPrime) (hd : dim C = 2)
    (hi : seedIdeal C = ⊥) (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet72 G b t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hu : 101/100*D ≤ 3252) :
    (surfaceSheet C hd.le Γ.card).Span P (val 101000000*D) := by
  have hp' : (projected k C).IsPrime := hp.comap _
  have hd' := projected_dimension hp hd hi k
  have hi' := projected_seed hi k
  have hH' := (projected_J hp hd hi k).trans hH
  apply via_surface hp' hd' hi'
  intro E₀ _ _ _ _ _ f₀ hf₀
  obtain ⟨d,w,h₁,hD,hw,hz⟩ := q.basis E₀ f₀ hf₀
  rw [show val 101000000 = 101/100 by norm_num [val,Certificate.rat,unit]]
  have h₀ := (Nat.cast_nonneg d).trans hD
  apply sheet_span hd.le hL (by positivity) hu
  apply graph_aggregate72 hp hd hi hn hg pk ht hΓ (reciprocal_nn _) _ le_rfl
  · intro J hj hdJ hl hm hs hv hn' Γ' hsub hg'
    apply via_line hj hdJ hs
    intro E _ _ _ _ _ f hf
    have hj' : (projected k J).IsPrime := hj.comap _
    have hdJ' := projected_line hj hdJ hs k
    have hs' := projected_varies hs k
    apply via_line hj' hdJ' hs'
    intro F _ _ _ _ _ g hgp
    have hm' := projected_graph hm k
    rw [hgp.vanish,pEquation,map_sub,map_pow,sub_eq_zero] at hm'
    have hl' : projected k C ≤ projected k J := Ideal.comap_mono hl
    obtain ⟨d',w',he,hD',hw',hz'⟩ := hf₀.padded (δ:=101/100) (Or.inl rfl) hp' hd' hi' hz hD hw hH' hgp hj' hdJ' hs' hl' hm'
    exact (hf.flat_price72 hdJ.le hv hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hD' hw' hgp hz').trans
      (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn _) (lineN_nn hdJ.le)))
  have he : (1:ℚ) ≤ d := by exact_mod_cast h₁
  have hv : reciprocal (P.L*(101/100*D)) ≤ 10/89 := min_le_left _ _
  linarith only [hv,he,hD]
end Iris71.Geo
end
end

section
set_option maxHeartbeats 3600000
set_option maxRecDepth 23000
namespace Iris71.Plane
open Iris71.Dual
open Iris71.Certificate.Corridor.Auction
section
variable {x y j d t r G D : ℚ}

theorem pulse_bound (hG : 0 ≤ G) (hr : 0 < r) (h : 16 ≤ 5*G*r) (hj : j*r ≤ G) :
    j ≤ 5/16*G^2 := by
  apply le_of_mul_le_mul_right _ hr
  linarith only [hj,mul_le_mul_of_nonneg_left h hG]

theorem pulse_gap (hG : 0 ≤ G) (hx : θ*x ≤ G) (hD : 63/20*G ≤ D)
    (hj : j ≤ 5/16*G^2) (hc : (1-θ)*D ≤ x) : j+x^2 ≤ D*x+2*x := by
  have h₀ : 2*G ≤ x := by norm_num [θ] at hc; linarith only [hc,hD,hG]
  have h₁ : x ≤ 3047/1000*G := by norm_num [θ] at hx; linarith only [hx,hG]
  have h₂ : 0 ≤ x := by linarith only [h₀,hG]
  linarith only [hj,h₂,sq_nonneg G,mul_le_mul_of_nonneg_right hD h₂,
    mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_left h₁ hG]

theorem pulse_area (x y : ℚ) : area x y ≤ 1823/1000*(fee θ x y)^2 := by
  have h := area_square θ x y
  have hp := sq_nonneg (fee θ x y)
  norm_num [a,θ] at h hp ⊢
  linarith only [h,hp]

theorem pulse_cut (hxy : y ≤ x) (hy : 1 ≤ y) :
    area x y+x-y ≤ 13/5*(fee θ x y)^2 := by
  have hs := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hy)
  norm_num [area,fee,θ]
  linarith only [hs,sq_nonneg y,sq_nonneg (x-y),sq_nonneg (x-y-47/20*y)]

theorem pulse_first (hxy : y ≤ x) (hy : 1 ≤ y)
    (hb : 2 ≤ y ∨ y = 1 ∧ 4 ≤ x) : 1 ≤ 63/20*θ*(fee θ x y)/2 := by
  rcases hb with hb|hb
  · have h := slope.le_fee hxy
    norm_num [θ] at h ⊢
    linarith only [hb,h]
  norm_num [θ,fee]
  linarith only [hb.1,hb.2]

theorem pulse_small (h : Proper x y d t j) (hb : 2 ≤ y ∨ y = 1 ∧ 4 ≤ x)
    (hf : fee θ x y ≤ 47/20) :
    j+area x y ≤ 63/20*curveFee θ x y d t*fee θ x y+x+y := by
  have hp := pulse_first h.xy h.vertical hb
  have h₁ : 2*area x y-2*y ≤ 63/20*(fee θ x y)^2 := by
    rcases hb with hb|hb
    · have hu := pow_le_pow_left₀ ((show 0 ≤ y by linarith only [hb]).trans
        (slope.le_fee h.xy)) hf 2
      linarith only [hu,pulse_area x y,hb]
    rw [hb.1]
    norm_num [θ,fee,area]
    linarith only [sq_nonneg (28896/88024*x-(1+28896/88024)),
      sq_nonneg (x-1),sq_nonneg (28896/88024*x+1-28896/88024)]
  have h₂ : 0 ≤ area x y+x-y := by
    linarith only [area_le h.xy h.vertical,h.xy,h.vertical]
  unfold curveFee
  linarith only [h.cutoff,h.vertical,h.xy,h₁,
    mul_nonneg (sub_nonneg.mpr h.degree)
      (sub_nonneg.mpr (show area x y+x-y ≤ 63/20*(fee θ x y)^2 by
        linarith only [pulse_cut h.xy h.vertical,sq_nonneg (fee θ x y)])),
    mul_le_mul_of_nonneg_right hp h.excess]

theorem pulse_size (h : Proper x y d t j) (hb : 2 ≤ y ∨ y = 1 ∧ 4 ≤ x)
    (hg : curveFee θ x y d t ≤ G) (hj : j ≤ 5/16*G^2) :
    j+area x y ≤ 63/20*G*fee θ x y+x+y := by
  have hf := (h.large slope).trans hg
  have hn := h.vertical.trans h.xy
  have hf₀ : 0 ≤ fee θ x y := (show 0 ≤ y by linarith only [h.vertical]).trans (slope.le_fee h.xy)
  rcases le_total (fee θ x y) (47/20) with hu|hu
  · linarith only [pulse_small h hb hu,mul_le_mul_of_nonneg_right hg hf₀]
  rcases le_total G (4*fee θ x y) with hc|hc
  · linarith only [hj,pulse_area x y,mul_le_mul_of_nonneg_right hf hf₀,
      mul_le_mul_of_nonneg_left hc (hf₀.trans hf),mul_nonneg (hf₀.trans hf) hf₀,hn,h.vertical]
  have ht : 1 ≤ 13/5*θ*fee θ x y/2 := by
    norm_num [θ] at hu ⊢
    linarith only [hu]
  have h₀ : j ≤ 13/5*G*fee θ x y := by
    have hd : 0 ≤ d := by linarith only [h.degree]
    unfold curveFee at hg
    linarith only [h.cutoff,mul_le_mul_of_nonneg_left (pulse_cut h.xy h.vertical) hd,
      mul_le_mul_of_nonneg_right ht h.excess,mul_le_mul_of_nonneg_right hg hf₀]
  linarith only [h₀,pulse_area x y,mul_le_mul_of_nonneg_right hc hf₀,
    mul_nonneg (hf₀.trans hf) hf₀,hn,h.vertical]

theorem Proper.pulse (h : Proper x y d t j) (hb : 2 ≤ y ∨ y = 1 ∧ 4 ≤ x)
    (hr : 0 < r) (hj : j*r ≤ G) (hg : curveFee θ x y d t ≤ G) :
    Room θ x y j (jetAt G r) := by
  have hf := (h.large slope).trans hg
  have hu := (slope.le_fee h.xy).trans hf
  have hn : 0 ≤ G := by linarith only [hu,h.vertical]
  have hx : θ*x ≤ G := by
    unfold fee at hf
    norm_num [θ] at hf ⊢
    linarith only [hf,h.vertical]
  by_cases hc : 16 ≤ 5*G*r
  · have h₁ := jetAt_min hn r
    have h₂ := pulse_bound hn hr hc hj
    have h₃ := jetAt_fee hn r
    refine ⟨?_,by linarith only [hu,h₃],?_,pulse_gap hn hx h₁ h₂⟩
    · norm_num [θ] at hx
      linarith only [hx,hn,h₁]
    have h₄ : 0 ≤ fee θ x y :=
      (show 0 ≤ y by linarith only [h.vertical]).trans (slope.le_fee h.xy)
    linarith only [pulse_size h hb hg h₂,mul_le_mul_of_nonneg_right h₁ h₄]
  rw [jetAt,if_neg hc]
  exact h.room slope (hb.imp_right And.right) (hg.trans (jet_charge hn))
end

variable {θ x y j t r z D f G : ℚ}

/-- The degree bound is convex in the fee on [G/z,G]. Using both endpoints
    avoids charging the maximum vertical and horizontal cost simultaneously. -/
theorem envelope {m w : ℚ} (hm : 0 ≤ m) (hr : 0 < r) (hz : 0 < z)
    (hf : 0 ≤ f) (hf' : f ≤ G) (hu : G ≤ z*f)
    (hw : w ≤ m*f^2) (hj : j*r ≤ G)
    (h₁ : m*G+1/r ≤ D) (h₂ : m*G/z+z/r ≤ D) : j+w ≤ D*f := by
  have hg := hf.trans hf'
  have ha : 0 ≤ G/z := div_nonneg hg hz.le
  have hb : G/z ≤ f := (div_le_iff₀ hz).mpr (by rwa [mul_comm])
  have hc : j ≤ G/r := (le_div_iff₀ hr).mpr hj
  rcases le_total (m*(f+G)) D with h|h
  · have h₃ : m*(G/z+f) ≤ D := by
      apply le_trans _ h
      exact mul_le_mul_of_nonneg_left (add_le_add hb hf') hm
    have hg₀ := mul_le_mul_of_nonneg_right h₂ ha
    rw [add_mul, show m*G/z*(G/z) = m*(G/z)^2 by ring,
      show z/r*(G/z) = G/r by field_simp] at hg₀
    linarith only [hg₀,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h₃),hw,hc]
  have hg₁ := mul_le_mul_of_nonneg_right h₁ hg
  rw [add_mul,show 1/r*G = G/r by ring] at hg₁
  linarith only [hg₁,mul_nonneg (sub_nonneg.mpr hf') (sub_nonneg.mpr h),hw,hc]
theorem Slope.squareRoom (hθ : Slope θ) (hxy : y ≤ x) (hy : 1 ≤ y) (hr : 0 < r)
    (ht : 0 ≤ t) (ht' : t+x ≤ area x y)
    (hG : G = fee θ x y + θ*t/2)
    (hj : j*r ≤ G)
    (hz : 1 ≤ z) (hz' : θ*G ≤ 4*a θ*(z^2-z))
    (h₁ : G ≤ D*a θ ∨ (θ = Iris71.Dual.θ ∧ ∃ U : ℚ, G ≤ U ∧ 16 ≤ 5*U*r ∧ 63/20*U ≤ D))
    (h₂ : 2 ≤ D*r) (h₃ : 1/(2*a θ)*G+1/r ≤ D)
    (h₄ : 1/(2*a θ)*G/z+z/r ≤ D) :
    Room θ x y j D := by
  have hy₀ : 0 ≤ y := by linarith only [hy]
  have hx := hy₀.trans hxy
  have hf : 0 < fee θ x y := (show 0 < y by linarith only [hy]).trans_le (hθ.le_fee hxy)
  have hf' : fee θ x y ≤ G := by linarith only [hG,mul_nonneg hθ.pos.le ht]
  have hp := hf.trans_le hf'
  have hD : 0 ≤ D := by
    apply nonneg_of_mul_nonneg_left _ hr
    linarith only [h₂]
  have hp' : G ≤ D*θ := by
    rcases h₁ with h₁|⟨rfl,U,hu,_,hu'⟩
    · exact h₁.trans (mul_le_mul_of_nonneg_left hθ.a_le hD)
    norm_num [Iris71.Dual.θ]
    linarith only [hp,hu,hu']
  have hx' : θ*x ≤ G := by
    unfold fee at hf'
    linarith only [hf',mul_nonneg (sub_nonneg.mpr hθ.lt.le) hy₀]
  refine ⟨le_of_mul_le_mul_left (by linarith only [hx',hp']) hθ.pos,
    by linarith only [hp',hf',hθ.le_fee hxy],?_,?_⟩
  · have hgap : 4*a θ*(G-fee θ x y) ≤ θ*(fee θ x y)^2 := by
      have ht₁ : t ≤ area x y := by linarith only [ht',hx]
      rw [hG]
      linarith only [mul_le_mul_of_nonneg_left (area_square θ x y) hθ.pos.le,
        mul_le_mul_of_nonneg_left ht₁ (mul_nonneg hθ.pos.le hθ.ap.le)]
    have hz₁ := hθ.ratio hf hf' hgap hz hz'
    have hw : area x y ≤ 1/(2*a θ)*(fee θ x y)^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num) hθ.ap)]
      linarith only [area_square θ x y]
    have hu := envelope (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hθ.ap.le))
      hr (by linarith only [hz] : 0 < z) hf.le hf' hz₁ hw hj h₃ h₄
    linarith only [hu,hx,hy₀]
  · intro hsmall
    rcases h₁ with h₁|⟨rfl,U,hu,hc,hu'⟩
    case inr =>
      have hu₀ := hp.le.trans hu
      exact pulse_gap hu₀ (hx'.trans hu) hu' (pulse_bound hu₀ hr hc (hj.trans hu)) hsmall
    have hx' : θ*x ≤ D*a θ := hx'.trans h₁
    have hj₁ : j ≤ D*G/2 := by
      apply le_of_mul_le_mul_right _ hr
      linarith only [hj,mul_le_mul_of_nonneg_right h₂ hp.le]
    linarith only [hθ.central hsmall hx' hD,mul_le_mul_of_nonneg_left h₁ hD,hj₁,hx]
end Iris71.Plane
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual Iris71.Plane
variable {P : Phase} {C : Iris71.Dual.Sheet} {G x y j t r z : ℚ} {e : Entry}
theorem readInvariant (h : C.Reads P x y j)
    (hxy : y ≤ x) (hy : 1 ≤ y) (hr : 0 < r) (ht : 0 ≤ t)
    (ht' : t+x ≤ area x y) (hG : e.G = fee θ x y + θ*t/2)
    (hj : j*r ≤ e.G) (hg : e.G ≤ G)
    (hz : 1 ≤ z) (hz' : 1+val 119700000*G ≤ (2*z-1)^2) :
    C.Span P (val 101000000*inverseDegree G r z) := by
  have h₀ : 0 ≤ e.G := by
    linarith only [hG,hy,slope.le_fee hxy,mul_nonneg θ_pos.le ht]
  have h₁ := h₀.trans hg
  have h₂ : 1+θ*e.G/a θ ≤ (2*z-1)^2 := by
    apply le_trans _ hz'
    have h₃ : θ/a θ ≤ val 119700000 := by norm_num [a,θ,val,unit,Certificate.rat]
    rw [mul_comm θ, mul_div_assoc, mul_comm (val 119700000)]
    exact add_le_add le_rfl (mul_le_mul hg h₃ (div_nonneg θ_pos.le slope.ap.le) h₁)
  have hb : θ*e.G ≤ 4*a θ*(z^2-z) := by
    have hb := (slope.ratio_sqrt (by linarith only [hz] : 1 ≤ 2*z-1) h₂).2
    rwa [show (1+(2*z-1))/2=z by ring] at hb
  have hc : 1/(2*a θ)*e.G ≤ val 182300000*G := by
    apply mul_le_mul _ hg h₀ (val_nn _)
    norm_num [val,unit,Certificate.rat,a,θ]
  apply h
  apply slope.squareRoom hxy hy hr ht ht' hG hj hz hb
  · have hm : jetAt G r ≤ inverseDegree G r z :=
      (le_max_left _ _).trans (le_max_left _ _)
    by_cases hs : 16 ≤ 5*G*r
    · exact .inr ⟨rfl,G,hg,hs,(jetAt_min h₁ r).trans hm⟩
    rw [jetAt,if_neg hs] at hm
    exact .inl ((hg.trans (jet_charge h₁)).trans (mul_le_mul_of_nonneg_right hm slope.ap.le))
  · exact (div_le_iff₀ hr).mp ((le_max_right _ _).trans (le_max_left _ _))
  · exact (add_le_add hc (le_refl _)).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact (add_le_add (div_le_div_of_nonneg_right hc (by linarith only [hz] : 0 ≤ z)) (le_refl _)).trans
    ((le_max_right _ _).trans (le_max_right _ _))
end Iris71.Certificate.Corridor.Auction
end

section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Finset (univ sum_const card_univ)
local instance : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {C J Z₀ : Ideal R} {P : Phase} {b : K} {G : Decoders} {Γ t : Finset K}
variable {F : R} {D : ℚ}
structure Panel72 (C : Ideal R) (P : Phase) (G : Decoders) (b : K) (Γ : Finset K) : Prop where
  prime : C.IsPrime
  size : dim C = 2
  seeds : seedIdeal C = ⊥
  reverse : surfaceJ C ≤ 3490000
  small : surfaceN C < p7000
  samples : On G b C Γ
  packet : ∃ t h, Packet72 G b t h ∧ Tuning72 P h ∧ Γ ⊆ t
  weight : P.L ≤ 72936
  baseline : (surfaceSheet C size.le Γ.card).Span P 3252
theorem Panel72.flat (a : Panel72 C P G b Γ) {k : Bool} (qr : Reading (projected k C) D) :
    (surfaceSheet C a.size.le Γ.card).Span P (val 101000000*D) := by
  obtain ⟨t,h,pk,ht,hΓ⟩ := a.packet
  rcases le_total (101/100*D) 3252 with hu|hu
  · exact qr.flat72 a.prime a.size a.seeds a.reverse a.small a.samples pk ht hΓ a.weight hu
  apply a.baseline.mono
  rwa [show val 101000000 = 101/100 by norm_num [val,Certificate.rat,unit]]
theorem Panel72.reads (a : Panel72 C P G b Γ) (hp : Prime F) (hF : F ∈ C)
    (hw : MvPolynomial.degreeOf 2 F = 0) (hy : 0 < planeY F) :
    (surfaceSheet C a.size.le Γ.card).Reads P (planeX F) (planeY F)
      (surfaceN (projected true C)) := fun _ hr =>
  a.flat (plane_reading a.seeds hp hF hw hy hr)
theorem Panel72.scalar (a : Panel72 C P G b Γ) (hD : 1 ≤ D)
    (hn : surfaceN (projected false C) ≤ D+1) :
    (surfaceSheet C a.size.le Γ.card).Span P (val 101000000*D) :=
  a.flat (reading_value hD hn)

theorem WindowSurvey.surfaceCount {N : Net Ω (Fin 5)} {G C M : ℕ} {tab : Layers (val M)}
    {E z r : ℚ} {axis : Bool} {P J : Ideal R} (ss : WindowSurvey N G C E tab)
    (hp : Parent P axis) (hj : Surface J) (h₀ : 0 ≤ r) (ht : z+r ≤ age N C P)
    (hu : age N C J ≤ z) (he : P ≤ J) :
    surfaceN J * r ≤ multiplier axis E * degreeG P := by
  let π := generic slots Ω
  have hP := baseProjection.prime hp
  have hdim : dim (P.map π) = 0+1 := baseProjection.dim_eq hp
  have hp' := baseProjection.center hp
  have hJ := generic_prime slots hj.prime (independent_slots hj.seeds)
  have hd := generic_dimension slots hj.prime (independent_slots hj.seeds)
  rw [hj.size,Fintype.card_fin] at hd
  have hc : dim (J.map π) = 0 := by unfold π;omega
  have ht' : z+r ≤ height N π (Atlas71.Physical.factor C) (P.map π) := by
    change z+r ≤ height N baseProjection.π _ (baseProjection.image P)
    rw [height,hp'];exact ht
  have hu' : height N π (Atlas71.Physical.factor C) (J.map π) ≤ z := by
    rw [height,show (J.map π).comap π = J from hJ.2]; exact hu
  have q := ss.weights
  have hx := q.two (restricted slots Ω) hJ.1 (by rw [hJ.2];exact hj.light)
    (by rw [hJ.2,hj.size];decide) (r:=2) (n:=3) (by rw [hJ.2,hj.size];exact congrArg (·+2) hc) rfl
  rw [hJ.2,hj.size,show 3-2=1 by decide,pow_one] at hx
  obtain ⟨Q,hQ⟩ := hx
  have hr := hQ (P.map π) hP (Ideal.map_mono he)
    (by change dim ((baseProjection.image P).comap baseProjection.π) = _;rw [hp',hp.size,hdim]) (by omega)
  change ∀ a, NormalFloor ((baseProjection.image P).comap baseProjection.π) N.w
    (dim (P.map π)+2) a → (a:ℚ) ≤ Q.T.mass (dim (P.map π)) (P.map π) at hr
  rw [hp',hdim] at hr
  have hm := hr _ (q.floor hp)
  have hG : (0:ℚ) < G := ss.scale.ratio.symm ▸ mul_pos ss.scale.large (Nat.cast_pos.mpr ss.scale.pos)
  have hC := q.pos
  have h := ss.base.clock.single (U:=univ (α:=Unit)) (L:=fun _ => J.map π) (q:=fun _ => surfaceN J)
    (m:=C*C*G) (E:=baseBox) (n:=3) (padded_good ..) (padded_good ..)
    hP hdim (by push_cast;positivity) (Pane.mass_positive ss.scale axis).le h₀ ht'
    (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hc) (fun _ _ => ⟨Q,hm⟩)
    (fun _ _ => hu') (fun _ _ => hj.degree_base.symm)
  have h' := tuned_degree hp
  rw [deg,show dim (P.map (generic slots Ω)) = 0+1 from hdim] at h'
  apply count_cancel ss.scale
  simpa only [sum_const,card_univ,Fintype.card_unit,one_smul,List.replicate_zero] using
    h.trans_eq (congrArg (fun x : ℚ => x * ((C*C*G:ℕ):ℚ)) h')

end Iris71.Geo
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open MvPolynomial (aeval)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {s : K} {G : Decoders} {Γ t : Finset K} {h d w : ℕ}
variable {P : Phase} {D x : ℚ}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Fibre.slab_weighted72 (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (p : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hw : w ≤ d) (hp : 1 ≤ d)
    (hx : (((jetCeiling71 h):ℕ):ℚ)*d+122225*w ≤ x)
    (hspan : ∀ q, aeval (R:=Generic 1) (jet f (pick (d,w,0,w))) q ∈
      space (Generic 1) (jet f (pick (d,w,0,w))) (Quartz71.Census.Slice (d,w,0,w))) :
    reciprocal x * Γ.card ≤ ((d:ℚ)-w)*mixed J [axisU]+w*mixed J [frame 1 1] := by
  have hh : Chamber4 (d,w,0,w) := flat_chamber true hw
  have hx' : (lamMode1 178315 (131071+h) (d,w,0,w):ℚ) ≤ max 18720360 x := by
    apply (Koala7014.RevisedJet22J.lam_scale (s:=(d,w,0,w)) hw ht.low ht.high).trans
    apply max_le_max le_rfl
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hx
  have h₁ := hf.weighted72 hd hu hz p ht hΓ hn hh hp hx' (slab_good d w 0 0) (slab_value_mem f d w) hspan
  rw [slab_mixed (l:=[]) (by simp [ProperList]) hd hw] at h₁
  simpa only [Nat.cast_zero,zero_mul,add_zero] using h₁
theorem Fibre.flat_weighted72 (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (p : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hw : w ≤ d) (hp : 1 ≤ d)
    (hx : ((jetCeiling71 h:ℚ)+510)*d+59358*w ≤ x)
    (hspan : ∀ q, aeval (R:=Generic 1) (jet f (pick (d,w,0,w))) q ∈
      space (Generic 1) (jet f (pick (d,w,0,w))) (Quartz71.Census.Slice (d,w,0,w))) :
    reciprocal x * Γ.card ≤ ((d:ℚ)-w)*mixed J [axisU]+w*mixed J [frame 1 1] := by
  have hh : Chamber4 (d,w,0,w) := flat_chamber true hw
  have hx' : (lamMode1 178315 (131071+h) (d,w,0,w):ℚ) ≤ max 18720360 x := by
    exact (Koala7014.RevisedJet22J.lam_flat72 hw ht.high).trans (max_le_max le_rfl hx)
  have h₁ := hf.weighted72 hd hu hz p ht hΓ hn hh hp hx' (slab_good d w 0 0) (slab_value_mem f d w) hspan
  rw [slab_mixed (l:=[]) (by simp [ProperList]) hd hw] at h₁
  simpa only [Nat.cast_zero,zero_mul,add_zero] using h₁
theorem Fibre.value_weighted72 (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (p : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hd' : 1 ≤ d)
    (hx : (((jetCeiling71 h):ℕ):ℚ)*d ≤ x)
    (hs : (minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree ≤ d+1) :
    reciprocal x * Γ.card ≤ d*mixed J [axisU] := by
  have hy : jet f (pick (d,0,0,0)) = ![f (MvPolynomial.X 0),0,0] := by simp [jet,pick]
  have hh := hf.slab_weighted72 hd hu hz p ht hΓ hn (Nat.zero_le _) hd'
    (x:=x) (by simpa using hx) (by rw [hy];exact scalar_caps hs)
  simpa only [Nat.cast_zero,zero_mul,add_zero,sub_zero] using hh
theorem scalar_line72 (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (hu : Nonconstant J 0) (hz : On G s J Γ) (p : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hD : lineN J ≤ D) :
    reciprocal (P.L*D)*Γ.card ≤ D*lineH J := by
  have h₀ := (lineN_pos hp hd hs).trans hD
  have h₁ : 1 ≤ ⌊D⌋₊ := Nat.le_floor (by simpa using h₀)
  have h₂ := Nat.floor_le (by linarith only [h₀] : 0 ≤ D)
  apply via_line hp hd hs
  intro E _ _ _ _ _ f hf
  have hx : (((jetCeiling71 h):ℕ):ℚ)*⌊D⌋₊ ≤ P.L*D := by
    have h₃ : (jetCeiling71 h) ≤ P.L := (jetCeiling71_le_jetFrame72 h).trans ht.jet
    exact mul_le_mul (Nat.cast_le.mpr h₃) h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hf.degree] at hD
  have h₄ := Nat.le_floor hD
  have hh := hf.value_weighted72 hd.le hu hz p ht hΓ hn h₁ hx
    ((minpoly.natDegree_le _).trans (h₄.trans (Nat.le_succ _)))
  exact hh.trans (mul_le_mul h₂ (value_le hd.le)
    (mixed_nonneg (l:=[axisU]) (by simpa [ProperList] using axisU_good) hd.le)
    (by linarith only [h₀]))
end Iris71.Geo
end
end

section
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Dual
open Plane Census
variable {x g h a₁ b H n N j : ℚ} {P : Phase}
theorem away_cost72 (hg : 1 ≤ g) (hu : awayDegree g ≤ 3252) (hh : g/2 ≤ h)
    (ha : a₁ ≤ 1000000) (hb : 2*a θ*b ≤ 4*Certificate.Corridor.Auction.Lines.B*h) (hH : 0 ≤ H) (hn : 0 ≤ n)
    (hx : 0 ≤ x) (hd : x*awayDegree g ≤ reciprocal (P.L*awayDegree g)) (ht : x*(8*h) ≤ 1)
    (hc : N ≤ (g+1)/θ*H+(p*b+a₁)*n) :
    x*N ≤ awayRate x*H+(p*Certificate.Corridor.Auction.Lines.B+x)*n := by
  have h₁ : p*b+a₁ ≤ 8*h*p*Certificate.Corridor.Auction.Lines.B := by
    norm_num [a,θ,Certificate.Corridor.Auction.Lines.B,p] at hb ⊢
    linarith only [hg,hh,hb,ha]
  have h₂ : x*(p*b+a₁) ≤ p*Certificate.Corridor.Auction.Lines.B+x := by
    linarith only [hx,mul_le_mul_of_nonneg_left h₁ hx,
      mul_le_mul_of_nonneg_right ht (mul_nonneg p_pos.le Certificate.Corridor.Auction.Sheets.B_pos.le)]
  linarith only [mul_le_mul_of_nonneg_left hc hx,
    mul_le_mul_of_nonneg_right (away_slope hg hu hx hd) hH,mul_le_mul_of_nonneg_right h₂ hn]
end Iris71.Dual
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Census
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ C : Ideal R} {F Q N D : R} {d a b : ℕ} {P : Phase}
variable {s : K} {G : Decoders} {Γ : Finset K} {z : Entry} {x : ℚ}
theorem Panel72.away (c : Panel72 C P G s Γ) (q : PlaneLaw Z₀ F d)
    (hd : dim Z₀ = 3) (hg : degreeG Z₀ ≤ z.G) (hh : z.G/2 ≤ z.H)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hn : Q ∉ C)
    (hQ : ∀ v ∈ Γ, MvPolynomial.aeval (point G s v) Q = 0)
    (ha : (a:ℚ) ≤ 1000000) (hb : 2*Plane.a θ*b ≤ 4*Certificate.Corridor.Auction.Lines.B*z.H)
    (hc : 57/10000*surfaceN C ≤ z.G) :
    Certificate.Corridor.Auction.Sheets.Card.PlaneCharge (surfaceSheet C c.size.le Γ.card) P (val 101000000*(z.G/θ)) z.H := by
  have h₁ := (q.one_le hd u.vertical).trans hg
  rcases le_total (awayDegree z.G) 3252 with hD|hD
  · obtain ⟨t,h,pk,ht,hΓ⟩ := c.packet
    intro x hx h₀ h₂
    have hy := away_low (P:=P) h₁ hx h₀
    have hz := mul_nonneg p_pos.le Certificate.Corridor.Auction.Sheets.B_pos.le
    have hu := graph_aggregate72 c.prime c.size c.seeds c.small c.samples pk ht hΓ hx hy
      (show x ≤ p*Certificate.Corridor.Auction.Lines.B+x from le_add_of_nonneg_left hz)
    have ht' : x*Γ.card ≤ awayRate x*(p7000*surfaceH C+surfaceJ C)+(p*Certificate.Corridor.Auction.Lines.B+x)*surfaceN C := by
      apply hu
      intro J hj hdJ hl he hs hv hn' Γ' hsub hg'
      by_cases hm : Q ∈ J
      · have ha₀ := q.accident hd hg u c.prime c.size hn hj hdJ hl hs he hm
        have hcost := scalar_line72 hj hdJ hs hv hg' pk ht (hsub.trans hΓ) hn'
          (away_accident h₁ ha (surfaceN_nn c.size.le) hc c.reverse ha₀)
        exact (away_scalar h₁ hD c.weight (lineH_nn hdJ.le) (Nat.cast_nonneg _) hx h₀ hcost).trans
          (le_add_of_nonneg_right (mul_nonneg (add_nonneg hz hx) (lineN_nn hdJ.le)))
      exact away_cost72 h₁ hD hh ha hb (lineH_nn hdJ.le) (lineN_nn hdJ.le) hx h₀ h₂
        (q.away hd hg u hj hdJ hs he hm hg' (fun v hv => hQ v (hsub hv)))
    apply sheet_after c.size.le hx (mul_nonneg p_pos.le (Certificate.Corridor.Auction.Sheets.mass_nn (surfaceSheet C c.size.le Γ.card)))
    rw [p_eq] at ht'
    change _ ≤ p*(surfaceH C+Certificate.Corridor.Auction.Lines.B*surfaceN C)+x*(surfaceN C+800000*surfaceJ C)
    have h₃ : awayRate x ≤ 1 := min_le_left _ _
    have h₄ : awayRate x ≤ 800000*x := min_le_right _ _
    linarith only [ht',mul_le_mul_of_nonneg_right h₃ (mul_nonneg p_pos.le (surfaceH_nn c.size.le)),
      mul_le_mul_of_nonneg_right h₄ (surfaceJ_nn c.size.le)]
  exact Certificate.Corridor.Auction.Sheets.charge (c.baseline.mono hD) (lt_of_lt_of_le (by norm_num) (away_one h₁))
end Iris71.Geo
end
end

noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Plane
set_option maxHeartbeats 3100000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
variable {Z₀ C : Ideal R} {F Q N D : R} {d a b : ℕ} {P : Phase}
variable {s : K} {G : Decoders} {Γ : Finset K} {z : Entry}
theorem Panel72.on_low (c : Panel72 C P G s Γ) (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) (hle : Z₀ ≤ C)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hn : Q ∉ Z₀) (hm : Q ∈ C)
    (hg : degreeG Z₀ ≤ z.G) (hy : planeY F = 1) (hx : planeX F ≤ 6) :
    ∀ g ≥ z.G, (surfaceSheet C c.size.le Γ.card).Span P (val 101000000*lowDegree g) := by
  have hj := projected_N c.prime c.size c.seeds false
  have hh := q.proper hp hd hi u hn c.prime c.size hle hm hj
  have hG := (q.exactG hd).ge.trans hg
  rw [hy,Nat.cast_one] at hh hG
  have h₁ : 1 ≤ surfaceN (projected false C) := by
    apply via_surface (show (projected false C).IsPrime from c.prime.comap _)
      (projected_dimension c.prime c.size c.seeds false) (projected_seed c.seeds false)
    intro E _ _ _ _ _ f hf
    rw [hf.degree]
    exact_mod_cast (finrank_pos (R:=Generic 2) (M:=E))
  intro g hg'
  have h₀ : 0 ≤ g := by have ha := q.one_le hd u.vertical; linarith only [ha,hg,hg']
  have hi' := hh.low_degree slope (by exact_mod_cast hx) (hG.trans hg')
  exact (c.scalar h₁ (le_add_of_nonneg_right zero_le_one)).mono
    (mul_le_mul_of_nonneg_left (hi'.trans (low_charge h₀)) (val_nn _))
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
set_option maxHeartbeats 3300000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ E r : ℚ} {g : Decoders} {w : K} {t Γ : Finset K}
variable {e : Dual.Entry} {c : Children N C i j}

theorem Batch.panel (u : Batch c g w t E e) (s : Selection N G C E L f (Settlement.lane laneNo) i j)
    (ok : Qualified p E height) (hh : h ≤ height) (lo : 1004 ≤ h) (hi : h ≤ 5505)
    (pk : Packet72 g w t h) (fit : Fitted p i base E) (hM : 5411000 ≤ M)
    (hj : J ∈ u.nodes) (hd : c.dim J = 1) (ht : value 900000 < e.t) :
    Panel72 J p.sheet.law.phase g w (u.fibre J) := by
  have h₀ := c.valid J (u.some hj)
  rw [hd] at h₀
  have hp : Surface J := (h₀.resolve_left (by simp)).2
  obtain ⟨hf,hm,h₁,h₂,h₃⟩ := ok
  have hjc := jetCeiling71_mono hh
  have hjFrame := jetFrame72_mono hh
  have tune : Tuning72 p.sheet.law.phase h := ⟨lo,hi,by omega,by omega,by omega⟩
  have frame := Sheets.frame hf
  have he : i.hi ≤ 8420 := fit.1.symm.trans_le (hm.trans (by decide))
  have hz := u.time J hj
  obtain ⟨hH,hn⟩ := Sheets.sizes s c (u.some hj) hd hp he frame.slope ht hz
  have cart := Sheets.cartesian s c (u.some hj) hd hp he hM ht hz pk tune frame (u.subset J hj) (u.onCurve J hj)
  refine ⟨hp.prime,hp.size,hp.seeds,hH,hn,u.onCurve J hj,⟨t,h,pk,tune,u.subset J hj⟩,frame.bound,?_⟩
  apply cart.1.mono
  rw [show Dual.val 101000000 = 101/100 by norm_num [Dual.val,rat,Dual.unit]]
  exact cartesian_size72 frame.slope ht

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
set_option maxHeartbeats 3300000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ E r : ℚ} {g : Decoders} {w : K} {t Γ : Finset K}
variable {e : Dual.Entry} {c : Children N C i j}

structure Screen (u : Batch c g w t E e) (p : QuotePanel) : Prop where
  service : Service g w t N C i j E p
  frame : Sheets.Frame p.sheet.law.phase E
  panel : ∀ J ∈ u.nodes, c.dim J = 1 → value 900000 < e.t →
    Panel72 J p.sheet.law.phase g w (u.fibre J)
  positive : 0 < e.G
  half : e.G/2 ≤ e.H

theorem Screen.project {u : Batch c g w t E e} (a : Screen u p)
    (d : ℚ → ℚ) (hd : ∀ r, OpenAt e r → 0 < d r)
    (read : ∀ J ∈ u.nodes, c.dim J = 1 → ∀ r, OpenAt e r →
      ∀ π : Panel72 J p.sheet.law.phase g w (u.fibre J),
      Sheets.Card.PlaneCharge (surfaceSheet J π.size.le (u.fibre J).card)
        p.sheet.law.phase (value 101000000*d r) e.H) :
    p.sheet.law.Projected e d := by
  intro cap hc
  apply u.paid a.service
  intro J hj hd' r hr
  have π := a.panel J hj hd' hr.1
  have hx : 0 < e.H := (div_pos a.positive (by norm_num : (0:ℚ) < 2)).trans_le a.half
  have hu : Sheets.Card.PlaneCharge (surfaceSheet J π.size.le (u.fibre J).card)
      p.sheet.law.phase (value 101000000*d r) cap := by
    intro x hn hq hb
    exact read J hj hd' r hr π x hn hq ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℚ) ≤ 8)) hn).trans hb)
  have hq := Sheets.Card.PlaneCharge.bound hu a.frame hr
    (mul_pos (Dual.val_pos (by decide)) (hd r hr)) (hx.trans_le hc)
  unfold Sheets.Card.q at hq
  unfold Children.samples Children.loss Children.pay
  rw [hd',if_pos rfl,u.time J hj]
  change _ ≤ (e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/Sheets.norm E)
  rw [←mul_div_assoc]
  exact hq

theorem Screen.span {u : Batch c g w t E e} (a : Screen u p)
    (d : ℚ → ℚ) (hd : ∀ r, OpenAt e r → 0 < d r)
    (read : ∀ J ∈ u.nodes, c.dim J = 1 → ∀ r, OpenAt e r →
      ∀ π : Panel72 J p.sheet.law.phase g w (u.fibre J),
        (surfaceSheet J π.size.le (u.fibre J).card).Span p.sheet.law.phase (value 101000000*d r)) :
    p.sheet.law.Projected e d := by
  apply a.project d hd
  intro J hj h r hr π
  exact Sheets.charge (read J hj h r hr π) (mul_pos (Dual.val_pos (by decide)) (hd r hr))

structure Incident (u : Batch c g w t E e) (N : Net Ω (Fin 5)) (G C M : ℕ)
    (P : Ideal R) (L : Layers (value M)) : Prop where
  survey : WindowSurvey N G C E L
  parent : Parent P false
  pos : 0 < e.G
  degree : degreeG P = e.G
  through : ∀ J ∈ u.nodes, P ≤ J
  reaches : ∀ r, OpenAt e r → value 215000+r ≤ age N C P
variable {u : Batch c g w t E e} {P : Ideal R} {F Q U D : R} {d a b : ℕ}

theorem Incident.bound (v : Incident u N G C M P L) (hj : J ∈ u.nodes) (hd : c.dim J = 1)
    (hr : OpenAt e r) : surfaceN J*r ≤ e.G := by
  have h := c.valid J (u.some hj)
  rw [hd] at h
  have hs : Surface J := (h.resolve_left (by simp)).2
  have hu := (c.later J (u.some hj)).1
  rw [hd] at hu
  exact (v.survey.surfaceCount v.parent hs hr.2.1.le (v.reaches r hr) hu (v.through J hj)).trans_eq
    ((one_mul _).trans v.degree)

def FixedGraph (P : Ideal R) : Prop :=
  ∃ (F Q U D : R) (d a b : ℕ), PlaneLaw P F d ∧
    PolarData Q U D (planeX F) (planeY F) a b ∧ Q ∈ P ∧ D ∉ P

theorem Incident.large (v : Incident u N G C M P L) (s : Screen u p)
    (fg : FixedGraph P) : p.sheet.law.Large e := by
  obtain ⟨F,Q,U,D,d,a,b,q,hp,hz,hn⟩ := fg
  have ht := q.invariant_price v.parent.prime v.parent.size v.parent.seeds hp hz hn
  have hG := v.degree.symm.trans (q.exactG v.parent.size)
  rw [q.degree_one v.parent.prime v.parent.size hp hz hn,Nat.cast_one,one_mul] at ht
  rw [Plane.curveFee,q.degree_one v.parent.prime v.parent.size hp hz hn,Nat.cast_one,one_mul] at hG
  intro x hx z hz' hz''
  apply s.span
  · intro r _
    exact (jetAt_pos (v.pos.trans_le hx) r).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  intro J hj h r hr π
  have r₀ := π.reads q.prime (v.through J hj q.mem) q.free hp.vertical
  have h₁ := (mul_le_mul_of_nonneg_right (projected_N π.prime π.size π.seeds true) hr.2.1.le).trans
    (v.bound hj h hr)
  exact readInvariant r₀ (by exact_mod_cast q.xy) (by exact_mod_cast hp.vertical) hr.2.1
    (jetExcess_nn v.parent.size) (by linarith only [ht]) hG h₁ hx hz' hz''

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Flow Iris71.Dual
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ E r : ℚ} {g : Decoders} {w : K} {t Γ : Finset K}
variable {e : Dual.Entry} {c : Children N C i j}
variable {u : Batch c g w t E e} {P : Ideal R} {F Q U D : R} {d a b : ℕ}

structure Widths (P : Ideal R) (e : Entry) : Prop where
  view : dim (planeIdeal P) = 3
  first : degreeI P ≤ 4*Lines.B*e.H
  second : degreeJ P ≤ 4*Lines.A*e.J
  reverse : e.J ≤ 1500

theorem Incident.narrow (v : Incident u N G C M P L) (r : Widths P e) (q : PlaneLaw P F d) :
    (planeA F : ℚ) ≤ 1000000 ∧ 2*Plane.a θ*planeB F ≤ 4*Lines.B*e.H := by
  have hd : (1:ℚ) ≤ d := by exact_mod_cast q.pos
  have hp : 0 < 2*θ-θ^2 := by norm_num [θ]
  constructor
  · have ht := (q.lowerJ v.parent.prime v.parent.size r.view).trans r.second
    have h₂ := mul_le_mul_of_nonneg_left r.reverse (show 0 ≤ 4*Lines.A by norm_num [Lines.A])
    have h₃ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg (planeA F)) hd) hp.le
    have h₄ := (h₃.trans ht).trans h₂
    norm_num [θ,Lines.A] at h₄
    linarith only [h₄]
  rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a; ring]
  exact (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg (planeB F)) hd) hp.le).trans
    ((q.lowerI v.parent.prime v.parent.size r.view).trans r.first)

theorem Incident.outside (v : Incident u N G C M P L) (s : Screen u p)
    (hw : Widths P e) (q : PlaneLaw P F d) (a : Flow.Probe P F Q U D)
    (hj : J ∈ u.nodes) (hd : c.dim J = 1) (hr : OpenAt e r)
    (π : Panel72 J p.sheet.law.phase g w (u.fibre J)) (hn : Q ∉ J) :
    Sheets.Card.PlaneCharge (surfaceSheet J π.size.le (u.fibre J).card)
      p.sheet.law.phase (value 101000000*(e.G/θ)) e.H := by
  obtain ⟨ha,hb⟩ := v.narrow hw q
  apply π.away q v.parent.size v.degree.le s.half a.polar hn _ ha hb
  · rw [mul_comm]
    apply v.bound hj hd
    refine ⟨hr.1,by norm_num,?_⟩
    have h₁ := hr.1
    norm_num [Dual.val,unit,rat] at h₁ ⊢
    linarith only [h₁]
  intro z hz
  exact a.eval q.free _ _ _ (π.samples z hz _ (v.through J hj q.mem))

theorem Sheets.Card.PlaneCharge.widen {B : Sheets.Card} {φ : Phase} {x y z : ℚ}
    (h : Sheets.Card.PlaneCharge B φ x z) (hd : x ≤ y) :
    Sheets.Card.PlaneCharge B φ y z := by
  intro a ha hh ht
  exact h a ha ((mul_le_mul_of_nonneg_left hd ha).trans
    (hh.trans (reciprocal_anti (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))))) ht

theorem Incident.low (v : Incident u N G C M P L) (s : Screen u p)
    (hw : Widths P e) (q : PlaneLaw P F d) (a : Flow.Probe P F Q U D) (hn : Q ∉ P)
    (hy : planeY F = 1) (hx : planeX F ≤ 6) :
    ∀ x ≥ e.G, p.sheet.law.Projected e (fun _ => lowDegree x) := by
  intro x hg
  apply s.project _ (fun _ _ => lowDegree_pos _)
  intro J hj hd r hr π
  by_cases hm : Q ∈ J
  · have h₀ := π.on_low q v.parent.prime v.parent.size v.parent.seeds
      (v.through J hj) a.polar hn hm v.degree.le hy hx x hg
    exact Sheets.charge h₀ (mul_pos (val_pos (by decide)) (lowDegree_pos _))
  apply Sheets.Card.PlaneCharge.widen (v.outside s hw q a hj hd hr π hm)
  apply mul_le_mul_of_nonneg_left _ (val_nn _)
  exact (div_le_div_of_nonneg_right (by linarith only [v.pos,hg] : e.G ≤ 2*x) θ_pos.le).trans
    (low_charge (v.pos.le.trans hg))

theorem Incident.high (v : Incident u N G C M P L) (s : Screen u p)
    (hw : Widths P e) (q : PlaneLaw P F d) (a : Flow.Probe P F Q U D) (hn : Q ∉ P)
    (hb : 2 ≤ planeY F ∨ 4 ≤ planeX F) :
    ∀ x ≥ e.G, p.sheet.law.Projected e (jetAt x) := by
  intro x hg
  have hp := jetAt_pos (v.pos.trans_le hg)
  apply s.project _ (fun u _ => hp u)
  intro J hj hd r hr π
  by_cases hm : Q ∈ J
  · have he := q.proper v.parent.prime v.parent.size v.parent.seeds a.polar hn π.prime π.size
      (v.through J hj) hm (projected_N π.prime π.size π.seeds true)
    have h₀ := π.reads q.prime (v.through J hj q.mem) q.free a.polar.vertical
    have hh : 2 ≤ planeY F ∨ planeY F = 1 ∧ 4 ≤ planeX F := by
      have := a.polar.vertical
      omega
    have h₁ := (mul_le_mul_of_nonneg_right (projected_N π.prime π.size π.seeds true) hr.2.1.le).trans
      ((v.bound hj hd hr).trans hg)
    exact Sheets.charge (h₀ _ (he.pulse (by exact_mod_cast hh) hr.2.1 h₁
      ((q.exactG v.parent.size).ge.trans (v.degree.le.trans hg))))
      (mul_pos (val_pos (by decide)) (hp r))
  apply Sheets.Card.PlaneCharge.widen (v.outside s hw q a hj hd hr π hm)
  apply mul_le_mul_of_nonneg_left _ (val_nn _)
  apply (div_le_iff₀ θ_pos).mpr
  exact hg.trans (jetAt_fee (v.pos.le.trans hg) r)

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Flow Iris71.Dual
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ E r : ℚ} {g : Decoders} {w : K} {t Γ : Finset K}
variable {e : Dual.Entry} {c : Children N C i j}
variable {u : Batch c g w t E e} {P : Ideal R} {F Q U D : R} {d a b : ℕ}

theorem Incident.flatValue (v : Incident u N G C M P L) (s : Screen u p)
    (q : PlaneLaw P F d) (hy : planeY F = 0) (he : 1 ≤ e.G) :
    ∀ x ≥ e.G, p.sheet.law.Projected e (jetAt x) := by
  have hx := (q.fee_le v.parent.size).trans v.degree.le
  rw [Plane.fee,hy,Nat.cast_zero,mul_zero,add_zero] at hx
  have h₁ : (planeX F:ℚ) ≤ e.G/θ := (le_div_iff₀ θ_pos).mpr (by rwa [mul_comm])
  have h₂ : 1 ≤ e.G/θ := (le_div_iff₀ θ_pos).mpr (by unfold θ;linarith only [he])
  intro x hg
  have hp := jetAt_pos (v.pos.trans_le hg)
  apply s.span _ (fun u _ => hp u)
  intro J hj hd r hr π
  have hn := scalar_small π.prime π.size π.seeds q.prime (v.through J hj q.mem) q.free hy
  apply (π.scalar h₂ (hn.trans (h₁.trans (le_add_of_nonneg_right zero_le_one)))).mono
  apply mul_le_mul_of_nonneg_left _ (val_nn _)
  apply (div_le_iff₀ θ_pos).mpr
  exact hg.trans (jetAt_fee (v.pos.le.trans hg) r)

theorem Incident.polar (v : Incident u N G C M P L)
    (hw : Widths P e) (q : PlaneLaw P F d) (hn : ¬ FixedGraph P) (hy : 0 < planeY F)
    (half : e.G/2 ≤ e.J) : ∃ Q U D, Flow.Probe P F Q U D ∧ Q ∉ P := by
  have hq : (planeY F:ℚ) ≤ e.G :=
    (slope.le_fee (by exact_mod_cast q.xy)).trans ((q.fee_le v.parent.size).trans v.degree.le)
  have hl : (planeY F:ℚ) < p7000 := by
    apply lt_of_le_of_lt hq
    norm_num [p7000]
    linarith only [hq,half,hw.reverse]
  obtain ⟨Q,U,D,a⟩ := Flow.probe q hy (by exact_mod_cast hl)
  exact ⟨Q,U,D,a,fun hz => hn ⟨F,Q,U,D,d,_,_,q,a.polar,hz,a.regular hz⟩⟩

structure CurveCase (p : Tariff) (e : Entry) (P : Ideal R) (k : ℕ) : Prop where
  ordinary : isAxis P = false
  view : dim (planeIdeal P) = 3
  first : 9 ≤ k
  last : k ≤ 14
  kind : e.family = face k
  minDegree : Dual.val 15000000 ≤ e.G
  low : k ≤ 11 → ∀ x ≥ e.G, e.G/2 + p.tax.lowRate k x * e.N ≤ e.H
  cheap : k = 9 → e.N ≤ Dual.val 417619641
  plane : k = 12 → ∀ x ≥ e.G, e.G/2 + p.tax.highRate x * e.N ≤ e.H
  graph : k = 13 → 0 < p.tax.g₁ ∧
    ∀ x ≥ e.G, ∀ z ≥ e.H-e.G/2, e.G/2 + (1 / p.tax.graphCost x z) * e.N ≤ e.H
  dormant : k = 14 → p.Sleeping e
  minor : k ≤ 11 → ∃ F d, PlaneLaw P F d ∧ ParentProbe P F ∧ planeY F = 1 ∧ planeX F ≤ 6
  major : k = 12 → ∃ F d, PlaneLaw P F d ∧ ((planeY F = 0 ∧ 1 ≤ e.G) ∨
    (ParentProbe P F ∧ 0 < planeY F ∧ (2 ≤ planeY F ∨ 4 ≤ planeX F)))
  fixed : 13 ≤ k → FixedGraph P

theorem CurveCase.profile {k : ℕ} (b : CurveCase p.sheet.law e P k)
    (v : Incident u N G C M P L) (s : Screen u p) (hw : Widths P e)
    (half : e.G/2 ≤ e.J) : Profile p.sheet.law e k := by
  refine ⟨b.first,b.last,b.kind,b.minDegree,b.low,b.cheap,b.plane,b.graph,b.dormant,?_,?_,?_⟩
  · intro hk
    obtain ⟨F,d,q,hn,hy,hx⟩ := b.minor hk
    obtain ⟨Q,U,D,a,ha⟩ := hn (by omega)
    exact v.low s hw q a ha hy hx
  · intro hk
    obtain ⟨F,d,q,⟨hy,hh⟩|⟨hn,hy,hb⟩⟩ := b.major hk
    · exact v.flatValue s q hy hh
    obtain ⟨Q,U,D,a,ha⟩ := hn hy
    exact v.high s hw q a ha hb
  exact fun hk => v.large s (b.fixed hk)

inductive ParentCase (p : QuotePanel) (e : Dual.Entry) (P : Ideal R) : Prop where
  | small (hs : Small p.sheet.law.phase e)
  | curve {k : ℕ} (hp : CurveCase p.sheet.law e P k)
  | axis {k x : ℕ} (hk : 4 ≤ k) (hu : k ≤ 7)
      (route : Path p.sheet.book x (firstTag k))
      (bound : PricedAxis p.sheet.law (p.sheet.book x) e)
end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {N : Net Ω (Fin 5)} {C G M k f θ h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {p : QuotePanel}
variable {v : Dual.Family} {D : Certificate.Interval.Terms E}
variable {base : Scheme} {top : ℕ}

def _root_.Iris71.Certificate.Corridor.Auction.Batch.graded {e : Dual.Entry}
    {c : Children N C i j} (u : Batch c g w Γ E e) (v : Dual.Family) :
    Batch c g w Γ E (WithGrade e v) :=
  ⟨u.nodes,u.some,u.fibre,u.subset,u.onCurve,u.time,u.count,u.price⟩

theorem Regular.projection_limits (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (z : Limits M k D) (hp : P ∈ sponsors N C i Δ cut) :
    let e := postedRow N C i D Δ cut P
    e.H ≤ 1460 ∧ e.J ≤ 1460 ∧ e.G ≤ 2920 := by
  let pick := choose N C i D Δ cut
  let r := postedRow N C i D Δ cut
  have reg := q.register E pick s.located.gap
  have h := reg.outer s.survey s.located.valid firstProjection Dual.Entry.H s.survey.left
    reg.first (fun P hp he => (reg.idle P hp he).2.1)
  have a := reg.outer s.survey s.located.valid secondProjection Dual.Entry.J s.survey.right
    reg.second (fun P hp he => (reg.idle P hp he).2.2)
  have small : (r P).H ≤ 1460 :=
    (single_le_sum h.nonneg hp).trans (z.bound s.located.row h reg.stop)
  refine ⟨small,(single_le_sum a.nonneg hp).trans (z.bound s.located.row a reg.stop),?_⟩
  have hh : (r P).G/2 ≤ (r P).H := by
    by_cases he : P = ⊥
    · simp [r,postedRow,registerRow,he]
    simp only [r,postedRow,registerRow,ite_eq_right he]
    exact first_half P _ s.survey.scale.large (reg.parent P hp he)
  change (r P).G ≤ 2920
  linarith only [hh,small]

theorem Regular.parentItem (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (Settlement.lane k) i j) (hp : P ∈ sponsors N C i Δ cut) (hn : P ≠ ⊥)
    (ok : Qualified p E top) (hh : h ≤ top) (lo : 1004 ≤ h) (hi : h ≤ 5505)
    (pk : Packet72 g w Γ h) (fit : Fitted p i base E) (hM : 5411000 ≤ M)
    (cz : Limits M k D)
    (a : ParentCase p (WithGrade (postedRow N C i D Δ cut P) v) P) :
    Item p (WithGrade (postedRow N C i D Δ cut P) v) := by
  cases a with
  | small hs => exact .small hs
  | axis hk hu route bound => exact .axis hk hu route bound
  | @curve k b =>
    let e := WithGrade (postedRow N C i D Δ cut P) v
    let B := (q.batch (D:=D) s hp).graded v
    have ep : 0 < e.G := (Dual.val_pos (by decide : 0 < 15000000)).trans_le b.minDegree
    have he := s.survey.scale.large
    have par := (q.sponsor hp hn).1
    rw [b.ordinary] at par
    have hdeg : degreeG P = e.G := by
      simp [e,WithGrade,postedRow,registerRow,hn,b.ordinary,multiplier]
    have hs : Screen B p := ⟨ok.service lo hi hh pk s fit hM,Sheets.frame ok.1,
      fun J hj hd => B.panel s ok hh lo hi pk fit hM hj hd,ep,by
        simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
        exact first_half P _ he par⟩
    have hv : Incident B N G C M P L := by
      refine ⟨s.survey,par,ep,hdeg,?_,?_⟩
      · intro J hj
        exact ((mem_filter.mp hj).2 : seating N C i J = P) ▸ (seated N C i J).cover
      intro r hr
      have hlo : value 215000 < closeTime i N C P :=
        (show value 215000 < value 900000 by norm_num [value,rat]).trans hr.1
      have ht : r ≤ closeTime i N C P - value 215000 := hr.2.2
      rw [closeTime,if_neg hn] at hlo ht
      rcases lt_max_iff.mp hlo with u|u
      · exact (lt_irrefl _ u).elim
      rw [max_eq_right u.le] at ht
      linarith only [ht]
    have hw : Widths P e := by
      refine ⟨b.view,?_,?_,((q.projection_limits s cz hp).2.1.trans (by norm_num))⟩
      · simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
        change degreeI P ≤ 4*Lines.B*(1*(degreeG P/2 + degreeI P/(4*Lines.B)))
        rw [one_mul,mul_add,mul_div_cancel₀ _ (show 4*Lines.B ≠ 0 by norm_num [Lines.B])]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num [Lines.B])
          (div_nonneg (degreeG_nn par) (by norm_num)))
      · simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
        change degreeJ P ≤ 4*Lines.A*(1*(degreeG P/2 + degreeJ P/(4*Lines.A)))
        rw [one_mul,mul_add,mul_div_cancel₀ _ (show 4*Lines.A ≠ 0 by norm_num [Lines.A])]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num [Lines.A])
          (div_nonneg (degreeG_nn par) (by norm_num)))
    apply Item.curve (b.profile hv hs hw _)
    simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
    exact second_half P _ he par

end Iris71.Certificate.Corridor.Section
end

section
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A : Ideal R} {E : ℚ}

open Iris71.Dual
variable {b : QuotePanel} {r : Entry} {D : Certificate.Interval.Terms E} {P : Ideal R}

def Classified (b : QuotePanel) (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Entry) :=
  ∃ v : Family, let y := WithGrade r v
    (y.family.useG → baseProjection.Screen D.g P) ∧
    (y.family.useH → firstProjection.lens.Screen D.h P) ∧
    ParentCase b y P ∧ CapsAt b y

end Iris71.Certificate.Corridor.Section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Catalog72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → OpenGroup (venue (band h m) i) r → Classified (venue (band h m) i) plan.terms P r

theorem classified_groups (f : Catalog72) : Groups72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  obtain ⟨hm,c,hc,ready⟩ := bandService h m s.high
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hq := quoted_at hk s.sel.located.row
  have a := audited hk s.sel.located.row
  have u := ready i s.sel.located.row
  intro _ _ _ P hp _ hn ho
  obtain ⟨v,hg,hh,hd,hb⟩ := f s cut sel P hp hn ho
  refine ⟨v,hg,hh,?_,hb⟩
  exact q.parentItem s.sel hp hn u.1 hc (by have := s.low;omega) s.high s.data
    ⟨hq.ceiling,hq.sheet,hq.stop,a.1,a.2.1,a.2.2,u.2,hq.verified⟩ hm plan.limits hd
end Atlas71.Physical.Mixed.Numeric
end
end
end

-- Source module RevisedGates
section
set_option autoImplicit false
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (Family)
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
variable {E : ℚ} {D : Certificate.Interval.Terms E}

theorem first_new (F : R) : firstProjection.rate F =
    3/4*intrinsic F + planeB F*88024/(4*276800) := by
  rw [Projection.rate,seed_wt]
  change 3/4 * intrinsic F + (planeB F:ℚ)*88024 / (4*((276799:ℕ)+1:ℚ)) = _
  norm_num

theorem first_grows (F : R) : firstPane.rate F ≤ firstProjection.rate F := by
  rw [first_new,first_eq]
  apply add_le_add le_rfl
  rw [show (planeB F:ℚ) / (4*Dual.B) = (planeB F:ℚ) * (1/(4*Dual.B)) by ring,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num [Dual.B]) (Nat.cast_nonneg _)

def Admissible72 (v : Family) (P : Ideal R) : Prop :=
  match v with
  | .full => Classified .full P
  | .front => Classified .front P
  | .weak => ∃ F d, PlaneLaw P F d ∧ 1 ≤ planeY F ∧ 5 ≤ planeX F ∧ 1 ≤ planeB F
  | _ => True

def Gates72 (D : Certificate.Interval.Terms E) : Prop :=
  D.g.Y = weakTop ∧ D.h.Y = 3389035031273/1149396914400

theorem Admissible72.directions {v : Family} (f : Admissible72 v P) (b : Gates72 D) :
    (v.useG → baseProjection.Screen D.g P) ∧
    (v.useH → firstProjection.lens.Screen D.h P) := by
  have ha : D.h.Y ≤ halfTop := by rw [b.2];norm_num [halfTop]
  cases v with
  | full =>
    change Classified .full P at f
    rcases f with h|⟨F,d,q,h⟩
    · contradiction
    exact ⟨fun _ => ⟨F,d,q,b.1.le.trans (full_weak.trans h)⟩,
      fun _ => ⟨F,d,q,(ha.trans (top_half (l:=firstPane) h)).trans (first_grows F)⟩⟩
  | weak =>
    obtain ⟨F,d,q,hy,hx,hb⟩ := f
    have h : weakTop ≤ intrinsic F := by
      rw [q.intrinsic_eq,weakTop,Dual.V]
      have hu : (1:ℚ) ≤ planeY F := by exact_mod_cast hy
      have hv : (5:ℚ) ≤ planeX F := by exact_mod_cast hx
      linarith only [hu,hv]
    refine ⟨fun _ => ⟨F,d,q,b.1.le.trans h⟩,fun _ => ⟨F,d,q,?_⟩⟩
    change D.h.Y ≤ firstProjection.rate F
    rw [first_new,b.2]
    have hp : (1:ℚ) ≤ planeB F := by exact_mod_cast hb
    unfold weakTop at h
    linarith only [h,hp]
  | front =>
    change Classified .front P at f
    rcases f with h|⟨F,d,q,h⟩
    · contradiction
    exact ⟨by simp [Family.useG],fun _ => ⟨F,d,q,(ha.trans h).trans (first_grows F)⟩⟩
  | back => simp [Family.useH,Family.useG]
  | base => simp [Family.useH,Family.useG]
end Iris71.Geo

namespace Atlas71.Physical.Mixed.Numeric
open Iris71.Geo Iris71.Certificate
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Shape72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → OpenGroup (venue (band h m) i) r →
      ∃ v : Dual.Family, let y := WithGrade r v
        Admissible72 v P ∧ ParentCase (venue (band h m) i) y P ∧ CapsAt (venue (band h m) i) y

theorem shaped (s : Shape72) : Catalog72 := by
  intro g w t h m N rows i j b cut sel _ _ _ P hp _ hn ho
  obtain ⟨v,hv,c,l⟩ := s b cut sel P hp hn ho
  have good : Gates72 (pricing72 h m b.high).terms := (pricing72 h m b.high).gates
  have pass := hv.directions good
  exact ⟨v,pass.1,pass.2,c,l⟩

end Atlas71.Physical.Mixed.Numeric
end
end

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Atlas71 Atlas71.Multi Koala73.Geometry Module Submodule
open scoped Classical

private theorem second_le {U V : ℕ → ℤ} {a b : ℤ} {u : ℕ}
    (hu : ∀ m ≥ u, (U (m+1+1)-U (m+1))-(U (m+1)-U m) = a)
    (hv : ∀ m ≥ u, (V (m+1+1)-V (m+1))-(V (m+1)-V m) = b)
    (h : ∀ m, U m ≤ V m) : a ≤ b := by
  by_contra! hba
  have hstep (j : ℕ) :
      V (u+j+1) - V (u+j) + j ≤
        V (u+1) - V u - (U (u+1) - U u) + (U (u+j+1) - U (u+j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₀ := hu (u+j) (by omega)
      have h₁ := hv (u+j) (by omega)
      rw [← Nat.add_assoc]
      omega
  let t := (V (u+1) - V u - (U (u+1) - U u)).toNat+1
  have hg (k : ℕ) : V (u+t+k)-U (u+t+k)+k ≤ V (u+t)-U (u+t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hstep (t+k)
      rw [← Nat.add_assoc] at hh ⊢
      have ht : V (u+1) - V u - (U (u+1) - U u) < (t:ℤ) := by unfold t; omega
      omega
  let k := (V (u+t)-U (u+t)).toNat+1
  have hh := hg k
  have he := h (u+t+k)
  have hk : V (u+t)-U (u+t) < (k:ℤ) := by unfold k; omega
  omega

variable {K σ : Type} [Field K] [Infinite K] [Finite σ]
variable {J : Ideal (MvPolynomial σ K)} {f : MvPolynomial σ K}
variable {A B : Submodule K (MvPolynomial σ K)}

private theorem second_eq (ha : Good A) (hd : dim J ≤ 2) :
    ∃ r : ℕ, ∀ i ≥ r, ∀ j ≥ r,
      let g₀ := fun n : ℕ => col J ((standard σ K)^i * A^n)
      (g₀ (j+1+1)-g₀ (j+1))-(g₀ (j+1)-g₀ j) = symbol J [A,A] := by
  obtain ⟨r,hr⟩ := on_pair (l:=[A,A]) (I:=J) (standard_ample σ K)
    (standard_good σ K) ha (fun _ h => .inr (by simpa using h)) hd
  refine ⟨r,fun i hi j hj => ?_⟩
  simpa only [Multi.cell,moves,Multi.move,pow_succ,mul_assoc] using hr i j hi hj

theorem Clear.square (h : Clear J f A B) (hp : J.IsPrime) (hd : dim J ≤ 2)
    (hn : f ∉ J) (ha : Good A) (hb : Good B) :
    mixed J [A,A] ≤ mixed J [B,B] := by
  obtain ⟨a,h₁⟩ := second_eq ha hd
  obtain ⟨b,h₂⟩ := second_eq hb hd
  let i := a+b
  have hi : a ≤ i := Nat.le_add_right _ _
  have hj : b ≤ i := Nat.le_add_left _ _
  have hh (j : ℕ) : col J ((standard σ K)^i * A^j) ≤ col J ((standard σ K)^i * B^j) := by
    have he := (Clear.ident J ((standard σ K)^i)).mul (h.pow j)
    rw [one_mul] at he
    exact he.bound hp (by simpa using mt (hp.mem_of_pow_mem (n:=j)) hn)
      (((standard_good _ _).pow _).mul (hb.pow _))
  have ht := second_le (u:=i) (U:=fun j => col J ((standard σ K)^i * A^j))
    (V:=fun j => col J ((standard σ K)^i * B^j))
    (a:=symbol J [A,A]) (b:=symbol J [B,B])
    (fun m hm => h₁ i hi m (hi.trans hm)) (fun m hm => h₂ i hj m (hj.trans hm)) hh
  unfold mixed
  exact_mod_cast ht
end Iris71.Height

namespace Iris71.Geo.Weak
open Atlas71 Atlas71.Multi Koala73.Geometry Module Submodule Iris71.Height
open scoped Classical
variable {P : Ideal R} {D : R} {A B : System}

theorem clear_pair (hp : P.IsPrime) (hd : dim P = 3) (hi : seedIdeal P = ⊥)
    (ha : Good A) (hb : Good B) (hn : D ∉ P) (hc : Clear P D A B) :
    mixed P [A,A,S] ≤ mixed P [B,B,S] := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hs := independent_slotsS hp (seed_first hi)
  have he (A₀ : System) (hx : Good A₀) :
      mixed P [A₀,A₀,S] =
      mixed (P.map (generic slotsS Ω)) [liftSystem (Generic 1) (generic slotsS Ω) A₀,
        liftSystem (Generic 1) (generic slotsS Ω) A₀] := by
    rw [← Flow.rotate3 hd.le S_good hx hx, pane_proj directions_slotsS hp hs
      (repeat_pair hx hx) (by simp [hd])] <;> rfl
  rw [he A ha,he B hb]
  obtain ⟨hj,hc'⟩ := generic_prime slotsS hp hs
  have hJ := generic_dimension slotsS hp hs
  rw [Fintype.card_fin,hd] at hJ
  have hn' : generic slotsS Ω D ∉ P.map (generic slotsS Ω) := by
    intro hv
    apply hn
    rw [← hc']
    exact hv
  exact (hc.lift (E:=Generic 1) (generic slotsS Ω)).square hj (by omega) hn'
    (ha.change_system _ _) (hb.change_system _ _)
end Iris71.Geo.Weak
end
end

section
set_option maxHeartbeats 4800000
set_option maxRecDepth 42000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Weak
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
open Iris71.Geo.Flow Iris71.Geo.Ruling Iris71.Dual
open MvPolynomial (degreeOf pderiv degreeOf_add_le pderiv_eq_zero_of_notMem_vars mem_vars_iff_degreeOf_ne_zero)
open scoped Classical
variable {P P' : Ideal R} {F F' B : R} {H H' : Raw} {d : ℕ} {axis : Bool}
local notation "U" => axisU
local notation "B₀" => frame 1 1

private theorem graph_le (v : Graph P H) (v' : Graph P' H')
    (hb : Prime B) (hd : degreeOf 2 B = 0) (h : B ∈ P) (h' : B ∈ P') : P ≤ P' := by
  have h₁ : B ∣ includeRaw H :=
    ((hb.irreducible.dvd_iff.mp ((v.test B hd).mp h)).resolve_left
      (fun ht => v.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v.main ht))).dvd
  have h₂ : B ∣ includeRaw H' :=
    ((hb.irreducible.dvd_iff.mp ((v'.test B hd).mp h')).resolve_left
      (fun ht => v'.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v'.main ht))).dvd
  have hm : includeRaw H ∈ P' := P'.mem_of_dvd h₁ h'
  have hl : includeRaw (Flow.move H) ∈ P' := by
    have ht := v'.tangent (f:=H) hm
    rw [Motor.turn,pderiv_eq_zero_of_notMem_vars (fun h => mem_vars_iff_degreeOf_ne_zero.mp h v.free),mul_zero,sub_zero] at ht
    change includeRaw (Flow.slope H' * move H) ∈ P' at ht
    rw [map_mul] at ht
    exact (v'.prime.mem_or_mem ht).resolve_left v'.live
  have hd' : degreeOf 2 (includeRaw (Flow.slope H)) = 0 := by
    rw [raw_var,Flow.slope,two_mul]
    have hz : degreeOf 2 (pderiv 1 H) ≤ 0 := (deriv_degree _ _ _).trans v.free.le
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le hz hz))
  have hn : includeRaw (Flow.slope H) ∉ P' :=
    fun hs => v.live (P.mem_of_dvd (h₂.trans ((v'.test _ hd').mp hs)) h)
  intro f hf
  obtain ⟨n,a,b,hf'⟩ := v.eliminate hf
  have hs : f * includeRaw (Flow.slope H) ^ n ∈ P' := by
    rw [← map_pow,hf']
    exact P'.add_mem (P'.mul_mem_left _ hl) (P'.mul_mem_left _ hm)
  exact (v'.prime.mem_or_mem hs).resolve_right fun hs' => hn (v'.prime.mem_of_pow_mem n hs')

theorem graph_unique (v : Graph P H) (v' : Graph P' H')
    (hb : Prime B) (hd : degreeOf 2 B = 0) (h : B ∈ P) (h' : B ∈ P') : P = P' :=
  le_antisymm (graph_le v v' hb hd h h') (graph_le v' v hb hd h' h)
theorem graph_G (hp : Parent P axis) (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F ≤ 5) : degreeG P ≤ 297/100 := by
  have h₁ := q.invariant_price hp.prime hp.size hp.seeds
    ((v.lift.fits q.free).polar q.xy hy.ge) v.graph.law v.graph.live
  have hd := q.degree_one hp.prime hp.size ((v.lift.fits q.free).polar q.xy hy.ge) v.graph.law v.graph.live
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hx
  rw [q.exactG hp.size]
  norm_num [Plane.curveFee,Plane.fee,Plane.area,θ,hy,hd] at h₁ ⊢
  linarith only [h₁,hx']

private def box (r s a b : ℕ) := U^r * (slab 4 0 a b * B₀^2)^s
variable {r s : ℕ}
private theorem box_good (r s a b : ℕ) : Good (box r s a b) :=
  (axisU_good.pow r).mul (((slab_good 4 0 a b).mul ((frame_good 1 1).pow 2)).pow s)

private theorem box_pair (hp : Parent P axis) {C : System} (hc : Good C)
    (hr : (r:ℚ) = 59128) (hs : (s:ℚ) = 14448) (a b : ℕ) :
    Ruling.pair P (box r s a b) C =
      116920*Ruling.pair P U C + 28896*Ruling.pair P B₀ C +
        14448*b*Ruling.pair P T C := by
  have hl := repeat_pair hc S_good
  have hz := pair_seed hp hc
  unfold Ruling.pair at hz ⊢
  rw [box,mixed_mul hl hp.size.le (axisU_good.pow _) (((slab_good ..).mul ((frame_good ..).pow _)).pow _),
    mixed_pow hl hp.size.le axisU_good,
    mixed_pow hl hp.size.le ((slab_good ..).mul ((frame_good ..).pow _)),
    mixed_mul hl hp.size.le (slab_good ..) ((frame_good ..).pow _),
    mixed_pow hl hp.size.le (frame_good ..),slab_mixed hl hp.size.le (by decide : 0 ≤ 4),hz,hr,hs]
  norm_num <;> ring

private theorem box_square (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F 1) (hy : planeY F = 1) (hx : planeX F = 5)
    (hr : (r:ℚ) = 59128) (hs : (s:ℚ) = 14448) :
    Ruling.pair P (box r s (planeA F) (planeB F)) (box r s (planeA F) (planeB F)) =
      15145433856*planeB F := by
  have hu : Ruling.pair P U U = 0 := pair_zero hp (MvPolynomial.X 0)
  have ht : Ruling.pair P T T = 0 := by
    rw [pair_other hp.size T_good,seeds_right hp.prime hp.size hp.seeds]
  have hz : Ruling.pair P U B₀ = Ruling.pair P B₀ B₀ := (plane_widths hp.prime hp.size hv).1
  have hb : Ruling.pair P B₀ B₀ = 1*(planeB F:ℚ) := by simpa only [Ruling.pair,Nat.cast_one] using q.first
  have htu : Ruling.pair P T U = 1 := by
    rw [pair_other hp.size axisU_good,axisU,q.value,hy]
    norm_num
  have htv : Ruling.pair P T B₀ = 5 := by
    rw [pair_other hp.size (frame_good ..),q.total,hx]
    norm_num
  have hh := box_good r s (planeA F) (planeB F)
  rw [box_pair hp hh hr hs,pair_flip hp.size axisU_good hh,pair_flip hp.size (frame_good ..) hh,
    pair_flip hp.size T_good hh,box_pair hp axisU_good hr hs,box_pair hp (frame_good ..) hr hs,box_pair hp T_good hr hs,
    pair_flip hp.size (frame_good ..) axisU_good,pair_flip hp.size axisU_good T_good,
    pair_flip hp.size (frame_good ..) T_good,hu,ht,hz,hb,htu,htv]
  ring

theorem graph_I (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F = 5) : degreeI P ≤ 2*planeB F := by
  have u := (v.lift.fits q.free).polar q.xy hy.ge
  have hd := q.degree_one hp.prime hp.size u v.graph.law v.graph.live
  subst d
  have hr := u.resolve v.graph.law
  rw [hy,hx] at hr
  suffices h₀ : ∀ k n : ℕ, n*2 ≤ k → ((k-n*2:ℕ):ℚ) = 59128 → (n:ℚ) = 14448 →
      frame k (n*2) = «Y» → degreeI P ≤ 2*planeB F by
    exact h₀ 88024 14448 (by decide) (by norm_num) (by norm_num) rfl
  intro k n hkn hk hn hframe
  have h := (Iris71.Height.Clear.ident P (U^(k-n*2))).mul (hr.pow n)
  have hd' : 1 * includeRaw (Flow.slope H)^n ∉ P := by
    rw [one_mul]
    exact fun hz => v.graph.live (hp.prime.mem_of_pow_mem n hz)
  rw [← jet_split_gen n k hkn,hframe] at h
  have hm := clear_pair hp.prime hp.size hp.seeds jet_good
    (box_good (k-n*2) n (planeA F) (planeB F)) hd' h
  have hb := box_square hp hv q hy hx hk hn
  unfold Ruling.pair at hb
  rw [hb] at hm
  rw [degreeI]
  linarith only [hm,Nat.cast_nonneg (α:=ℚ) (planeB F)]

theorem graph_H (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F = 5) (hb : planeB F ≤ 2) :
    degreeG P / 2 + degreeI P / (4*(276800/88024)) ≤ 181/100 := by
  have h₀ : (planeB F:ℚ) ≤ 2 := by exact_mod_cast hb
  have h₁ := graph_G hp q v hy hx.le
  have h₂ := graph_I hp hv q v hy hx
  apply le_trans (add_le_add (div_le_div_of_nonneg_right h₁ (by norm_num))
    (div_le_div_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_left h₀ (by norm_num))) (by norm_num)))
  norm_num
end Iris71.Geo.Weak
end
end

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Weak
open Iris71.Geo.Flow Iris71.Geo.Ruling Atlas71 Atlas71.Multi Finset Koala73.Geometry
open MvPolynomial (degreeOf)
open scoped Classical
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {l : Lens τ ι ν} {Q : Motion} {P : Ideal R}
variable {pool : Finset (Ideal R)} {w : Ideal R → ℚ} {ax : Ideal R → Bool}

/-- A plane in the small price band must have a graph certificate. -/
def Site (l : Lens τ ι ν) (Q : Motion) (P : Ideal R) : Prop :=
  ∃ f d, PlaneLaw P f d ∧ (Q.gain*Q.Y ≤ l.magnitude f ∨
    ∃ H, InGraph P f H ∧ dim (planeIdeal P) = 3 ∧ planeX f = 5 ∧ planeY f = 1)

theorem Site.of_screen (h : ∃ f d, PlaneLaw P f d ∧ Q.gain*Q.Y ≤ l.magnitude f) :
    Site l Q P := by
  obtain ⟨f,d,p,h⟩ := h
  exact ⟨f,d,p,.inl h⟩

theorem Site.of_graph {f : R} {d : ℕ} {H : Raw} (p : PlaneLaw P f d) (v : InGraph P f H)
    (hv : dim (planeIdeal P) = 3) (hx : planeX f = 5) (hy : planeY f = 1) :
    Site l Q P := ⟨f,d,p,.inr ⟨H,v,hv,hx,hy⟩⟩

theorem rebates (ht : Q.gain*Q.Y ≤ l.coeff * topRate)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = l.bill Q.E (ax P) P ∧ Site l Q P)
    (hb : ∀ {P : Ideal R} {a : Bool} {f : R} {d : ℕ} {H : Raw}, Parent P a →
      dim (planeIdeal P) = 3 → PlaneLaw P f d → InGraph P f H →
      planeX f = 5 → planeY f = 1 → l.magnitude f < Q.gain*Q.Y →
      l.bill Q.E a P ≤ 2*Q.E*Q.V*Q.Y^2) :
    l.Rebates Q pool id w := by
  intro F prime _ _ _ hsmall _ I hI mem
  have hl := (div_lt_iff₀ Q.degree).mp hsmall
  have hfree : degreeOf 2 F = 0 := by
    by_contra hn
    have h₁ : (1:ℚ) ≤ degreeOf 2 F := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h₂ : topRate ≤ intrinsic F := (le_mul_of_one_le_right
      (show 0 ≤ topRate by norm_num [topRate]) h₁).trans (high_factor F)
    exact hl.not_ge (ht.trans ((mul_le_mul_of_nonneg_left h₂ l.positive.le).trans (l.rel F)))
  have one (P : Ideal R) (hP : P ∈ I) :
      F ∈ P ∧ (∃ H, Graph P H) ∧ w P ≤ 2*Q.E*Q.V*Q.Y^2 := by
    obtain ⟨hm,hw⟩ := mem P hP
    obtain ⟨hp,he,f,d,p,hr⟩ := hs P (hI hP) hw
    have hlow := lt_of_le_of_lt (l.dvd ((p.test F hfree).mp hm) prime.ne_zero) hl
    obtain ⟨H,v,hv,hx,hy⟩ := hr.resolve_left hlow.not_ge
    exact ⟨hm,⟨H,v.graph⟩,he.le.trans (hb hp hv p v hx hy hlow)⟩
  rcases I.eq_empty_or_nonempty with he|⟨P,hP⟩
  · rw [he,sum_empty]
    have he := zero_lt_one.trans Q.heavy
    have hv := Q.volume
    positivity
  obtain ⟨hm,⟨H,hg⟩,hu⟩ := one P hP
  rw [sum_eq_single_of_mem P hP]
  · exact hu
  intro P' hp' hne
  obtain ⟨h',⟨H',hg'⟩,_⟩ := one P' hp'
  exact (hne (graph_unique hg' hg prime hfree h' hm)).elim

private theorem multiplier_le (Q : Motion) (a : Bool) : multiplier a Q.E ≤ Q.E := by
  cases a
  · exact Q.heavy.le
  exact le_rfl

theorem rebates_g (ht : Q.gain*Q.Y ≤ topRate)
    (hy : Q.Y = weakTop) (hv : Q.V = Dual.V)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = baseProjection.bill Q.E (ax P) P ∧ Site baseProjection Q P) :
    baseProjection.Rebates Q pool id w := by
  apply rebates (ax:=ax) (by change _ ≤ 1*topRate; rwa [one_mul]) hs
  intro P a f d H hp _ q v hx hy' _
  change multiplier a Q.E*degreeG P ≤ _
  have he := zero_lt_one.trans Q.heavy
  refine (mul_le_mul (multiplier_le Q a) (graph_G hp q v hy' hx.le) (degreeG_nn hp) he.le).trans ?_
  rw [hy,hv]
  unfold weakTop Dual.V
  linarith only [he]

theorem rebates_h (ht : Q.gain*Q.Y ≤ halfTop)
    (hy : Q.Y = 3389035031273/1149396914400) (hv : Q.V = Dual.V)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = firstProjection.lens.bill Q.E (ax P) P ∧
        Site firstProjection.lens Q P) :
    firstProjection.lens.Rebates Q pool id w := by
  apply rebates (ax:=ax) (ht.trans (show halfTop ≤ 3/4*topRate by norm_num [halfTop,topRate])) hs
  intro P a f d H hp hd q v hx hy' hl
  have hb : planeB f ≤ 2 := by
    by_contra! hn
    have h₁ : (3:ℚ) ≤ planeB f := by exact_mod_cast (show 3 ≤ planeB f by omega)
    have h₂ := hl.trans_le ht
    change firstProjection.rate f < halfTop at h₂
    rw [first_new,q.intrinsic_eq,hx,hy'] at h₂
    norm_num [halfTop,Dual.V] at h₂
    linarith only [h₁,h₂]
  change multiplier a Q.E * firstProjection.H P ≤ _
  have he := zero_lt_one.trans Q.heavy
  have hh : firstProjection.H P ≤ 181/100 := by
    rw [Projection.H,show firstProjection.β = 276800/88024 by norm_num [Projection.β,firstProjection]]
    exact graph_H hp hd q v hy' hx hb
  refine (mul_le_mul_of_nonneg_left hh (mult_pos he a).le).trans ?_
  have hm := multiplier_le Q a
  rw [hy,hv]
  unfold Dual.V
  linarith only [he,hm]
end Iris71.Geo.Weak
end
end

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Weak
open Iris71.Geo.Flow Iris71.Geo.Ruling Atlas71 Atlas71.Multi Finset Koala73.Geometry
open MvPolynomial (degreeOf)
open scoped Classical
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {l : Lens τ ι ν} {Q : Motion} {P : Ideal R}
variable {pool : Finset (Ideal R)} {w : Ideal R → ℚ} {ax : Ideal R → Bool}

/-- A plane in the small price band must have a graph certificate. -/
def ZSite (l : Lens τ ι ν) (Q : Motion) (P : Ideal R) : Prop :=
  ∃ f d, PlaneLaw P f d ∧ (Q.gain*Q.Y ≤ l.magnitude f ∨
    ∃ H, InGraph P f H ∧ dim (planeIdeal P) = 3 ∧ planeX f ≤ 5 ∧ planeY f = 1)

theorem ZSite.of_screen (h : ∃ f d, PlaneLaw P f d ∧ Q.gain*Q.Y ≤ l.magnitude f) :
    ZSite l Q P := by
  obtain ⟨f,d,p,h⟩ := h
  exact ⟨f,d,p,.inl h⟩

theorem ZSite.of_graph {f : R} {d : ℕ} {H : Raw} (p : PlaneLaw P f d) (v : InGraph P f H)
    (hv : dim (planeIdeal P) = 3) (hx : planeX f ≤ 5) (hy : planeY f = 1) :
    ZSite l Q P := ⟨f,d,p,.inr ⟨H,v,hv,hx,hy⟩⟩

theorem rebatesZ (ht : Q.gain*Q.Y ≤ l.coeff * topRate)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = l.bill Q.E (ax P) P ∧ ZSite l Q P)
    (hb : ∀ {P : Ideal R} {a : Bool} {f : R} {d : ℕ} {H : Raw}, Parent P a →
      dim (planeIdeal P) = 3 → PlaneLaw P f d → InGraph P f H →
      planeX f ≤ 5 → planeY f = 1 → l.magnitude f < Q.gain*Q.Y →
      l.bill Q.E a P ≤ 2*Q.E*Q.V*Q.Y^2) :
    l.Rebates Q pool id w := by
  intro F prime _ _ _ hsmall _ I hI mem
  have hl := (div_lt_iff₀ Q.degree).mp hsmall
  have hfree : degreeOf 2 F = 0 := by
    by_contra hn
    have h₁ : (1:ℚ) ≤ degreeOf 2 F := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h₂ : topRate ≤ intrinsic F := (le_mul_of_one_le_right
      (show 0 ≤ topRate by norm_num [topRate]) h₁).trans (high_factor F)
    exact hl.not_ge (ht.trans ((mul_le_mul_of_nonneg_left h₂ l.positive.le).trans (l.rel F)))
  have one (P : Ideal R) (hP : P ∈ I) :
      F ∈ P ∧ (∃ H, Graph P H) ∧ w P ≤ 2*Q.E*Q.V*Q.Y^2 := by
    obtain ⟨hm,hw⟩ := mem P hP
    obtain ⟨hp,he,f,d,p,hr⟩ := hs P (hI hP) hw
    have hlow := lt_of_le_of_lt (l.dvd ((p.test F hfree).mp hm) prime.ne_zero) hl
    obtain ⟨H,v,hv,hx,hy⟩ := hr.resolve_left hlow.not_ge
    exact ⟨hm,⟨H,v.graph⟩,he.le.trans (hb hp hv p v hx hy hlow)⟩
  rcases I.eq_empty_or_nonempty with he|⟨P,hP⟩
  · rw [he,sum_empty]
    have he := zero_lt_one.trans Q.heavy
    have hv := Q.volume
    positivity
  obtain ⟨hm,⟨H,hg⟩,hu⟩ := one P hP
  rw [sum_eq_single_of_mem P hP]
  · exact hu
  intro P' hp' hne
  obtain ⟨h',⟨H',hg'⟩,_⟩ := one P' hp'
  exact (hne (graph_unique hg' hg prime hfree h' hm)).elim

theorem rebates_z (ht : Q.gain*Q.Y ≤ topRate)
    (hy : Q.Y = 34265/10000) (hv : Q.V = Dual.V)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = baseProjection.bill Q.E (ax P) P ∧ ZSite baseProjection Q P) :
    baseProjection.Rebates Q pool id w := by
  apply rebatesZ (ax:=ax) (by change _ ≤ 1*topRate; rwa [one_mul]) hs
  intro P a f d H hp _ q v hx hy' _
  change multiplier a Q.E*degreeG P ≤ _
  have he := zero_lt_one.trans Q.heavy
  refine (mul_le_mul (multiplier_le Q a) (graph_G hp q v hy' hx) (degreeG_nn hp) he.le).trans ?_
  rw [hy,hv]
  unfold Dual.V
  linarith only [he]


theorem ZSite.from_graph {f : R} {d : ℕ} {H : Raw} (p : PlaneLaw P f d) (v : InGraph P f H)
    (hv : dim (planeIdeal P) = 3) (hy : 1 ≤ planeY f) (ht : Q.gain*Q.Y ≤ weakTop) :
    ZSite baseProjection Q P := by
  by_cases hh : weakTop ≤ intrinsic f
  · exact ZSite.of_screen ⟨f,d,p,ht.trans hh⟩
  have h := lt_of_not_ge hh
  rw [p.intrinsic_eq,weakTop,Dual.V] at h
  have h₁ : (1 : ℚ) ≤ planeY f := by exact_mod_cast hy
  have h₂ : (planeY f:ℚ) ≤ planeX f := by exact_mod_cast p.xy
  have h₃ : planeY f = 1 := by
    by_contra hn
    have ha : (2 : ℚ) ≤ planeY f := by exact_mod_cast (show 2 ≤ planeY f by omega)
    linarith only [h,h₂,ha]
  have hx : planeX f ≤ 5 := by
    by_contra! hn
    have ha : (6 : ℚ) ≤ planeX f := by exact_mod_cast (show 6 ≤ planeX f by omega)
    linarith only [h,h₁,ha]
  exact ZSite.of_graph p v hv hx h₃
end Iris71.Geo.Weak
end
end

end
