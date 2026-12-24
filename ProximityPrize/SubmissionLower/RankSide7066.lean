import ProximityPrize.SubmissionLower.RankSum7066
import ProximityPrize.SubmissionLower.FractionRouteSemi7063

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t ss tt : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount

open Koala7000.TriNodeRank (triCount)
open Absolute

/-- A height-one base component consumes rank at every higher order. -/
lemma expenseRank (h : ¬baseOf (denseFrac M F A (cutBox d₀ w a) b₀ ss tt (tt*m)) ⊥)
    (hm : RangeOK M) (hk : 0 < k) (hk' : k ≤ 140) (hy : d₀ ≤ (d+1)*k)
    (hd : d ≤ m) (hl : d < p7000) (htt : 0 < tt) (hrat : tt ≤ ss) (hceil : ss ≤ tt*e)
    (hx : d₀+a+b₀ < p7000) (hA : A ⊆ Γ)
    (supplied : Koala7054.Layer.Two.Supply M F d₀ w a b₀ m ss tt)
    (cert : Koala7054.Layer.Two.check d₀ w m (m-d) (triCount d₀ w w (w/2)) = true)
    (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, Lit (denseFrac M F A (cutBox d₀ w a) b₀ ss tt (tt*(m-d))) (mark M F γ))
    (ho : ∀ γ ∈ Δ, ¬OpenAt (weightedRampFrac M F A (cutBox d₀ w a) b₀ ss tt m h) 4 d (mark M F γ)) :
    (d+1)*Δ.card ≤ 20*k*(a+b₀*p7000)+d₀ := by
  let R := weightedRampFrac M F A (cutBox d₀ w a) b₀ ss tt m h
  obtain ⟨f,hf,hf'⟩ : ∃ f ∈ denseFrac M F A (cutBox d₀ w a) b₀ ss tt (tt*m), f ≠ 0 := by
    by_contra! hu
    exact h (fun z hz => Ideal.mem_bot.mpr (hu z hz))
  have hf0 : pack BaseField f ≠ 0 := (pack BaseField).injective.ne (by simpa using hf')
  refine le_trans (aggregate_fee (F:=F) hm hk hk' hf0 hs ?_) (lineFee.cap hf.1)
  intro γ hγ
  have hh := ho γ hγ
  unfold OpenAt at hh
  push Not at hh
  obtain ⟨V,hp,hv',hd',hb⟩ := hh
  have ha := (hv _ hγ).wake hv' hp hb
    (fun _ hh => (show Size _ (cutBox d₀ w a) b₀ from hh.1)) (by omega) (by omega)
  have hh' := le_antisymm (Ramp.cap_bot hb hp) hd'
  have hP : (liftIdeal V).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨x,hx'⟩ := height_generator hP hh'
  have hxpow : x^(d+1) ∣ pack BaseField f :=
    Deep.large (DeepFrac.of_mul_le (weightedRampFrac.deep h) hceil) hd hl hp hb hx' ha hf
  have hx0 : x ≠ 0 := ne_zero_of_dvd_ne_zero hf0
    ((dvd_pow_self x (Nat.succ_ne_zero d)).trans hxpow)
  have hx6 : Prime x := (Ideal.span_singleton_prime hx0).mp (hx' ▸ hP)
  have hx7 : x ∈ liftIdeal V := hx'.symm ▸ Ideal.mem_span_singleton_self x
  have hbase : baseOf (Koala7054.Layer.Two.denseRows M F d₀ w a b₀ ss tt (m-d)) V :=
    fun r hr => hb r (denseFrac.steady hA hr)
  have hside : Koala7054.Layer.Two.Side M F d₀ w a b₀ ss tt (m-d) V x :=
    ⟨htt,hrat,hp,hbase,ha,hx',hx0⟩
  have hwidth := hside.no_width supplied cert
  have hflat (r) (hr : r ∈ x.support) : r 1=0 ∧ r 2=0 := by
    have hu := (peak5.self (φ:=Koala7054.Layer.Two.wt) hr).trans_eq hwidth
    unfold Koala7054.Layer.Two.wt at hu
    omega
  have hx2 : x.degreeOf 1 = 0 := by
    rw [degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun r hr => (hflat r hr).1.le)
  have hx3 : x.degreeOf 2 = 0 := by
    rw [degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun r hr => (hflat r hr).2.le)
  obtain ⟨r,hr⟩ := hxpow
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hf0)
  have hx1 : x.totalDegree < p7000 := by
    have h1 : x ∣ pack BaseField f := (dvd_pow_self x (Nat.succ_ne_zero d)).trans ⟨r,hr⟩
    obtain ⟨p,hp₀⟩ := h1
    have hz : p ≠ 0 := right_ne_zero_of_mul (hp₀ ▸ hf0)
    have hh₀ := (box_total hf.1).trans_lt hx
    rw [hp₀,totalDegree_mul_of_isDomain hx0 hz] at hh₀
    omega
  have hx5 : x.degreeOf 0 ≤ k := by
    have hu : (pack BaseField f).degreeOf 0 ≤ d₀ := by
      rw [degreeOf_eq_sup]
      exact Finset.sup_le (fun r hr => by have := (box5 hf.1 hr).1;omega)
    rw [hr,degreeOf_mul_eq (pow_ne_zero _ hx0) hr0,degreeOf_pow_eq _ _ _ hx0] at hu
    exact Nat.le_of_mul_le_mul_left (((Nat.le_add_right _ _).trans hu).trans hy) (Nat.succ_pos _)
  exact ⟨x,hx6,hx1,hx5,hx2,hx3,Ideal.map_mono hv' hx7,⟨r,hr⟩⟩

namespace Route
variable {p : Panel}

structure ViewsRank (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (p : Panel) (ss tt : ℕ) : Prop where
  top : ¬baseOf (denseFrac M F Γ p.slot p.b ss tt (tt*p.m)) ⊥
  side : Koala7054.Layer.Two.Supply M F p.D p.w p.a p.b p.m ss tt
  cert : Koala7054.Layer.Two.check p.D p.w p.m (p.m-p.i) (triCount p.D p.w p.w (p.w/2)) = true
  factor : p.D ≤ (p.i+1)*p.k
  endcap : Tuned (denseFrac M F Γ (cutBox p.D p.z p.a) p.b ss tt (tt*(p.m-p.j)))
    p.D p.z p.a p.b p.l p.l

lemma LightsFrac.open_rank (h : LightsFrac M F A p ss tt) (hp : Good p) (htt : 0 < tt) (hrat : tt ≤ ss) (hceil : ss ≤ tt*p.e) (hm : RangeOK M) (hs : A ⊆ Γ)
    (hv : ViewsRank M F p ss tt) : Loss A (fun γ => OpenAt
      (weightedRampFrac M F A p.slot p.b ss tt p.m (denseFrac.fewer hs hv.top)) 4 p.i (mark M F γ))
      p.price := by
  intro Δ hΔ ho
  unfold Panel.price
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  have hl := hp.ij.trans_lt hp.four
  exact_mod_cast expenseRank (denseFrac.fewer hs hv.top) hm hp.kp hp.kh hv.factor
    (hp.ij.trans hp.jm) (hl.trans (by decide)) htt hrat hceil hp.small hs hv.side hv.cert
    (hΔ.trans hs) (fun _ hγ => h.side _ (hΔ hγ)) ho

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
theorem SchemaSemi.countRank (s : SchemaSemi p M ss tt) (rule : IsolatedJet22JSpec7014)
    (hp : Good p) (htt : 0 < tt) (hrat : tt ≤ ss) (hceil : ss ≤ tt*p.e) (hm : RangeOK M) (hs : A ⊆ Γ) (hv : ViewsRank M F p ss tt) (h : LightsFrac M F A p ss tt) :
    (A.card:ℚ) ≤ s.total := by
  have h₀ := denseFrac.fewer hs hv.top
  obtain ⟨Δ,hΔ,ho,hc⟩ := ((h.open_rank hp htt hrat hceil hm hs hv).both (s.limit hp hrat hceil hm hs h₀)).take
  apply hc.trans
  refine add_le_add le_rfl ((s.covering hrat h₀).count (F:=F) rule hm (hΔ.trans hs) ?_)
  intro γ hγ
  obtain ⟨y,hy,hy',hy''⟩ := h.double
  obtain ⟨q,hq,hq'⟩ := h.single
  exact groupPoolFrac.widen h₀ hs (hΔ hγ) hy hy' (hy'' _ (hΔ hγ)) hq (hq' _ (hΔ hγ))
    hp.ij htt hrat hp.lj hp.lp hp.zw hp.lz hp.small (tuned_smallFrac hs hv.endcap)
    (ho γ hγ).1 (ho γ hγ).2


theorem SoundFracSemi.countRank {s : Suite} {hi : ℕ} (u : SoundFracSemi s hi ss tt)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi)
    (hv : ViewsRank M F s.p ss tt) (hA : A ⊆ Γ) (hl : LightsFrac M F A s.p ss tt) :
    (A.card:ℚ) ≤ s.charge hi :=
  ((u.schema hm hs).countRank rule u.base.good u.base.ttpos u.base.ratio u.base.ceil hm hA hv hl).trans
    (u.bound hm hs)

end Route
end Ladder
end Rect
end
end Koala7054

namespace Koala7054.Columns.Tight
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
open Fast Range Rise
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.StaticDiff (b7000 Cstat)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open K1 (K)
open Koala7044.Five (Poly5)
open Koala7049.Lift
open Koala7054.Layer
open Koala7054.Contact
variable {D w q k s b r a τ x M u : ℕ}
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}
variable {lo hi x₀ x₁ h₀ h₁ f N A B S ss tt : ℕ} {ρ σ : ℤ}
variable {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K}
  {P : P1.FamilyAt 178798 M₀ Γ} {π : Grid}

lemma Ready_supplyRank (hg : Ready π) (P : P1.FamilyAt 178798 M₀ Γ)
    (hm : Interval M₀ lo hi) (he : 0 < c)
    (hprice : FracPrice lo ss tt)
    (ha : Band.Earn π.D π.w 0 A ρ) (hb : Band.Earn π.D π.w 0 B σ)
    (hp : sale π A B ρ σ lo hi c t = true) :
    Koala7054.Layer.Two.Supply M₀ P π.D π.w A B t ss tt := by
  simp only [sale,sold,Bool.and_eq_true,decide_eq_true_eq,hg.cash] at hp
  obtain ⟨v,hv⟩ := interpolate hm.base hm.top (order 1 c t 0 lo) (order 1 c t 0 hi)
  have hq := Price.between hg.shape hv hp.1.2 hp.2.2
  have hx := hv.order_le le_rfl le_rfl
  simp only [order,tax,one_mul,mul_zero,zero_add] at hx
  have hx' : (3*M₀.overhead.toNat)*t ≤ v := by
    unfold spend at hx
    omega
  exact Koala7054.Layer.Two.income hm.low hm.high hprice.pos (hprice.price hm.base) hx'
    (Price.budget hg.shape hg.step ha hb hq)

def inspectViewsRank (s : Suite) (lo hi : ℕ) (π η : Grid) (pl μ ν : ℤ) : Bool :=
  let p := s.p
  decide (0 < p.e) &&
  (decide (π.D=p.D) && decide (π.w=p.w)) &&
  (decide (η.D=p.D) && decide (η.w=p.z)) &&
  (sale π p.a p.b (plainPlus π pl p.a) (plainPlus π pl p.b) lo hi p.e p.m &&
   sale η p.a p.b μ ν lo hi p.e (p.m-p.j)) &&
  decide (p.D ≤ (p.i+1)*p.k) &&
  Koala7054.Layer.Two.check p.D p.w p.m (p.m-p.i) π.C.count.toNat

theorem prepareViewsRank (s : Suite) (lo hi : ℕ) (π η : Grid) (pl μ ν : ℤ)
    (hπ : Ready π) (hη : Ready η) (hl : GoodLoss π pl) (hprice : FracPrice lo ss tt)
    (hμ : Band.Earn η.D η.w s.p.l s.p.a μ)
    (hν : Band.Earn η.D η.w s.p.l s.p.b ν)
    (hc : inspectViewsRank s lo hi π η pl μ ν = true) :
    ∀ {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K}
      (P : P1.FamilyAt 178798 M₀ Γ), Interval M₀ lo hi → ViewsRank M₀ P s.p ss tt := by
  simp only [inspectViewsRank,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hs,⟨hd,hw⟩⟩,⟨he,hz⟩⟩,⟨hm,h₃⟩⟩,hk⟩,hr⟩ := hc
  intro _ _ M₀ Γ P ht
  have ha := ordinaryPlus hπ hl s.p.a
  have hb := ordinaryPlus hπ hl s.p.b
  have hu := Ready_tunedFrac hπ P ht hs hprice ha hb hm
  have hx := Ready_supplyRank hπ P ht hs hprice ha hb hm
  have hy := Ready_tunedFrac hη P ht hs hprice hμ hν h₃
  rw [←hπ.board,←card_eq hπ.shape,table_count,Int.toNat_natCast,hd,hw] at hr
  rw [hd,hw] at hu hx
  rw [he,hz] at hy
  refine ⟨?_,hx,hr,hk,hy⟩
  intro h
  obtain ⟨f,hne,hf,_⟩ := hu.sample
  exact hne (Ideal.mem_bot.mp (h f hf))

end
end Koala7054.Columns.Tight
