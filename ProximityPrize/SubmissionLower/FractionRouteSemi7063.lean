import ProximityPrize.SubmissionLower.FractionCoveringSemi7063
import ProximityPrize.SubmissionLower.UltraPhysicalLight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2290000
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
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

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
namespace Route

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}
variable {ss tt : ℕ}

def SoundFracSemi.wall (u : SoundFracSemi s hi ss tt) (h : HoldsFrac s.p ss tt R₀)
    (mx : MixedFlowFrac R₀ ss tt s.p.m) :
    WallSemi R₀ s.p.m ss tt s.p.i s.p.j s.start := by
  have hb := u.base
  have hshort : area (u.stock.ray 0 index) < (s.mu:ℚ) * (p7000 * (2*index:ℚ)) := by
    rw [Stock.ray,u.stock.triple_fee]
    exact_mod_cast u.fees.short
  refine ⟨u.stock.ray 0 index,index,s.mu,hb.order.trans hb.late,hb.late,hb.sn.trans hb.step,
    (hb.sn.trans hb.step).trans_lt hb.ms,hb.ttpos,hb.ratio,h.strong,u.stock.tri (h.toHolds hb.ceil) _ _,
    u.stock.ends _ _,u.fees.gate,hshort,?_⟩
  intro _ _ M Γ F W Δ hh hp hd ht ha hc hon
  intro hg
  obtain ⟨π⟩ := R₀.pilot s.start
  have h3 := ha.2.raise u.base.late le_rfl
  have hw : Port π s.start W := ⟨hp,hd,ht,ha.1.raise (u.base.order.trans u.base.late) le_rfl,h3,fun _ hj =>
    hj.1.arrive π (base_weaken ht (hj.le h3 le_rfl))⟩
  obtain ⟨γ,hγ⟩ := card_pos.mp (show 0 < Δ.card by omega)
  obtain ⟨aPeak,kPeak,f0,r0,s0,_,_,hr,hL⟩ := hw.choose ⟨_,_,hon γ hγ⟩
  have hu := hr.first.le ha.1 le_rfl
  have hk := hr.second.le ha.2 le_rfl
  have hx : s.mu ≤ times3 π W :=
    hh.flatSemi mx u.base.ttpos u.base.ratio ⟨hr.head,hr.mid,hr.tail⟩ (u.base.sn.trans u.base.step) (hu.trans (u.base.order.trans u.base.late)) (hk.trans u.base.late) ht hL (graph_v hp hg) hd ((u.base.sn.trans u.base.step).trans_lt u.base.ms) (u.fees.gate.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (semiGap_mono u.base.ttpos u.base.ratio (Nat.sub_le_sub_left hu _))) (semiGap_mono u.base.ttpos u.base.ratio (Nat.sub_le_sub_left hk _)))))
  have hs := (hw.scaled (u.stock.tri (h.toHolds u.base.ceil) _ _) hx).trans_lt hshort
  have hz := lt_of_mul_lt_mul_left hs (Nat.cast_nonneg _)
  exact hc.not_ge (long_gate hp hw.bound hd (u.stock.ends _ _) hz hon hg)
def SoundFracSemi.main_metric (u : SoundFracSemi s hi ss tt) (h : HoldsFrac s.p ss tt R₀) (mx : MixedFlowFrac R₀ ss tt s.p.m) (hm : M.overhead.toNat ≤ hi) :
    SharedMetricSemi R₀ M u.shared s.p.m ss tt s.n2 s.p.i s.p.j :=
  ⟨u.main.original u.stock p7000,u.main.metricSemi u.stock (h.toHolds u.base.ceil) hm u.base.step2 u.base.ml
      (u.wall h mx) (u.base.sn.trans u.base.nn2) u.base.fit,rfl,u.stock.tri (h.toHolds u.base.ceil) _ _,u.fourth (h.toHolds u.base.ceil),u.exchange,point_graph⟩
def SoundFracSemi.portfolio (u : SoundFracSemi s hi ss tt) (h : HoldsFrac s.p ss tt R₀) (mx : MixedFlowFrac R₀ ss tt s.p.m)
    (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    PortfolioSemi R₀ M u.tables.B s.p.m ss tt s.n s.n2 s.p.i s.p.j := by
  refine ⟨u.stock.tri (h.toHolds u.base.ceil) _ _,u.stock.tri (h.toHolds u.base.ceil) _ _,u.stock.ray 0 0,u.stock.tri (h.toHolds u.base.ceil) _ _,
    u.stock.ends _ _,?_,u.stock.ends _ _,rfl,le_rfl,index,s.df,u.zone hm,
    u.col.columnSemi u.stock (h.toHolds u.base.ceil) hs u.base.step u.base.mlCol (u.wall h mx) u.base.sn u.base.fitCol,
    u.main_metric h mx hs,u.base.sn,u.fees.side,?_,?_⟩
  · change area (u.stock.ray 0 0) < (s.col:ℚ)*p7000
    rw [Stock.ray,u.stock.triple_fee]
    exact_mod_cast u.fees.space
  · intro j f hf
    exact (h.size j f hf).deg.trans_lt (lt_of_le_of_lt (Nat.le_add_left _ _) u.base.small)
  intro j f hf
  exact (box_total (h.size j f hf)).trans_lt u.base.small

def SoundFracSemi.book (u : SoundFracSemi s hi ss tt) (h : HoldsFrac s.p ss tt R₀) (mx : MixedFlowFrac R₀ ss tt s.p.m)
    (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    JointBookSemi R₀ M u.tables s.p.m ss tt s.n s.n2 s.p.i s.p.j := by
  refine ⟨u.portfolio h mx hm hs,u.stock.quad (h.toHolds u.base.ceil) _,s.dt,u.survey hm,u.fees.thin,rfl,?_,
    u.windCap,u.stock.quad (h.toHolds u.base.ceil) _,⟨rfl,rfl⟩,u.endFee_rows (h.toHolds u.base.ceil),u.wind_ok hs,u.stock.all (h.toHolds u.base.ceil)⟩
  change 1 ≤ ((s.w₃:ℚ)/s.eta)/s.w₃ * (u.endFee.w : ℚ)
  rw [u.endFee_w]
  have hw := u.main.pos
  have he := u.fees.etap
  field_simp
  exact le_rfl

def SoundFracSemi.cap (u : SoundFracSemi s hi ss tt) (h : HoldsFrac s.p ss tt R₀) (mx : MixedFlowFrac R₀ ss tt s.p.m) :
    RingCapSemi R₀ ss tt s.p.m s.n s.p.i s.p.j u.tables :=
  ⟨u.base.ms,u.base.ttpos,u.base.ratio,u.base.order.trans u.base.jn,u.base.jn,u.base.step,u.fees.side,
    s.tail,u.fees.tailp,u.fees.last,u.fees.ceiling,by rw [SoundFracSemi.tables,u.endFee_w]; exact u.fees.total,h.strong,mx⟩

def SoundFracSemi.save (u : SoundFracSemi s hi ss tt) (h : HoldsFrac s.p ss tt R₀) :
    RescueSemi R₀ u.shared.D u.shared.rate s.p.m ss tt s.n2 := by
  refine ⟨s.extra,u.base.ttpos,u.base.ratio,u.base.step2,u.base.extra,u.base.xl,?_,u.fourth (h.toHolds u.base.ceil)⟩
  change 1 ≤ (s.w₃:ℚ)/s.eta*(s.extra+1:ℚ)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast u.fees.etap),one_mul]
  exact_mod_cast u.fees.rescue

lemma groupPoolFrac.mixedSemi {p : Panel} (htt : tt ≤ ss)
    (h : ¬baseOf (denseFrac M F A p.slot p.b ss tt (tt*p.m)) ⊥) (V : Ideal Poly5) :
    MixedFlowFrac ((groupPoolFrac p.j h).atV V) ss tt p.m := by
  simp only [groupPoolFrac,unionPool]
  split
  · exact weightedRampFrac.mixed htt _
  · exact weightedRampFrac.mixed htt h

structure SchemaSemi (p : Panel) (M : P1.ModelAt 35561 u del) (ss tt : ℕ) where
  tbl : Tables
  n : ℕ
  n2 : ℕ
  v : ℕ
  book : ∀ R₀, HoldsFrac p ss tt R₀ → MixedFlowFrac R₀ ss tt p.m → JointBookSemi R₀ M tbl p.m ss tt n n2 p.i p.j
  cap : ∀ R₀, HoldsFrac p ss tt R₀ → MixedFlowFrac R₀ ss tt p.m → RingCapSemi R₀ ss tt p.m n p.i p.j tbl
  save : ∀ R₀, HoldsFrac p ss tt R₀ → RescueSemi R₀ tbl.B.surface.D tbl.B.surface.rate p.m ss tt n2
  same : ∀ R₀ h mx, (cap R₀ h mx).v = v
  D : Bounds
  E : Bounds
  G : Bounds
  w : ℕ
  t : ℕ
  low : 10001*w ≤ 10000*((p.j+1)*(p.j+1-p.i))
  slice : ∀ R₀, HoldsFrac p ss tt R₀ → SliceBudget R₀ D E G w t

def SchemaSemi.plane (s : SchemaSemi p M ss tt) := (2774 * area s.D + area s.G) / s.w

def SchemaSemi.total (s : SchemaSemi p M ss tt) := p.price + s.plane + jointTotal s.tbl s.v

def SchemaSemi.covering (s : SchemaSemi p M ss tt) (htt : tt ≤ ss)
    (h : ¬baseOf (denseFrac M F A p.slot p.b ss tt (tt*p.m)) ⊥) :
    Pool.CoveringSemi (groupPoolFrac p.j h) M s.tbl p.m ss tt s.n s.n2 p.i p.j s.v :=
  ⟨fun V => s.book _ (HoldsFrac.pool htt h V) (groupPoolFrac.mixedSemi htt h V),fun V => s.cap _ (HoldsFrac.pool htt h V) (groupPoolFrac.mixedSemi htt h V),
    fun V => (HoldsFrac.pool htt h V).depth,fun V => s.save _ (HoldsFrac.pool htt h V),
    fun V => s.same _ (HoldsFrac.pool htt h V) (groupPoolFrac.mixedSemi htt h V)⟩

lemma SchemaSemi.limit (s : SchemaSemi p M ss tt) (hp : Good p) (htt : tt ≤ ss) (hceil : ss ≤ tt*p.e) (hm : RangeOK M) (hs : A ⊆ Γ)
    (h : ¬baseOf (denseFrac M F A p.slot p.b ss tt (tt*p.m)) ⊥) :
    Loss A (fun γ => ¬cloud (weightedRampFrac M F A p.slot p.b ss tt p.m h)
      p.i p.j (mark M F γ)) s.plane := by
  intro Δ hΔ ho
  have hb := s.slice _ (HoldsFrac.make htt h)
  obtain ⟨π⟩ := (weightedRampFrac M F A p.slot p.b ss tt p.m h).pilot p.m
  unfold SchemaSemi.plane
  apply (le_div_iff₀ (Nat.cast_pos.mpr hb.pos)).mpr
  rw [mul_comm]
  exact hb.large (F:=F) π hm (DeepFrac.of_mul_le (weightedRampFrac.deep h) hceil) hp.jm hp.four s.low (hΔ.trans hs)
    (fun _ hγ => not_not.mp (ho _ hγ))
theorem SchemaSemi.count (s : SchemaSemi p M ss tt) (rule : IsolatedJet22JSpec7014)
    (hp : Good p) (htt : 0 < tt) (hrat : tt ≤ ss) (hceil : ss ≤ tt*p.e) (hm : RangeOK M) (hs : A ⊆ Γ) (hv : ViewsFrac M F p ss tt) (h : LightsFrac M F A p ss tt) :
    (A.card:ℚ) ≤ s.total := by
  have h₀ := denseFrac.fewer hs hv.top
  obtain ⟨Δ,hΔ,ho,hc⟩ := ((h.open_loss hp htt hrat hceil hm hs hv).both (s.limit hp hrat hceil hm hs h₀)).take
  apply hc.trans
  refine add_le_add le_rfl ((s.covering hrat h₀).count (F:=F) rule hm (hΔ.trans hs) ?_)
  intro γ hγ
  obtain ⟨y,hy,hy',hy''⟩ := h.double
  obtain ⟨q,hq,hq'⟩ := h.single
  exact groupPoolFrac.widen h₀ hs (hΔ hγ) hy hy' (hy'' _ (hΔ hγ)) hq (hq' _ (hΔ hγ))
    hp.ij htt hrat hp.lj hp.lp hp.zw hp.lz hp.small (tuned_smallFrac hs hv.endcap)
    (ho γ hγ).1 (ho γ hγ).2
def SoundFracSemi.schema (u : SoundFracSemi s hi ss tt) (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    SchemaSemi s.p M ss tt :=
  ⟨u.tables,s.n,s.n2,s.tail,fun _ h mx => u.book h mx hm hs,fun _ h mx => u.cap h mx,
    fun _ h => u.save h,fun _ _ _ => rfl,u.stock.post 1,u.stock.post index,u.stock.sky,
    s.w₂,index,u.fees.sl,fun _ h => u.slice (h.toHolds u.base.ceil)⟩
lemma SoundFracSemi.plane_cost (u : SoundFracSemi s hi ss tt) (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    (u.schema hm hs).plane ≤ s.plane := by
  change (2774 * area (u.stock.post 1)+area u.stock.sky)/s.w₂ ≤ _
  rw [Stock.post,Stock.sky,u.stock.pair_fee,u.stock.sky_fee]
  exact_mod_cast up_bound (2774*s.p.slice 1+s.p.horizon) u.fees.wide

lemma SoundFracSemi.bound (u : SoundFracSemi s hi ss tt) (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    (u.schema hm hs).total ≤ s.charge hi := by
  simp only [Suite.charge,Nat.cast_add]
  exact add_le_add (add_le_add s.p.price_le (u.plane_cost hm hs))
    (add_le_add (add_le_add (le_of_eq u.once)
      (add_le_add u.flat_cost (add_le_add u.column_cost u.shared_cost))) u.last_two)

theorem SoundFracSemi.count (u : SoundFracSemi s hi ss tt) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) (hv : ViewsFrac M F s.p ss tt) (ht : Fits s.p c L a₀ b₀ t v)
    (hA : A ⊆ Γ) {y : Poly5} (hq : GrantFrac M F A c a₀ 0 ss tt t f)
    (hf : GrantFrac M F A L b₀ b₀ ss tt v y) : (A.card:ℚ) ≤ s.charge hi := by
  exact ((u.schema hm hs).count rule u.base.good u.base.ttpos u.base.ratio u.base.ceil hm hA hv (ht.lightFrac hq hf)).trans (u.bound hm hs)

end Route
end Ladder
end Rect
end
end Koala7054
