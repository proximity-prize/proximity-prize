import ProximityPrize.SubmissionLower.FractionMetricsSemi7063
import ProximityPrize.SubmissionLower.UltraPhysicalSoundSemi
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
open Koala7000.StaticDiff (b7000 T7000 cpConst Cstat)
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
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178818 M Γ} {Δ A : Finset K} {γ : K}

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
variable {ss tt : ℕ}
structure PortfolioSemi (R₀ : Ramp) (M : P1.ModelAt 35579 u del) (B : Bills) (m ss tt n n2 d b : ℕ) where
  one : threeRows R₀ B.one.D
  flat : threeRows R₀ B.flat.D
  spatial : Bounds
  rows : threeRows R₀ spatial
  j : coversSpatial spatial
  small : area spatial < (B.flat.w:ℚ) * p7000
  uni : uniform B.one.D
  low : B.one.w = 1
  cheap : 1 ≤ B.one.rate
  β : ℕ
  δ : ℕ
  zone : FlatRate M B.flat β δ
  col : ColumnMetricSemi R₀ M B.column m ss tt n d b
  main : SharedMetricSemi R₀ M B.surface m ss tt n2 d b
  hsn : main.cost.start ≤ n
  cost : 10001*ss^2*tt*B.column.w ≤ 10000*((semiGap ss tt n 0)*(semiGap ss tt n d)*(semiGap ss tt n b))
  short : ∀ j f, f ∈ R₀.floor j → f.natDegree < p7000
  smallDeg : ∀ j f, f ∈ R₀.floor j → (pack BaseField f).totalDegree < p7000

lemma PortfolioSemi.total {η : Ideal Poly5 → K → Prop} {n2 : ℕ}
    (h : PortfolioSemi R₀ M B m ss tt n n2 d b) : Costs A (sharedCharge π m B A η) B.total :=
  ((h.one.fund π).ticket_cost).add (((h.flat.fund π).ticket_cost).add
    (((h.col.rows.fund π).ticket_cost).add (jointBill.cost h.main.rows h.main.fourth)))

lemma PortfolioSemi.live {n2 : ℕ} (h : PortfolioSemi R₀ M B m ss tt n n2 d b) (hw : Port π m W)
    (hl : linkAt R₀ m M F W γ) (he : ¬movingAt (liftIdeal W) 4)
    (hy : Transcendental BaseField (gen (liftIdeal W) 0)) :
    pillar W ∧ movingAt (liftIdeal W) 3 := by
  have hh : supports R₀ m W M F {γ} := hw.link (by simpa)
  obtain ⟨f,r,s,hf,hr,hs,hx,_⟩ := hh.obtain hw.prime hw.dim (singleton_nonempty _)
  have hp : (Ideal.ofList [f,r,s]).IsMinimalPrime W := by rw [of_three];exact hx.2
  constructor
  · apply pillar_of_frozen hp _ he
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact h.short _ _ hf
    · exact h.short _ _ hr
    · exact h.short _ _ hs
  refine (line_live hp ?_ hw.dim hy hl.1).resolve_right he
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact h.smallDeg _ _ hf
  · exact h.smallDeg _ _ hr
  · exact h.smallDeg _ _ hs
structure JointBookSemi (R₀ : Ramp) (M : P1.ModelAt 35579 u del) (T₀ : Tables)
    (m ss tt n n2 d b : ℕ) where
  first : PortfolioSemi R₀ M T₀.B m ss tt n n2 d b
  thin : fourRows R₀ T₀.thin.D
  bound : ℕ
  lim : ScaledCeiling T₀.thin.D M bound T₀.thin.w
  low : 10001*ss^4*T₀.thin.w ≤ 10000*((semiGap ss tt m 0)*(semiGap ss tt m d)*(semiGap ss tt m b)*(semiGap ss tt m n))
  one : T₀.thin.rate = 1
  price : 1 ≤ tariff T₀.B.surface * T₀.endFee.w
  cap : Bounds
  along : fourRows R₀ cap
  tail : cap.c 4 = UClass4 ∧ cap.b 4 = 1
  windRows : fourRows R₀ T₀.endFee.D
  windCap : WindOK M T₀.endFee cap
  last : ∀ i, rows R₀ T₀.last i

variable {S : Ledger} {R₁ : Ramp}
variable {U : Pool} {ρ : Pilot (U.atV W) n}
open Koala6979.Solve15 (branches branch_mem cut cut_le here local_upper)
namespace Pool
lemma invoice.costSemi {η : Ideal Poly5 → K → Prop} {n2 : ℕ}
    (h : ∀ V, PortfolioSemi (U.atV V) M B m ss tt n n2 d b) :
    Costs A (U.invoice n m B A η) B.total :=
  (fund3 (fun V => (h V).one)).ticket_cost.add
    (((fund3 (fun V => (h V).flat)).ticket_cost).add
    (((fund3 (fun V => (h V).col.rows)).ticket_cost).add
      (shared.cost (fun V => (h V).main.rows) (fun V => (h V).main.fourth))))

lemma receipt.costSemi {n2 : ℕ} (hv : 0 < v) (h : ∀ V, JointBookSemi (U.atV V) M T₀ m ss tt n n2 d b)
    (hA : A ⊆ Γ) :
    Costs A (U.receipt v n m T₀ A M F) (jointTotal T₀ v) :=
  (invoice.costSemi (fun V => (h V).first)).add
    (((fund4 (fun V => (h V).thin)).ticket_cost).add
    (((fund4 (fun V => (h V).windRows)).ticket_cost).add (fun _ hΔ he =>
      (fiveFunds (fun i => fits fun V => (h V).last i)).weighted hv rfl (hΔ.trans hA) he)))
lemma liveSemi {n2 : ℕ} (h : PortfolioSemi R₀ M B m ss tt n n2 d b) (hw : Port π m W)
    (hl : W ≤ mark M F γ) (he : ¬movingAt (liftIdeal W) 4)
    (hy : Transcendental BaseField (gen (liftIdeal W) 0)) :
    pillar W ∧ movingAt (liftIdeal W) 3 := by
  obtain ⟨i,j,f,r,s,_,_,hr',hw'⟩ := hw.choose ⟨_,_,hl⟩
  have hp := hw'.path.primary
  have hf := hr'.head
  have hr := hr'.mid
  have hs := hr'.tail
  constructor
  · apply pillar_of_frozen hp _ he
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact h.short _ _ hf
    · exact h.short _ _ hr
    · exact h.short _ _ hs
  refine (line_live hp ?_ hw.dim hy hl).resolve_right he
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact h.smallDeg _ _ hf
  · exact h.smallDeg _ _ hr
  · exact h.smallDeg _ _ hs
end Pool
namespace Route

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}
abbrev SoundFracSemi.stock (u : SoundFracSemi s hi ss tt) := u.base.stock
lemma SoundFracSemi.slice (u : SoundFracSemi s hi ss tt) (h : Holds s.p R₀) :
    SliceBudget R₀ (u.stock.post 1) (u.stock.post index) u.stock.sky s.w₂ index := by
  have ht : 0 < index := by decide
  refine ⟨⟨u.stock.pair h _ _ _,⟨u.stock.lead,rfl,rfl,rfl,rfl⟩,point_graph⟩,
    ⟨u.stock.pair h _ _ _,⟨u.stock.lead,?_,?_,rfl,rfl⟩,point_graph⟩,?_,
    u.stock.pair h _ _ _,u.fees.wide,ht,?_,?_⟩
  · change (ray3,index) = yard index
    simp [yard,addClass4,scaleClass4,J0Class4,ray3,addCap4,scaleCap4,UClass4]
  · change (ray3,index) = yard index
    simp [yard,addClass4,scaleClass4,J0Class4,ray3,addCap4,scaleCap4,UClass4]
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  · rw [Stock.post,u.stock.pair_fee]
    exact_mod_cast u.fees.trim
  rw [Stock.sky,u.stock.sky_fee]
  exact_mod_cast u.fees.clear
def SoundFracSemi.one (u : SoundFracSemi s hi ss tt) : Ledger :=
  ⟨u.stock.ray 1 1,1,1,by decide,by norm_num⟩

def SoundFracSemi.flat (u : SoundFracSemi s hi ss tt) : Ledger :=
  ⟨u.stock.ray index 0,s.col,542000*s.df/(2*index:ℚ),u.col.pos,by positivity⟩

def SoundFracSemi.shared (u : SoundFracSemi s hi ss tt) : Ledger :=
  ⟨u.stock.frame u.stock.self (point p7000 1) (panel s.D s.W s.p.a s.p.b u.big),
    s.w₃,(s.w₃:ℚ)/s.eta,u.main.pos,by positivity⟩

def SoundFracSemi.thin (u : SoundFracSemi s hi ss tt) : Ledger :=
  ⟨u.stock.frame u.stock.self u.stock.self (basic 1 1),s.thin,1,u.fees.thinp,by norm_num⟩

def SoundFracSemi.windCap (u : SoundFracSemi s hi ss tt) : Bounds :=
  u.stock.frame u.stock.self u.stock.self (point 1 1)

def SoundFracSemi.endSlab (u : SoundFracSemi s hi ss tt) : Slab :=
  if s.dmax = 0 then point 1 1 else panel s.windL s.windL 0 0 le_rfl

def SoundFracSemi.endFee (u : SoundFracSemi s hi ss tt) : Ledger :=
  ⟨u.stock.frame u.stock.self u.stock.self u.endSlab,
   s.eta,
   if s.dmax = 0 then 0 else (s.windK hi : ℚ) / 10000,
   u.fees.etap,
   by split <;> positivity⟩

lemma SoundFracSemi.endFee_w (u : SoundFracSemi s hi ss tt) : u.endFee.w = s.eta := rfl

lemma SoundFracSemi.endFee_rows (u : SoundFracSemi s hi ss tt) (h : Holds s.p R₀) : fourRows R₀ u.endFee.D :=
  u.stock.quad h u.endSlab

private lemma semi_frame_c0 (h : Stock p) (r s t : Slab) : (h.frame r s t).c 0 = p.slot := rfl
private lemma semi_frame_c4 (h : Stock p) (r s t : Slab) : (h.frame r s t).c 4 = t.cls := rfl

lemma SoundFracSemi.endFee_lead (u : SoundFracSemi s hi ss tt) : leClass4 unitClass4 (u.endFee.D.c 0) := by
  change leClass4 unitClass4 ((u.stock.frame u.stock.self u.stock.self u.endSlab).c 0)
  rw [semi_frame_c0]
  exact u.stock.lead

lemma SoundFracSemi.wind_ok (u : SoundFracSemi s hi ss tt) (hs : M.overhead.toNat ≤ hi) :
    WindOK M u.endFee u.windCap := by
  by_cases hz : s.dmax = 0
  · left
    rw [SoundFracSemi.windCap, u.stock.bare_fee, u.endFee_w, ← Nat.cast_mul]
    have hpos : 0 < s.eta * p7000 := Nat.mul_pos u.fees.etap (by decide)
    have hlt : s.p.quad 0 < s.eta * p7000 := (Nat.div_eq_zero_iff.mp hz).resolve_left hpos.ne'
    exact Nat.cast_lt.mpr hlt
  · right
    obtain ⟨hd_lt, hlam⟩ := u.windGuard.resolve_left hz
    have hpos : 0 < s.eta * p7000 := Nat.mul_pos u.fees.etap (by decide)
    have hlt : s.p.quad 0 < (s.dmax + 1) * (s.eta * p7000) := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ (s.p.quad 0) hpos
    have hhk := Nat.add_le_add_left hs 131071
    have hlamM : 1000 * lamMode1 178818 (131071 + M.overhead.toNat) (Slim.box s.windL s.windL) < 129 * p7000 :=
      (Nat.mul_le_mul_left 1000 (lamMode1_mono_k hhk)).trans_lt hlam
    have hKM : Rect.cost M (Slim.box s.windL s.windL) ≤ (s.windK hi : ℚ) / 10000 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Kcost1_mono_k hhk hlam)) (by norm_num)
    have hposL : 1 ≤ (Slim.box s.windL s.windL).1 := by
      change 1 ≤ s.windL; unfold Suite.windL; omega
    have harea : area u.windCap < ((s.dmax + 1 : ℕ) : ℚ) * ((u.endFee.w : ℚ) * p7000) := by
      rw [SoundFracSemi.windCap, u.stock.bare_fee, u.endFee_w, ← Nat.cast_mul, ← Nat.cast_mul]
      exact Nat.cast_lt.mpr hlt
    have hcap4 : leClass4 (Slim.box s.windL s.windL, 0) (u.endFee.D.c 4) := by
      change leClass4 (Slim.box s.windL s.windL, 0) ((u.stock.frame u.stock.self u.stock.self u.endSlab).c 4)
      rw [semi_frame_c4]
      unfold SoundFracSemi.endSlab
      split
      · exact (hz ‹_›).elim
      · exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl⟩
    have hrate : Rect.cost M (Slim.box s.windL s.windL) ≤ u.endFee.rate := by
      change Rect.cost M (Slim.box s.windL s.windL) ≤ if s.dmax = 0 then 0 else (s.windK hi : ℚ) / 10000
      split
      · exact (hz ‹_›).elim
      · exact hKM
    have hvalid : Valid u.endFee.D M u.endFee.rate (Slim.box s.windL s.windL) :=
      ⟨chamber_box le_rfl, hposL, hlamM, hcap4, hrate⟩
    have hlead0 : leClass4 unitClass4 (u.windCap.c 0) := by
      rw [SoundFracSemi.windCap, semi_frame_c0]; exact u.stock.lead
    exact ⟨s.dmax, s.windL, by omega, hd_lt, by unfold Suite.windL; omega,
      harea, hlead0, u.endFee_lead, hvalid⟩

def SoundFracSemi.tables (u : SoundFracSemi s hi ss tt) : Tables :=
  ⟨⟨u.one,u.flat,u.col.original u.stock 0,u.shared⟩,u.thin,u.endFee,
    u.stock.frame u.stock.self u.stock.self u.stock.self⟩

lemma SoundFracSemi.fourth (u : SoundFracSemi s hi ss tt) (h : Holds s.p R₀) : rows R₀ u.shared.D 4 := by
  intro j f hf
  exact (h.size j f hf).mono
    ⟨⟨u.reach,u.width,Nat.div_le_div_right u.width,u.width⟩,le_rfl⟩ le_rfl

lemma SoundFracSemi.ex_scale (u : SoundFracSemi s hi ss tt) :
    leClass4 (scaleClass4 (s.num hi) ((u.main.original u.stock p7000).D.c 4))
      (scaleClass4 s.den (u.shared.D.c 4)) := by
  change leClass4 (scaleClass4 _ (s.surface.big,1))
    (scaleClass4 _ (Slim.box s.D s.W,s.p.a))
  simp only [scaleClass4,scaleCap4,leClass4,leCap4,Iso.big,Slim.box,mul_one]
  refine ⟨⟨u.d,u.w,?_,u.w⟩,u.a⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [mul_left_comm,mul_left_comm 2 s.den,←u.even]
  exact (Nat.mul_le_mul_left _ (Nat.mul_div_le s.surface.W 2)).trans u.w

def SoundFracSemi.exchange (u : SoundFracSemi s hi ss tt) :
    Exchange (u.main.original u.stock p7000).D u.shared.D
      (u.main.original u.stock p7000).rate u.shared.rate := by
  have hw := u.main.pos
  have he := u.fees.etap
  refine ⟨s.num hi,s.den,u.stock.lead,u.ex_scale,Nat.mul_pos (by decide) hw,u.shared.nn,?_⟩
  change (↑(10000*s.w₃:ℕ):ℚ)*(s.surface.K hi/10000:ℚ) ≤
    (↑(s.surface.K hi*s.eta):ℚ)*(s.w₃/s.eta:ℚ)
  push_cast
  field_simp
  exact le_rfl
lemma SoundFracSemi.zone (u : SoundFracSemi s hi ss tt) (hm : RangeOK M) :
    FlatRate M u.flat index s.df := by
  refine ⟨?_,u.fhi,⟨u.fpos,by decide⟩,?_,u.stock.ends _ _⟩
  · change s.df * area (u.stock.ray index 0) + weight index s.col <
      ((s.df+3).choose 3:ℚ) * weight index s.col
    rw [Stock.ray,u.stock.triple_fee]
    have hh := box3.test u.flex
    push_cast at hh
    exact hh
  change (Cstat (b7000+M.overhead.toNat):ℚ)*s.df ≤
    (542000*s.df/(2*index:ℚ))*(2*index:ℚ)
  rw [div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast constant_le hm) (Nat.cast_nonneg _)

lemma SoundFracSemi.survey (u : SoundFracSemi s hi ss tt) (hm : RangeOK M) :
    ScaledCeiling u.thin.D M s.dt s.thin := by
  refine ⟨⟨rfl,rfl⟩,u.tpos,u.thi,?_,?_⟩
  · change s.dt * (area (u.stock.frame u.stock.self u.stock.self (basic 1 1)) / s.thin)
        + p7000 < ((s.dt+3).choose 3:ℚ)*p7000
    rw [u.stock.quad_fee,←mul_div_assoc,div_add' _ _ _ (by exact_mod_cast u.fees.thinp.ne'),
      div_lt_iff₀ (by exact_mod_cast u.fees.thinp),mul_assoc]
    have hh := box3.test u.ample
    push_cast at hh
    exact hh
  exact_mod_cast (Nat.mul_le_mul_right s.dt (constant_le hm)).trans u.tlim
def IsoOK.metricSemi (v : IsoOK p hi w r z) (s : Stock p) (h : Holds p R₀)
    (hs : M.overhead.toNat ≤ hi) (hn : n ≤ p.m) (hr : r < p7000)
    (b₁ : WallSemi R₀ p.m ss tt p.i p.j l) (hl₀ : l ≤ n) (hl : ss*r ≤ tt*(n-l)) :
    MetricSemi R₀ M (v.original s p7000) p.m ss tt n p.i p.j :=
  ⟨_,z.n,l,r,z.small,z.big,s.tri h _ _,v.rate s p7000,v.crown s h p7000,b₁,
    v.compress h hr,hn,hl₀,hl,v.val s p7000 hs,v.reduction,point_graph,point_graph⟩

def IsoOK.columnSemi (v : IsoOK p hi w r z) (s : Stock p) (h : Holds p R₀)
    (hs : M.overhead.toNat ≤ hi) (hn : n ≤ p.m) (hr : r < p7000)
    (b₁ : WallSemi R₀ p.m ss tt p.i p.j l) (hl₀ : l ≤ n) (hl : ss*r ≤ tt*(n-l)) :
    ColumnMetricSemi R₀ M (v.original s 0) p.m ss tt n p.i p.j :=
  ⟨_,z.n,l,r,z.small,z.big,s.tri h _ _,v.rate s 0,v.crown s h 0,b₁,
    v.compress h hr,hn,hl₀,hl,v.val s 0 hs,v.reduction,le_rfl,le_rfl⟩
lemma SoundFracSemi.flat_cost (u : SoundFracSemi s hi ss tt) : u.flat.total ≤ s.flat := by
  change 542000*(s.df:ℚ)/(2*index:ℚ) * area (u.stock.ray index 0) / s.col ≤ _
  rw [Stock.ray,u.stock.triple_fee]
  exact_mod_cast cost_mul (542000*s.df) (s.p.tri index 0) (by decide : 0 < 2*index) u.col.pos

lemma SoundFracSemi.column_cost (u : SoundFracSemi s hi ss tt) :
    (u.col.original u.stock 0).total ≤ s.column hi := by
  change (s.pillar.K hi:ℚ)/10000 * area (u.stock.frame u.stock.self (point 0 1)
    (panel s.pillar.D s.pillar.W 1 0 u.col.box)) / s.col ≤ _
  rw [u.stock.prism_fee]
  exact_mod_cast cost_mul (s.pillar.K hi) (s.p.prism s.pillar.D s.pillar.W 1 0 0)
    (by decide : 0 < 10000) u.col.pos


lemma SoundFracSemi.shared_cost (u : SoundFracSemi s hi ss tt) : u.shared.total ≤ s.shared := by
  change (s.w₃:ℚ)/s.eta * area (u.stock.frame u.stock.self (point p7000 1)
      (panel s.D s.W s.p.a s.p.b u.big)) / s.w₃ ≤ _
  rw [u.stock.prism_fee,div_mul_eq_mul_div,mul_comm (↑s.w₃:ℚ),mul_div_right_comm,
    mul_div_cancel_right₀ _ (by exact_mod_cast u.main.pos.ne')]
  exact up_bound _ u.fees.etap

lemma SoundFracSemi.once (u : SoundFracSemi s hi ss tt) : u.one.total = (s.p.tri 1 1:ℚ) := by
  change 1 * area (u.stock.ray 1 1) / 1 = _
  rw [Stock.ray,u.stock.triple_fee,one_mul,div_one]

lemma SoundFracSemi.wind_cost (u : SoundFracSemi s hi ss tt) : u.endFee.total ≤ s.windCost hi := by
  unfold SoundFracSemi.endFee SoundFracSemi.endSlab Suite.windCost Ledger.total
  dsimp only
  split
  · simp
  · rw [u.stock.wind_fee]
    exact_mod_cast cost_mul (s.windK hi) (12 * s.p.a * s.p.b * s.p.mix s.windL s.windL)
      (by decide : 0 < 10000) u.fees.etap

lemma SoundFracSemi.last_two (u : SoundFracSemi s hi ss tt) :
    u.thin.total + (u.endFee.total + area u.tables.last/s.tail) ≤
    (up (s.p.quad 1) s.thin:ℚ) + ((s.windCost hi : ℚ) + up s.p.all s.tail) := by
  refine add_le_add ?_ (add_le_add u.wind_cost ?_)
  · change 1 * area (u.stock.frame u.stock.self u.stock.self (basic 1 1))/s.thin ≤ _
    rw [one_mul,u.stock.quad_fee]
    exact up_bound _ u.fees.thinp
  · change area (u.stock.frame u.stock.self u.stock.self u.stock.self)/s.tail ≤ _
    rw [u.stock.all_fee]
    exact up_bound _ u.fees.tailp
end Route
end Ladder
end Rect
end
end Koala7054
