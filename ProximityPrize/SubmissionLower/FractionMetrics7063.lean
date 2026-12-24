import ProximityPrize.SubmissionLower.BookRectMetricRouteBundle7054
import ProximityPrize.SubmissionLower.FractionCompress7063
import ProximityPrize.SubmissionLower.UltraPhysicalStrong
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 950000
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
local instance FractionMetrics7063Ring : CommRing Poly5 := inferInstance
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
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

variable {S : Ledger} {R₁ : Ramp}

variable {U : Pool} {ρ : Pilot (U.atV W) n}
variable {ss tt : ℕ}
structure WallFrac (R₀ : Ramp) (m ss tt d b i : ℕ) where
  bar : Bounds
  index : ℕ
  mu : ℕ
  early : d ≤ i
  late : b ≤ i
  step : i ≤ m
  cap : i < 4000
  high : 0 < tt
  ratio : tt ≤ ss
  dual : StrongFrac R₀ ss tt m
  rows : threeRows R₀ bar
  pair : PairCap bar index
  low : 10001*ss^2*tt*mu ≤ 10000*((tt*i+1)*(tt*(i-d)+1)*(tt*(i-b)+1))
  short : area bar < (mu:ℚ) * (p7000 * (2*index:ℚ))
  exclude : ∀ {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K} {F : P1.FamilyAt 178818 M Γ} {W : Ideal Poly5} {Δ : Finset K},
    DeepFrac R₀ ss tt m → W.IsPrime → d5 W = 2 → baseOf (R₀.floor i) W → Good R₀ d b W → 1 < Δ.card →
    (∀ γ ∈ Δ, W ≤ mark M F γ) → graph parameter ∉ W

lemma WallFrac.clear (h : WallFrac R₀ m ss tt d b i) (hh : DeepFrac R₀ ss tt m)
    (hp : C.IsPrime) (hd : d4 C = 1) (ha : Good R₀ d b (locus parameter C))
    (hc : 1 < Δ.card) (hon : ∀ γ ∈ Δ, locus parameter C ≤ mark M F γ) : clearOn R₀ i C := by
  intro Q hq hl hb
  have hQ := locus_prime hq parameter
  have hg : locus parameter Q ≤ locus parameter C := Ideal.comap_mono hl
  by_contra hn
  have hne : ¬ locus parameter C ≤ locus parameter Q := by
    intro he
    apply hn
    simpa only [locus_comap] using Ideal.comap_mono (f:=Polynomial.C) he
  have h1 := strict_dim hQ (locus_prime hp parameter) (lt_of_le_not_ge hg hne)
  rw [locus_dim,hd] at h1
  have h2 : d5 (locus parameter Q) = 2 := by
    refine le_antisymm (le_of_not_gt (fun h₃ => ?_)) h1
    exact (ha.2.raise h.late le_rfl) _ hQ hg h₃ hb
  exact h.exclude hh hQ h2 hb (ha.along hg) hc
    (fun γ hγ => hg.trans (hon γ hγ)) (graph_mem _ _)
lemma DeepFrac.mark_power (hh : DeepFrac R₀ ss tt m) (hts : tt ≤ ss)
    (hb : baseOf (R₀.floor m) (mark M F γ))
    (hf : f ∈ R₀.floor n) (hnm : n ≤ m) (hr : ss*r ≤ tt*(m-n)) (hp : r < p7000) :
    f ∈ (mark M F γ)^(r+1) := by
  have : (mark M F γ).IsPrime := point_prime _ _
  have hp' : (liftIdeal (mark M F γ)).IsPrime := Ideal.map_isPrime_of_equiv _
  have hs := smooth_mark (M:=M) (F:=F) (γ:=γ)
  have hh' := contact_five (r:=r) (q:=pack BaseField f) (W:=mark M F γ) (by decide : 0 < 1)
    (fun w hw => hh le_rfl hb hf w hnm ((wordWtFrac_le_length hts w).trans ((Nat.mul_le_mul_left ss (by simpa using hw)).trans hr)))
  rw [←mem_pack (K:=BaseField),Ideal.map_pow]
  exact Fifth.five_in_power hp' hp hh'
structure MetricFrac (R₀ : Ramp) (M : P1.ModelAt 35579 u del) (R : Ledger)
    (m ss tt n d b : ℕ) where
  limit : Bounds
  j : ℕ
  start : ℕ
  marks : ℕ
  small : Cap4
  closed : Cap4
  rows : threeRows R₀ R.D
  rate : RateOK R.D R.rate
  ceil : Crown R₀ limit R.w j
  wall : WallFrac R₀ m ss tt d b start
  comp : Compress R₀ j marks small closed
  hi : n ≤ m
  earlyGap : start ≤ n
  gap : ss*marks ≤ tt*(n-start)
  val : Valid R.D M R.rate closed
  fit : StrongFit small closed j
  pay : Size (graph parameter) (R.D.c 3) (R.D.b 3)
  cut : Size (graph parameter) (limit.c 3) (limit.b 3)

lemma MetricFrac.count (h : MetricFrac R₀ M R m ss tt n d b) (hh : DeepFrac R₀ ss tt m)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hp : Port π m W) (ht : R.w ≤ times3 π W)
    (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (ha : ∀ γ ∈ Δ, Good R₀ d b (mark M F γ)) (hc : 1 < Δ.card) :
    (Δ.card:ℚ) ≤ R.rate * mass R.D.shape W {3,4} := by
  obtain ⟨γ,hγ⟩ := card_pos.mp (show 0 < Δ.card by omega)
  have hg := h.wall.exclude hh hp.prime hp.dim (base_weaken hp.here h.earlyGap)
    ((ha _ hγ).along (hon _ hγ)) hc hon
  refine surface_price h.rate hp.prime hp.bound hg hp.dim h.pay rule hm ?_ hs (Subset.refl Δ) hon
  intro V hv hx E he hn hq
  obtain ⟨ee,dv,hWV⟩ := on_parameter hv hp.prime hp.dim hg
  have h₁ := h.ceil.fiber hp ht hg h.cut hv
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < E.card by omega)
  have hs' := h.wall.clear hh hx.hp dv
    ((ha z (he hz)).along (ee.ge.trans (hq z hz))) hn
    (fun y hy => ee.ge.trans (hq y hy))
  exact hx.reduced h.val h.ceil.small h₁ (h.comp.useFrac h.val hh h.hi hp.here h.earlyGap h.wall.ratio h.gap (hWV.trans ee.le)
    hx h.ceil.small h₁ hs') h.fit
lemma MetricFrac.convert (h : MetricFrac R₀ M R m ss tt n d b) (hcvt : Exchange R.D S.D R.rate S.rate)
    (hg' : Size (graph parameter) (S.D.c 3) (S.D.b 3)) (hh : DeepFrac R₀ ss tt m)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hp : Port π m W) (ht : R.w ≤ times3 π W)
    (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (ha : ∀ γ ∈ Δ, Good R₀ d b (mark M F γ)) (hc : 1 < Δ.card) :
    (Δ.card:ℚ) ≤ S.rate * mass S.D.shape W {3,4} := by
  obtain ⟨γ,hγ⟩ := card_pos.mp (show 0 < Δ.card by omega)
  have hg := h.wall.exclude hh hp.prime hp.dim (base_weaken hp.here h.earlyGap)
    ((ha _ hγ).along (hon _ hγ)) hc hon
  refine hcvt.bill h.rate hp.prime hp.bound hg hp.dim hg' rule hm ?_ hs (Subset.refl Δ) hon
  intro V hv hx E he hn hq
  obtain ⟨ee,dv,hWV⟩ := on_parameter hv hp.prime hp.dim hg
  have h₁ := h.ceil.fiber hp ht hg h.cut hv
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < E.card by omega)
  have hs' := h.wall.clear hh hx.hp dv
    ((ha z (he hz)).along (ee.ge.trans (hq z hz))) hn
    (fun y hy => ee.ge.trans (hq y hy))
  exact hx.reduced h.val h.ceil.small h₁ (h.comp.useFrac h.val hh h.hi hp.here h.earlyGap h.wall.ratio h.gap (hWV.trans ee.le)
    hx h.ceil.small h₁ hs') h.fit



structure SharedMetricFrac (R₀ : Ramp) (M : P1.ModelAt 35579 u del) (S : Ledger)
    (m ss tt n d b : ℕ) where
  orig : Ledger
  cost : MetricFrac R₀ M orig m ss tt n d b
  same : orig.w = S.w
  rows : threeRows R₀ S.D
  fourth : Ladder.rows R₀ S.D 4
  factor : Exchange orig.D S.D orig.rate S.rate
  pay : Size (graph parameter) (S.D.c 3) (S.D.b 3)

lemma SharedMetricFrac.put (h : SharedMetricFrac R₀ M R m ss tt n d b)
    (hh : DeepFrac R₀ ss tt m) (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hp : Port π m W) (ht : R.w ≤ times3 π W) (hs : A ⊆ Γ)
    (hl : linkAt R₀ m M F W γ) (ha : ∀ γ ∈ A, Good R₀ d b (mark M F γ))
    (hc : Many R₀ m M F A W) : jointBill π m R A (linkAt R₀ m M F) γ := by
  apply jointBill.surface hp hl ht
  apply Costs.filter_all
  refine h.cost.convert (F:=F) h.factor h.pay hh rule hm hp (by rw [h.same];exact ht)
    ((filter_subset _ _).trans hs) ?_ ?_ hc
  · exact fun _ hγ => (mem_filter.mp hγ).2.1
  · exact fun _ hγ => ha _ (mem_filter.mp hγ).1
structure ColumnMetricFrac (R₀ : Ramp) (M : P1.ModelAt 35579 u del) (R : Ledger)
    (m ss tt n d b : ℕ) where
  limit : Bounds
  j : ℕ
  start : ℕ
  marks : ℕ
  small : Cap4
  closed : Cap4
  rows : threeRows R₀ R.D
  rate : RateOK R.D R.rate
  ceil : Crown R₀ limit R.w j
  wall : WallFrac R₀ m ss tt d b start
  comp : Compress R₀ j marks small closed
  hi : n ≤ m
  earlyGap : start ≤ n
  gap : ss*marks ≤ tt*(n-start)
  val : Valid R.D M R.rate closed
  fit : StrongFit small closed j
  pay : 1 ≤ R.D.b 3
  cut : 1 ≤ limit.b 3

lemma ColumnMetricFrac.count (h : ColumnMetricFrac R₀ M R m ss tt n d b) (hh : DeepFrac R₀ ss tt m)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hp : Port π m W) (hcyl : pillar W)
    (ht : R.w ≤ times3 π W) (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (ha : ∀ γ ∈ Δ, Good R₀ d b (mark M F γ)) (hc : 1 < Δ.card) :
    (Δ.card:ℚ) ≤ R.rate * mass R.D.shape W {3,4} := by
  have h₁ : curveDeg4 (ordinary W) UClass4 ≤ (h.j:ℚ) := by
    have hx := hcyl.bound hp.prime hp.bound hp.dim h.ceil.lead h.cut
    rw [h.ceil.last] at hx
    refine hx.trans (le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr h.ceil.pos : (0:ℚ) < R.w))
    exact (hp.scaled h.ceil.rows ht).trans h.ceil.limit
  have hcost := hcyl.bound hp.prime hp.bound hp.dim h.rate.lead h.pay
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost (zero_le_one.trans h.rate.rate))
  have hd : d4 (ordinary W) = 1 := by have := hcyl.dim hp.prime;rw [hp.dim] at this;omega
  refine h.rate.use rule hm (hp.prime.comap _) hd hs (fun γ hγ => at_ordinary (hon γ hγ)) ?_
  intro hx _
  have he (y : K) (hy : y ∈ Δ) : locus parameter (ordinary W) ≤ mark M F y := by
    rw [hcyl.face]
    exact sup_le (hon _ hy) ((Ideal.span_singleton_le_iff_mem _).mpr (graph_mem _ _))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Δ.card by omega)
  have hr := h.wall.clear hh hx.hp hd ((ha z hz).along (he z hz)) hc he
  have hW : W ≤ locus parameter (ordinary W) := by rw [hcyl.face];exact le_sup_left
  exact hx.reduced h.val h.ceil.small h₁ (h.comp.useFrac h.val hh h.hi hp.here h.earlyGap h.wall.ratio h.gap hW hx h.ceil.small h₁ hr) h.fit
structure RescueFrac (R₀ : Ramp) (D : Bounds) (κ : ℚ) (m ss tt n : ℕ) where
  r : ℕ
  ep : 0 < tt
  ratio : tt ≤ ss
  start : n ≤ m
  cap : ss*r ≤ tt*(m-n)
  small : r < p7000
  adequate : 1 ≤ κ * (r+1)
  fit : rows R₀ D 4

lemma RescueFrac.fee (h : RescueFrac R₀ D κ m ss tt n) (hh : DeepFrac R₀ ss tt m)
    (hk : 0 ≤ κ) (hd : Δ ⊆ Γ)
    (hp : W.IsPrime) (hw : d5 W = 1) (hb : Bound W 1)
    (hs : ¬baseOf (R₀.floor n) W) (hl : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (hq : ∀ γ ∈ Δ, baseOf (R₀.floor m) (mark M F γ)) :
    (Δ.card:ℚ) ≤ κ * mass D.shape W {4} := by
  unfold baseOf at hs
  push Not at hs
  obtain ⟨f,hf,ha⟩ := hs
  have hi : Set.InjOn (mark M F) (Δ : Set K) :=
    (point_inj parameter).comp_injOn ((Koala7000.StaticDiff.jetPoint_injOn M F).mono
      (show (Δ : Set K) ⊆ Γ from hd))
  have mem (γ) (hγ : γ ∈ Δ) : f ∈ mark M F γ :=
    hq γ hγ _ (R₀.rises h.start hf)
  have hm (γ) (hγ : γ ∈ Δ) : (W ⊔ Ideal.span {f}).IsMinimalPrime (mark M F γ) :=
    min_point hp hw (hl γ hγ) ha (mem γ hγ)
  have hpay := divisor D.shape W ∅ 4 hp (by simp) (by simpa using hb)
    f (D.fits _ (h.fit _ _ hf)) ha Δ (mark M F) (fun _ => h.r+1) hi (fun γ hγ =>
      ⟨hm γ hγ,thick_length hp (point_prime _ _)
        (lt_of_le_not_ge (hl γ hγ) (fun he => ha (he (mem γ hγ))))
        (sup_le_sup le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr
          (hh.mark_power h.ratio (hq γ hγ) hf h.start h.cap h.small)))⟩)
  calc
    _ = 1 * (Δ.card : ℚ) := (one_mul _).symm
    _ ≤ (κ * (h.r+1)) * (Δ.card : ℚ) := mul_le_mul_of_nonneg_right h.adequate (by positivity)
    _ = κ * ∑ _ ∈ Δ, ((↑(h.r+1:ℕ):ℚ) * 1) := by simp [mul_assoc,mul_comm,add_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hpay) hk
      exact sum_le_sum fun γ hγ => mul_le_mul_of_nonneg_left
        (mass_one D.shape (after_prime (d:=0) hp hb ha (hm γ hγ).le)
          (point_proper parameter _)) (Nat.cast_nonneg _)
lemma SharedMetricFrac.fiber {n₂ : ℕ} (h : SharedMetricFrac (U.atV V) M R m ss tt n₂ d b)
    (hh : DeepFrac (U.atV V) ss tt m)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hp : Port ρ m W) (ht : R.w ≤ times3 ρ W)
    (hg : graph parameter ∉ W) (hv : trait W (graph parameter) V)
    (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, V ≤ mark M F γ)
    (ha : ∀ γ ∈ Δ, Allowed U m d b (mark M F γ))
    (hb : U.finish n₂ V) :
    (Δ.card:ℚ) ≤ R.rate * mass R.D.shape V {4} := by
  obtain ⟨ee,dv,hWV⟩ := on_parameter hv hp.prime hp.dim hg
  have bv := after_prime hp.prime (d:=1) hp.bound hg hv.le
  have pp : (ordinary V).IsPrime := hv.isPrime.comap _
  have hx := mass_curve R.D h.factor.cover parameter (small_curve pp dv).1
    (show Bound (locus parameter (ordinary V)) 1 by rwa [←ee])
  rw [←ee] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx h.factor.nonneg)
  refine le_trans ?_ (h.factor.price (small_curve pp dv).1)
  refine h.cost.rate.use rule hm pp dv hs (fun γ hγ => at_ordinary (hon γ hγ)) ?_
  intro hx hn
  have h₁ := (h.cost.ceil.along hWV).fiber hp (by rw [h.same];exact ht) hg h.cost.cut hv
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Δ.card by omega)
  have hgood := (ha z hz).clear V (hon _ hz)
  have hs' := h.cost.wall.clear hh hx.hp dv (hgood.along ee.ge) hn
    (fun y hy => ee.ge.trans (hon y hy))
  exact hx.reduced h.cost.val h.cost.ceil.small h₁
    (h.cost.comp.useFrac h.cost.val hh h.cost.hi hb h.cost.earlyGap h.cost.wall.ratio h.cost.gap ee.le hx h.cost.ceil.small h₁ hs') h.cost.fit
lemma ColumnMetricFrac.pool (h : ColumnMetricFrac (U.atV W) M R m ss tt n d b) (hh : DeepFrac (U.atV W) ss tt m)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hp : Port ρ m W) (hcyl : pillar W)
    (ht : R.w ≤ times3 ρ W) (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (ha : ∀ γ ∈ Δ, Allowed U m d b (mark M F γ)) (hc : 1 < Δ.card) :
    (Δ.card:ℚ) ≤ R.rate * mass R.D.shape W {3,4} := by
  have h₁ : curveDeg4 (ordinary W) UClass4 ≤ (h.j:ℚ) := by
    have hx := hcyl.bound hp.prime hp.bound hp.dim h.ceil.lead h.cut
    rw [h.ceil.last] at hx
    refine hx.trans (le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr h.ceil.pos : (0:ℚ) < R.w))
    exact (hp.scaled h.ceil.rows ht).trans h.ceil.limit
  have hcost := hcyl.bound hp.prime hp.bound hp.dim h.rate.lead h.pay
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost (zero_le_one.trans h.rate.rate))
  have hd : d4 (ordinary W) = 1 := by have := hcyl.dim hp.prime;rw [hp.dim] at this;omega
  refine h.rate.use rule hm (hp.prime.comap _) hd hs (fun γ hγ => at_ordinary (hon γ hγ)) ?_
  intro hx _
  have he (y : K) (hy : y ∈ Δ) : locus parameter (ordinary W) ≤ mark M F y := by
    rw [hcyl.face]
    exact sup_le (hon _ hy) ((Ideal.span_singleton_le_iff_mem _).mpr (graph_mem _ _))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Δ.card by omega)
  have hl := (ha z hz).clear _ (he z hz)
  rw [U.face W] at hl
  have hr := h.wall.clear hh hx.hp hd hl hc he
  have hW : W ≤ locus parameter (ordinary W) := by rw [hcyl.face];exact le_sup_left
  exact hx.reduced h.val h.ceil.small h₁ (h.comp.useFrac h.val hh h.hi hp.here h.earlyGap h.wall.ratio h.gap hW hx h.ceil.small h₁ hr) h.fit



lemma Pool.surfaceFrac {n₂ : ℕ} (hh : ∀ V, DeepFrac (U.atV V) ss tt m)
    (shared : ∀ V, SharedMetricFrac (U.atV V) M R m ss tt n₂ d b)
    (extra : ∀ V, RescueFrac (U.atV V) R.D R.rate m ss tt n₂)
    (hsn : (shared W).cost.start ≤ n)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hp : Port ρ m W) (ht : R.w ≤ times3 ρ W)
    (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (ha : ∀ γ ∈ Δ, Allowed U m d b (mark M F γ))
    (hc : 1 < Δ.card) :
    (Δ.card:ℚ) ≤ R.rate * mass R.D.shape W {3,4} := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Δ.card by omega)
  have hg := (shared W).cost.wall.exclude (hh W) hp.prime hp.dim
    (base_weaken hp.here hsn)
    ((ha _ hz).clear _ (hon _ hz)) hc hon
  refine cut_sum hp.prime hp.bound hg (shared W).pay R.nn hon ?_
  intro V hv E he hq
  by_cases hb : U.finish n₂ V
  · exact (shared V).fiber (hh V) rule hm hp ht hg hv (he.trans hs) hq
      (fun y hy => ha y (he hy)) hb
  obtain ⟨ee,dv,_⟩ := on_parameter hv hp.prime hp.dim hg
  have hd : d5 V = 1 := by rw [ee,locus_dim];exact dv
  exact (extra V).fee (hh V) R.nn (he.trans hs) hv.isPrime hd
    (after_prime hp.prime hp.bound hg hv.le) hb hq
    (fun y hy => U.attach (ha y (he hy)).finish (hq y hy))
end Ladder
end Rect
end
end Koala7054
