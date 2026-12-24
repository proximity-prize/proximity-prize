import ProximityPrize.SubmissionLower.FractionLedgerSemi7063
import ProximityPrize.SubmissionLower.UltraFractionRingCapSemi
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1140000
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
local instance fractionCoveringSemiRing : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {Δ A : Finset K} {γ : K}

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


open Koala6979.Solve15 (branches branch_mem cut cut_le here local_upper)
variable {G : List (Move × System)} {levels : List ℕ} {l' : List Poly5}
variable {ss tt : ℕ}
lemma JointBookSemi.right {n2 : ℕ} (h : JointBookSemi R₀ M T₀ m ss tt n n2 d b) (cap : RingCapSemi R₀ ss tt m n d b T₀)
    (hw : Quay π m W) (ha : Good R₀ d b W) (hp : BelowPoint W) :
    T₀.thin.w ≤ times4 π W := by
  obtain ⟨a,i,f,r,s,g,_,hr,hg,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha.1 le_rfl
  have h2 := hr.second.le ha.2 le_rfl
  apply MixedFlowFrac.broadSemi cap.mixed cap.positive cap.ratio ⟨hr.head,hr.mid,hr.tail⟩ hg hw.here hL hw.dim cap.small (h1.trans (cap.four.trans cap.step)) (h2.trans (cap.three.trans cap.step)) cap.step
  exact h.low.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (semiGap_mono cap.positive cap.ratio (Nat.sub_le_sub_left h1 _))) (semiGap_mono cap.positive cap.ratio (Nat.sub_le_sub_left h2 _)))))
lemma PortfolioSemi.column {n2 : ℕ} (h : PortfolioSemi R₀ M T₀.B m ss tt n n2 d b)
    (cap : RingCapSemi R₀ ss tt m n d b T₀)
    (hh : DeepFrac R₀ ss tt m) (hw : Port π m W)
    (ha : Good R₀ d b W) (hp : BelowPoint W) (hv : movingAt (liftIdeal W) 3) :
    T₀.B.column.w ≤ times3 π W := by
  obtain ⟨a,k,f,r,s,_,_,hr,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha.1 le_rfl
  have h2 := hr.second.le ha.2 le_rfl
  have ht := cap.step
  have hm := cap.small
  apply hh.columnSemi cap.mixed cap.positive cap.ratio ⟨hr.head,hr.mid,hr.tail⟩ cap.step (h1.trans cap.four) (h2.trans cap.three) hw.here hL hv hw.dim (by omega)
  exact h.cost.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (semiGap_mono cap.positive cap.ratio (Nat.sub_le_sub_left h1 _))) (semiGap_mono cap.positive cap.ratio (Nat.sub_le_sub_left h2 _))))
namespace Pool
structure CoveringSemi (U : Pool) (M : P1.ModelAt 35619 u del) (T₀ : Tables) (m ss tt n n2 d b v : ℕ) where
  book : ∀ V, JointBookSemi (U.atV V) M T₀ m ss tt n n2 d b
  cap : ∀ V, RingCapSemi (U.atV V) ss tt m n d b T₀
  deep : ∀ V, DeepFrac (U.atV V) ss tt m
  extra : ∀ V, RescueSemi (U.atV V) T₀.B.surface.D T₀.B.surface.rate m ss tt n2
  same : ∀ V, (cap V).v = v

lemma CoveringSemi.scope {n2 : ℕ} (h : CoveringSemi U M T₀ m ss tt n n2 d b v)
    (ha : Allowed U m d b (mark M F γ)) (hl : W ≤ mark M F γ) :
    U.Scope d b n m W :=
  ⟨fun V hv => ha.clear V (hv.trans hl),(h.cap W).four,(h.cap W).three,
    (h.cap W).step,_,_,hl⟩
lemma CoveringSemi.final {n2 : ℕ} (h : CoveringSemi U M T₀ m ss tt n n2 d b v)
    (ha : Allowed U m d b (mark M F γ))
    (h2 : U.noStop (mark M F γ) 2 n) (h1 : U.noStop (mark M F γ) 1 m) :
    stopPaid (mark M F γ) U.step5 v := by
  obtain ⟨hp,f,r,s,t,z,hr,ht,hz,hw⟩ := End.select (point_prime _ _) (dim_point _ _)
    ha.finish h2 h1 (h.scope ha le_rfl)
  let V := mark M F γ
  let cap := h.cap V
  refine ⟨hp,?_⟩
  rw [←h.same V]
  exact DeepFrac.fiveFixedSemi (h.deep V) cap.mixed cap.positive cap.ratio hr ht hz ha.finish hw cap.small (cap.four.trans cap.step) (cap.three.trans cap.step) cap.step cap.last
lemma CoveringSemi.curve {n2 : ℕ} (h : CoveringSemi U M T₀ m ss tt n n2 d b v)
    (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (hA : A ⊆ Γ) (hw : U.Curve n m W)
    (hl : link M F W γ) (ha : Allowed U m d b (mark M F γ)) :
    U.receipt v n m T₀ A M F γ := by
  let book := h.book W
  let cap := h.cap W
  have sc := h.scope ha hl
  obtain ⟨hp,f,r,s,t,hi,ht,hw'⟩ := hw.select sc
  have hq := hw.quay (ρ:=U.localPilot W n) sc
  have hW := ha.clear W hl
  let Δ := A.filter (link M F W)
  by_cases hx : 1 < Δ.card ∧ (∃ x y, Axes (liftIdeal W) x y)
  · have hc := cap.secondary (h.deep W) hq hW.1 hW.2 sc.below hx.2
    have H := DeepFrac.unconditionalSemi (h.deep W) cap.mixed cap.positive cap.ratio hi ht (cap.four.trans cap.step) (cap.three.trans cap.step) cap.step hw.fix hw'
      hw.dim hx.2 cap.small cap.cost4
    by_cases hg : graph parameter ∈ W
    · refine .inr (.inr (.inl (ticket.get hp hl hq.limit H (Costs.filter_all ?_))))
      exact book.windCap.graph_count rule hm hq book.along book.tail hc
        ((filter_subset _ _).trans hA) hx.1 (fun _ hz => (mem_filter.mp hz).2) hg
    · exact .inl (.inr (.inr (.inr (shared.curve hw hp hl H book.price hA book.first.main.pay hg))))
  have H := MixedFlowFrac.broadSemi cap.mixed cap.positive cap.ratio hi ht hw.fix hw' hw.dim cap.small (cap.four.trans cap.step) (cap.three.trans cap.step) cap.step book.low
  refine .inr (.inl (ticket.get hp hl hq.limit H ?_))
  intro E hE ho
  have h0 := book.one
  rw [h0,one_mul]
  have hsize := (le_div_iff₀' (Nat.cast_pos.mpr T₀.thin.pos : (0:ℚ) < T₀.thin.w)).mpr
    (hq.scaled book.thin (book.right cap hq hW sc.below))
  refine book.lim.pass hm hw.prime hq.limit hw.dim hsize (hE.trans hA) ho ?_
  exact fun hc hw => hx ⟨hc.trans_le (card_le_card (fun γ hγ =>
    mem_filter.mpr ⟨hE hγ,ho γ hγ⟩)),hw⟩
lemma CoveringSemi.surface {n2 : ℕ} (h : CoveringSemi U M T₀ m ss tt n n2 d b v)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hA : A ⊆ Γ)
    (hw : U.Surface n W) (hl : link M F W γ) (hγ : γ ∈ A)
    (ha : ∀ y ∈ A, Allowed U m d b (mark M F y)) :
    U.invoice n m T₀.B A (link M F) γ := by
  let book := (h.book W).first
  let cap := h.cap W
  have sc := h.scope (ha γ hγ) hl
  obtain ⟨hp,f,r,s,hi,hw'⟩ := hw.select sc
  have hq := hw.port (ρ:=U.localPilot W n) sc
  have hW := sc.clear W le_rfl
  let E := A.filter (link M F W)
  have hE : E ⊆ Γ := (filter_subset _ _).trans hA
  have hon : ∀ y ∈ E, W ≤ mark M F y := fun _ he => (mem_filter.mp he).2
  have hek : ∀ y ∈ E, Allowed U m d b (mark M F y) := fun _ he => ha _ (mem_filter.mp he).1
  by_cases he : 1 < E.card
  · have hy := y_varies hw.prime hon he hE
    obtain ⟨h1,h2⟩ := cap.primary (h.deep W) hq hW.1 hW.2 sc.below
    have hn := lt_of_le_of_lt cap.step cap.small
    by_cases hv : movingAt (liftIdeal W) 4
    · rcases hq.spatial book.rows (h1 hv) book.j T₀.B.flat.pos book.small hy with hx|hx
      · have H := DeepFrac.bill3Semi (h.deep W) cap.positive cap.ratio hi cap.step cap.four cap.three hw.fix hw' hx hn cap.cost3
        refine .inr (.inr (.inr (shared.surface hw hp hl H (Costs.filter_all ?_))))
        exact Pool.surfaceSemi (fun V => h.deep V) (fun V => (h.book V).first.main)
          h.extra book.hsn rule hm hq (h2 hx) hE hon hek he
      have H := DeepFrac.flatSemi (h.deep W) cap.mixed cap.positive cap.ratio hi cap.step cap.four cap.three hw.fix hw' hv hw.dim hn cap.flat
      exact .inr (.inl (ticket.get hp hl hq.bound H
        (Costs.filter_all (book.zone.adaptive hm hE hq book.flat (h1 hv) hv hx hon))))
    obtain ⟨hpill,hv'⟩ := liveSemi book hq hl hv hy
    have ht := book.column cap (h.deep W) hq hW sc.below hv'
    have H := DeepFrac.columnSemi (h.deep W) cap.mixed cap.positive cap.ratio hi cap.step cap.four cap.three hw.fix hw' hv' hw.dim hn book.cost
    refine .inr (.inr (.inl (ticket.get hp hl hq.bound H (Costs.filter_all ?_))))
    exact book.col.pool (h.deep W) rule hm hq hpill ht hE hon hek he
  have H : T₀.B.one.w ≤ visit W U.step3 ⊥ := by
    rw [book.low]
    exact (hp.from_bot (n:=2) hw.prime rfl).2.2
  refine .inl (ticket.get hp hl hq.bound H (Costs.filter_all ?_))
  exact (show (E.card:ℚ) ≤ 1 by exact_mod_cast le_of_not_gt he).trans
    (one_le_mul_of_one_le_of_one_le book.cheap (mass_minimum book.uni hw.prime hq.bound hw.dim))
theorem CoveringSemi.count {n2 : ℕ} (h : CoveringSemi U M T₀ m ss tt n n2 d b v)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hA : A ⊆ Γ)
    (ha : ∀ γ ∈ A, Allowed U m d b (mark M F γ)) :
    (A.card:ℚ) ≤ jointTotal T₀ v := by
  have hv : 0 < v := (h.same ⊥) ▸ (h.cap ⊥).vp
  apply receipt.costSemi (F:=F) hv h.book hA A (Subset.refl _)
  intro γ hγ
  rcases U.cases_at (mark M F γ) m n with ⟨W,hw,hl⟩|⟨W,hw,hl⟩|⟨h2,h1⟩
  · exact .inl (h.surface rule hm hA hw hl hγ ha)
  · exact h.curve rule hm hA hw hl (ha γ hγ)
  exact .inr (.inr (.inr (h.final (ha γ hγ) h2 h1)))
end Pool
end Ladder
end Rect
end
end Koala7054
