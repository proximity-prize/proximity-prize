import ProximityPrize.SubmissionLower.BookRectMetricPoolRoute7054
import ProximityPrize.SubmissionLower.BookRectPlaneMinimum7054
import ProximityPrize.SubmissionLower.BookRectScreenFork7054

set_option autoImplicit false
set_option Elab.async false

section RectMetricPoolPillar7054

set_option maxHeartbeats 870000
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
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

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

namespace Pool

lemma live {q₀ : ℕ} (h : Portfolio R₀ M B m e q₀ n d b) (hw : Port π m W)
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


lemma Covering.final {q₀ : ℕ} (h : Covering U M T₀ m e q₀ n d b v)
    (ha : Allowed U m d b (mark M F γ))
    (h2 : U.noStop (mark M F γ) 2 n) (h1 : U.noStop (mark M F γ) 1 m) :
    stopPaid (mark M F γ) U.step5 v := by
  obtain ⟨hp,f,r,s,t,z,hr,ht,hz,hw⟩ := End.select (point_prime _ _) (dim_point _ _)
    ha.finish h2 h1 (h.scope ha le_rfl)
  let V := mark M F γ
  let cap := h.cap V
  refine ⟨hp,?_⟩
  rw [←h.same V]
  exact Deep.fiveFixed (h.deep V) cap.flow cap.qpos cap.qe cap.qsmall hr ht hz ha.finish hw cap.small cap.last

end Pool

end Ladder
end Rect

end
end Koala7054

end RectMetricPoolPillar7054

section RectMetricPoolCurve7054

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
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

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

namespace Pool

lemma Covering.curve {q₀ : ℕ} (h : Covering U M T₀ m e q₀ n d b v)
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
    have hg := hq.proper book.along book.tail book.block hc hx.1
      (fun _ hz => (mem_filter.mp hz).2 : ∀ z ∈ Δ, W ≤ mark M F z)
    have H := Deep.unconditionalFixed (h.deep W) cap.flow cap.qpos cap.qe hi ht hw.fix hw'
      hw.dim hx.2 cap.small cap.cost4
    exact .inl (.inr (.inr (.inr (shared.curve hw hp hl H book.price hA book.first.main.pay hg))))
  have hepos : 0 < e := by have := cap.qpos; have := cap.qe; omega
  have H := Strong.broadFixed cap.flow hepos hi ht hw.fix hw' hw.dim cap.small book.low
  refine .inr (.inl (ticket.get hp hl hq.limit H ?_))
  intro E hE ho
  have h0 := book.one
  rw [h0,one_mul]
  have hsize := (le_div_iff₀' (Nat.cast_pos.mpr T₀.thin.pos : (0:ℚ) < T₀.thin.w)).mpr
    (hq.scaled book.thin (book.right cap hq hW sc.below))
  refine book.lim.pass hm hw.prime hq.limit hw.dim hsize (hE.trans hA) ho ?_
  exact fun hc hw => hx ⟨hc.trans_le (card_le_card (fun γ hγ =>
    mem_filter.mpr ⟨hE hγ,ho γ hγ⟩)),hw⟩

end Pool

end Ladder
end Rect

end
end Koala7054

end RectMetricPoolCurve7054

section RectMetricPoolSurface7054

set_option maxHeartbeats 1460000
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
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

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

namespace Pool

lemma Covering.surface {q₀ : ℕ} (h : Covering U M T₀ m e q₀ n d b v)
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
      · have H := Deep.bill3Fixed (h.deep W) cap.qpos cap.qe hi cap.step hw.fix hw' hx hn cap.cost3
        refine .inr (.inr (.inr (shared.surface hw hp hl H (Costs.filter_all ?_))))
        exact Pool.surface (fun V => h.deep V) (fun V => (h.book V).first.main)
          h.extra rule hm hq (h2 hx) hE hon hek he
      have H := Deep.flatFixed (h.deep W) cap.flow cap.qpos cap.qe hi cap.step hw.fix hw' hv hw.dim hn cap.flat
      exact .inr (.inl (ticket.get hp hl hq.bound H
        (Costs.filter_all (book.zone.adaptive hm hE hq book.flat (h1 hv) hv hx hon))))
    obtain ⟨hpill,hv'⟩ := live book hq hl hv hy
    have ht := book.column cap (h.deep W) hq hW sc.below hv'
    have H := Deep.columnFixed (h.deep W) cap.flow cap.qpos cap.qe hi cap.step hw.fix hw' hv' hw.dim hn book.cost
    refine .inr (.inr (.inl (ticket.get hp hl hq.bound H (Costs.filter_all ?_))))
    exact book.col.pool (h.deep W) rule hm hq hpill ht hE hon hek he
  have H : T₀.B.one.w ≤ visit W U.step3 ⊥ := by
    rw [book.low]
    exact (hp.from_bot (n:=2) hw.prime rfl).2.2
  refine .inl (ticket.get hp hl hq.bound H (Costs.filter_all ?_))
  exact (show (E.card:ℚ) ≤ 1 by exact_mod_cast le_of_not_gt he).trans
    (one_le_mul_of_one_le_of_one_le book.cheap (mass_minimum book.uni hw.prime hq.bound hw.dim))

end Pool

end Ladder
end Rect

end
end Koala7054

end RectMetricPoolSurface7054

section RectMetricPoolTotal7054

set_option maxHeartbeats 870000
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
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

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

namespace Pool

theorem Covering.count {q₀ : ℕ} (h : Covering U M T₀ m e q₀ n d b v)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hA : A ⊆ Γ)
    (ha : ∀ γ ∈ A, Allowed U m d b (mark M F γ)) :
    (A.card:ℚ) ≤ jointTotal T₀ v := by
  have hv : 0 < v := (h.same ⊥) ▸ (h.cap ⊥).vp
  apply receipt.cost (F:=F) hv h.book hA A (Subset.refl _)
  intro γ hγ
  rcases U.cases_at (mark M F γ) m n with ⟨W,hw,hl⟩|⟨W,hw,hl⟩|⟨h2,h1⟩
  · exact .inl (h.surface rule hm hA hw hl hγ ha)
  · exact h.curve hm hA hw hl (ha γ hγ)
  exact .inr (.inr (h.final (ha γ hγ) h2 h1))

end Pool

end Ladder
end Rect

end
end Koala7054

end RectMetricPoolTotal7054

section RectPlaneWide7054

set_option maxHeartbeats 720000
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

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y f r : Jets5} {l m w : ℕ}

lemma pair_arith_wide {q₀ : ℕ} (hq : 0 < q₀) (hl : l ≤ 4000) (hm : m ≤ 4000)
    (hw : 10001*q₀*q₀*w ≤ 10000*(l*m)) (hp : 0 < w) :
    (2*q₀*q₀)*(p7000+m+l)^2*(w-1) < p7000^2*(2*l*m) := by
  have ht : (p7000+m+l)^2 * 10000 ≤ p7000^2*10001 :=
    (Nat.mul_le_mul_right 10000 (Nat.pow_le_pow_left
      (show p7000+m+l ≤ p7000+8000 by omega) 2)).trans (by decide +kernel)
  have hqq : 0 < q₀*q₀ := Nat.mul_pos hq hq
  apply Nat.lt_of_mul_lt_mul_right (a:=10000)
  calc
    _ = 2*q₀*q₀*((p7000+m+l)^2*10000)*(w-1) := by ring
    _ ≤ 2*q₀*q₀*(p7000^2*10001)*(w-1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
    _ = 2*p7000^2*(10001*q₀*q₀*(w-1)) := by ring
    _ < 2*p7000^2*(10001*q₀*q₀*w) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by decide)
      exact Nat.mul_lt_mul_of_pos_left (by omega : w - 1 < w) (by positivity)
    _ ≤ 2*p7000^2*(10000*(l*m)) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

theorem pair_wide (h : Axes W x y) {q₀ : ℕ} (hq : 0 < q₀) (hf : front W q₀ q₀ l f) (hr : front W q₀ q₀ m r)
    (hl : l ≤ 4000) (hm : m ≤ 4000) (hw : 10001*q₀*q₀*w ≤ 10000*(l*m)) :
    (w:ℕ∞) ≤ localLength (Ideal.span {f} ⊔ Ideal.span {r}) W h.prime := by
  by_cases he : 0 < w
  · have hp : 0 < l*m := by
      have : 0 < 10001*q₀*q₀*w := by positivity
      omega
    obtain ⟨h1,h2⟩ := Nat.pos_of_mul_pos_right hp, Nat.pos_of_mul_pos_left hp
    have ht := two_upper h.prime ⊥ (t:=0) (c:=p7000) (hf.short (by unfold p7000;omega)) h1
      (hr.short (by unfold p7000;omega)) h2 p7000
    rw [measure,sup_bot_eq,bot_sup_eq] at ht
    exact length_compare (two_lower h q₀ hq le_rfl (by decide)) ht
      (pair_arith_wide hq hl hm hw he)
  · simp [Nat.eq_zero_of_not_pos he]

end Rect

end
end Koala7054

end RectPlaneWide7054

section RectPlaneExtend7054

set_option maxHeartbeats 690000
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
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

lemma Second.paid {q₀ : ℕ} (h : Second R₀ d b W) (π : Pilot R₀ n) (hp : BelowPoint W)
    (hh : Deep R₀ e q₀ m) (hq : 0 < q₀) (ht : b ≤ m) (hc : b < 4000)
    (hw : 10001*q₀*q₀*w ≤ 10000*((b+1)*(b+1-d)))
    (hx : ∃ x y, Axes (liftIdeal W) x y) :
    w ≤ times2 π W := by
  obtain ⟨f,r,hf,hr,hL⟩ := h.choose π hp
  obtain ⟨x,y,ha⟩ := hx
  apply hL.length h.prime
  rw [pack_length _ h.prime,Ideal.ofList_cons,Ideal.ofList_singleton,
    liftIdeal,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]
  exact pair_wide ha hq (hh.order ht h.here hf) (hh.order ht h.here hr)
    (by omega) (by omega) hw

lemma SliceBudget.large {q₀ : ℕ} (h : SliceBudget R₀ D E G w t) (π : Pilot R₀ n) (hm : RangeOK M)
    (hh : Deep R₀ e q₀ m) (hq : 0 < q₀) (ht : b ≤ m) (hc : b < 4000)
    (hw : 10001*q₀*q₀*w ≤ 10000*((b+1)*(b+1-d)))
    (hs : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, ∃ W, Second R₀ d b W ∧ Grounded W ∧ (∃ x y, Axes (liftIdeal W) x y) ∧
      W ≤ mark M F γ) :
    (w:ℚ)*Δ.card ≤ 2774 * area D + area G := by
  apply h.total (π:=π) (d:=d) (b:=b) hm hs
  intro γ hγ
  obtain ⟨W,hW,hf,hx,hl⟩ := ho _ hγ
  exact ⟨W,⟨hW,hf,hW.paid π ⟨_,_,hl⟩ hh hq ht hc hw hx⟩,hl⟩




end Ladder
end Rect

end
end Koala7054

end RectPlaneExtend7054

section RectMetricViewExtract7054

set_option maxHeartbeats 845000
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
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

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
theorem extract_all {t : Fin 5} {N : ℕ} (hP : J.IsPrime) (hN : N ≤ p7000)
    (f : Fin N → Jets5) (hc : ∀ i, pderiv t (f i) = 0)
    (hf : ∀ j : ℕ, (pderiv t)^[j] (∑ i : Fin N, MvPolynomial.X t ^ (i:ℕ) * f i) ∈ J) :
    ∀ i, f i ∈ J := by
  induction N with
  | zero => exact fun i => Fin.elim0 i
  | succ N ih =>
    have hd (j : ℕ) : (pderiv t)^[j] (pderiv t (∑ i : Fin (N+1), MvPolynomial.X t ^ (i:ℕ) * f i)) ∈ J := by
      rw [←Function.iterate_succ_apply];exact hf _
    let g := fun i : Fin N => (i.succ.val:Jets5) * f i.succ
    have hg (i : Fin N) : pderiv t (g i) = 0 := by
      simp [g,Derivation.leibniz,hc]
    have he (j : ℕ) : (pderiv t)^[j] (∑ i : Fin N, MvPolynomial.X t ^ (i:ℕ) * g i) ∈ J := by
      specialize hd j
      rw [Fin.sum_univ_succ,map_add,map_sum] at hd
      simp only [Fin.val_zero,pow_zero,one_mul,hc,zero_add] at hd
      refine (show (∑ i : Fin N, pderiv t (MvPolynomial.X t ^ i.succ.val * f i.succ)) =
          ∑ i : Fin N, MvPolynomial.X t ^ (i:ℕ) * g i from ?_) ▸ hd
      apply Finset.sum_congr rfl
      intro i _
      rw [Derivation.leibniz,pderiv_pow,pderiv_X_self,hc]
      simp only [g,Fin.val_succ,Nat.add_sub_cancel,smul_eq_mul]
      ring
    have hv (i : Fin N) : f i.succ ∈ J := by
      have hm := ih (by omega) g hg he i
      exact (hP.mem_or_mem hm).resolve_left (small_cast5 J (by simp) (by simp;omega))
    intro i
    refine Fin.cases ?_ hv i
    specialize hf 0
    simp only [Function.iterate_zero_apply,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul] at hf
    exact (J.add_mem_iff_left (J.sum_mem fun i _ => J.mul_mem_left _ (hv i))).mp hf



end Ladder
end Rect

end
end Koala7054

end RectMetricViewExtract7054

section RectMetricViewSignal7054

set_option maxHeartbeats 845000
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
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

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

def Signal (p : Poly4) (W : Ideal Poly5) : Prop :=
  ∃ j ≤ p.degreeOf 3, Polynomial.C (zCoeff j p) ∉ W

def Visible (f : Poly5) (W : Ideal Poly5) : Prop := ∃ i, Signal (f.coeff i) W

lemma Signal.along (h : Signal p W) (he : V ≤ W) : Signal p V := by
  obtain ⟨j,hj,hn⟩ := h
  exact ⟨j,hj,fun hm => hn (he hm)⟩

lemma Visible.along (h : Visible f W) (he : V ≤ W) : Visible f V := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.along he⟩

lemma base_zCoeff (i : ℕ) (p : Poly4) : pderiv 3 (base (zCoeff i p)) = 0 := by
  have h : (zCoeff i p).degreeOf 3 = 0 := by
    rw [degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ hm => (isZFree_zCoeff i p _ hm).le)
  change pderiv (3:Fin 4).castSucc _ = 0
  rw [deriv_base,pderiv_eq_zero_of_degreeOf_eq_zero h,base,map_zero,map_zero]

lemma Signal.detect (h : Signal p W) (hp : W.IsPrime) (hd : p.degreeOf 3 < p7000) :
    ∃ i : ℕ, (pderiv 3)^[i] (base p) ∉ liftIdeal W := by
  have hw : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  let u : Fin (p.degreeOf 3+1) → Jets5 := fun j => base (zCoeff j.val p)
  have ht : ∑ j : Fin (p.degreeOf 3+1), MvPolynomial.X 3 ^ j.val * u j = base p := by
    unfold u
    rw [Fin.sum_univ_eq_sum_range (fun j => MvPolynomial.X 3 ^ j * base (zCoeff j p))]
    conv_rhs => rw [←sum_zCoeff_eq p]
    rw [base,map_sum,map_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul,map_mul,map_pow,map_pow,←show base (zCoeff j p) = pack BaseField (Polynomial.C (zCoeff j p)) from rfl,
      pack_C,rename_X,mul_comm]
    rfl
  by_contra! he
  obtain ⟨j,hj,hn⟩ := h
  exact hn (mem_pack.mp (extract_all (t:=3) hw hd u (fun _ => base_zCoeff _ _)
    (fun i => by rw [ht];exact he i) ⟨j,Nat.lt_succ_of_le hj⟩))


end Ladder
end Rect

end
end Koala7054

end RectMetricViewSignal7054

section RectMetricViewCross7054

set_option maxHeartbeats 920000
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
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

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

lemma base_repeat (i : ℕ) (p : Poly4) :
    (pderiv 3)^[i] (base p) = base ((pderiv 3)^[i] p) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact deriv_base 3 _

lemma dual_repeat (i : ℕ) (p : Poly4) :
    (pderiv 4)^[i] (dual p) = dual ((pderiv 3)^[i] p) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact deriv_dual 3 _

lemma in_dual (hγ : γ ∈ Γ) (p : Poly4) :
    dual p ∈ liftIdeal (mark M F γ) ↔ base p ∈ liftIdeal (mark M F γ) := by
  rw [dual,base,liftIdeal,mem_pack,mem_pack,mark,point,mem_locus,mem_locus,Polynomial.eval_C]
  exact image_eval M F hγ p

lemma Signal.axes (h : Signal p W) (hp : W.IsPrime) (hd : p.degreeOf 3 < p7000)
    (hW : Polynomial.C p ∈ W) :
    ∃ x ∈ liftIdeal W, pderiv 3 x ∉ liftIdeal W ∧ pderiv 4 x = 0 := by
  let u (i : ℕ) := (pderiv 3)^[i] (base p)
  let ok (i : ℕ) := u i ∉ liftIdeal W
  have he : ∃ i, ok i := h.detect hp hd
  have h0 : u 0 ∈ liftIdeal W := mem_pack.mpr hW
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 from
    fun hz => (Nat.find_spec he) (hz.symm ▸ h0))
  refine ⟨u i,Classical.byContradiction fun h => Nat.find_min he (show i < Nat.find he by omega) h,?_,?_⟩
  · have := Nat.find_spec he
    rw [hi] at this
    simpa only [ok,u,Function.iterate_succ_apply'] using this
  · unfold u
    rw [base_repeat,base,pack_v,Polynomial.derivative_C,map_zero]

lemma Signal.cross (h : Signal p W) (hp : W.IsPrime) (hd : p.degreeOf 3 < p7000)
    (hW : Polynomial.C p ∈ W) (hm : movingAt (liftIdeal W) 4) :
    ∃ x y, Axes (liftIdeal W) x y := by
  obtain ⟨x,hx,h₃,h₄⟩ := h.axes hp hd hW
  have hw : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  exact (axes_or_linked hw ⟨x,hx,h₃⟩ hm).resolve_right
    (fun hl => h₃ ((hl x hx).mpr (h₄.symm ▸ Ideal.zero_mem _)))

lemma Signal.rev (h : Signal p (mark M F γ)) (hγ : γ ∈ Γ) (hd : p.degreeOf 3 < p7000)
    (hl : W ≤ mark M F γ) (hW : swapZVConj p ∈ W) :
    movingAt (liftIdeal W) 4 := by
  by_contra hm
  obtain ⟨i,hi⟩ := h.detect (point_prime _ _) hd
  rw [base_repeat,←in_dual hγ,←dual_repeat] at hi
  apply hi
  apply Ideal.map_mono hl
  clear hi
  induction i with
  | zero => exact mem_pack.mpr hW
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Classical.byContradiction fun he => hm ⟨_,ih,he⟩


end Ladder
end Rect

end
end Koala7054

end RectMetricViewCross7054

section RectMetricViewChain7054

set_option maxHeartbeats 845000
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
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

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

lemma coeff_lower (i : Fin 4) (f : Poly5) (k : ℕ) :
    (lower i.castSucc f).coeff k = pderiv i (f.coeff k) := by
  rw [lower_first,Polynomial.finsetSum_coeff]
  simp only [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  by_cases hk : k ≤ f.natDegree
  · rw [if_pos (mem_range.mpr (Nat.lt_succ_of_le hk))]
  rw [if_neg (show k ∉ range (f.natDegree+1) by simp;omega),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]

lemma chain_dual (e q₀ k : ℕ) (l : List (Fin 5)) (f : Poly5) :
    iterateD l (dual (f.coeff k)) = 0 ∨
      ∃ s : List (Fin 5), wordWt e q₀ s = wordWt e q₀ l ∧
        iterateD l (dual (f.coeff k)) = dual ((partials s f).coeff k) := by
  induction l using List.reverseRecOn generalizing f with
  | nil =>
    refine .inr ⟨[],rfl,?_⟩
    simp [partials,iterateD]
  | append_singleton w i ih =>
    rw [iterateD_append,iterateD,iterateD]
    by_cases h : i = 3
    · exact .inl (by rw [h,meet_dual,iterateD_zero])
    obtain ⟨t,rfl⟩ : ∃ t : Fin 4, jump t = i := by
      revert h
      fin_cases i <;> decide
    rw [deriv_dual,←coeff_lower]
    rcases ih (lower t.castSucc f) with h|⟨l,hm,hf⟩
    · exact .inl h
    have hs : stepWt e q₀ t.castSucc = stepWt e q₀ (jump t) := by fin_cases t <;> rfl
    have ht : partials (l++[t.castSucc]) f = partials l (lower t.castSucc f) := by
      apply (pack BaseField).injective
      rw [packed_partials,packed_partials,packed_lower,iterateD_append]
      rfl
    exact .inr ⟨l++[t.castSucc],by rw [wordWt_append,wordWt_append,hm];simp [wordWt,hs],
      by rwa [ht]⟩


end Ladder
end Rect

end
end Koala7054

end RectMetricViewChain7054
