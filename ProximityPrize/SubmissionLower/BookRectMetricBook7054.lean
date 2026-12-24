import ProximityPrize.SubmissionLower.BookRectMetricLines7054

set_option autoImplicit false
set_option Elab.async false

section RectMetricBook7054

set_option maxHeartbeats 1080000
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

structure JointBook (R₀ : Ramp) (M : P1.ModelAt 35619 u del) (T₀ : Tables)
    (m e n n2 d b : ℕ) where
  first : Portfolio R₀ M T₀.B m e n n2 d b
  thin : fourRows R₀ T₀.thin.D
  bound : ℕ
  lim : ScaledCeiling T₀.thin.D M bound T₀.thin.w
  low : 10001*e*e*e*e*T₀.thin.w ≤ 10000*((m+1)*(m+1-d)*(m+1-b)*(m+1-n))
  one : T₀.thin.rate = 1
  price : 1 ≤ tariff T₀.B.surface * T₀.endFee.w
  cap : Bounds
  along : fourRows R₀ cap
  tail : cap.c 4 = UClass4 ∧ cap.b 4 = 1
  windRows : fourRows R₀ T₀.endFee.D
  windCap : WindOK M T₀.endFee cap
  last : ∀ i, rows R₀ T₀.last i

def jointTotal (T₀ : Tables) (v : ℕ) :=
  T₀.B.total + (T₀.thin.total + (T₀.endFee.total + area T₀.last / v))

def jointReceipt (v : ℕ) (π : Pilot R₀ n) (m : ℕ) (T₀ : Tables) (A : Finset K)
    (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ) (γ : K) :=
  let η := linkAt R₀ m M F
  sharedCharge π m T₀.B A η γ ∨ ticket (walk4 π) {4} T₀.thin A η γ ∨
    ticket (walk4 π) {4} T₀.endFee A η γ ∨
    stopPaid (mark M F γ) (walk4 π ++ [π.move]) v

lemma JointBook.cost {n2 : ℕ} (hv : 0 < v) (h : JointBook R₀ M T₀ m e n n2 d b) (hA : A ⊆ Γ) :
    Costs A (jointReceipt v π m T₀ A M F) (jointTotal T₀ v) :=
  (h.first.total).add (((h.thin.fund π).ticket_cost).add
    (((h.windRows.fund π).ticket_cost).add (fun _ hΔ he =>
      (fiveFunds (fun i => (h.last i).move π)).weighted hv rfl (hΔ.trans hA) he)))

lemma JointBook.right {n2 : ℕ} (h : JointBook R₀ M T₀ m e n n2 d b) (cap : RingCap R₀ e m n d b T₀)
    (hw : Quay π m W) (ha : Good R₀ d b W) (hp : BelowPoint W) :
    T₀.thin.w ≤ times4 π W := by
  obtain ⟨a,i,f,r,s,g,_,hr,hg,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha.1 le_rfl
  have h2 := hr.second.le ha.2 le_rfl
  apply cap.flow.broad cap.positive hr hg hw.here hL hw.dim cap.small
  exact h.low.trans (by gcongr)

lemma JointBook.curve {n2 : ℕ} (h : JointBook R₀ M T₀ m e n n2 d b) (cap : RingCap R₀ e m n d b T₀)
    (deep : Deep R₀ e m) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (hA : A ⊆ Γ) (hw : Quay π m W) (hl : W ≤ mark M F γ)
    (good : Good R₀ d b (mark M F γ)) :
    jointReceipt v π m T₀ A M F γ := by
  have he : linkAt R₀ m M F W γ := ⟨hl,fun hd => absurd hd (by rw [hw.dim];decide)⟩
  have hW := good.along hl
  have hp : BelowPoint W := ⟨_,_,hl⟩
  by_cases ha : Many R₀ m M F A W ∧ (∃ x y, Axes (liftIdeal W) x y)
  · have H := cap.secondary deep hw hW.1 hW.2 hp ha.2
    obtain ⟨E,hEA,hE1,hc,ho⟩ := ha.1.some hA
    by_cases hg : graph parameter ∈ W
    · refine .inr (.inr (.inl (ticket.get hw.pass he hw.limit H (Costs.filter_all ?_))))
      exact h.windCap.graph_count rule hm hw h.along h.tail H
        ((filter_subset _ _).trans hA) ha.1 (fun _ hz => (mem_filter.mp hz).2.1) hg
    · exact .inl (.inr (.inr (.inr (jointBill.curve hw he H h.price hA h.first.main.pay hg))))
  have H := h.right cap hw hW hp
  refine .inr (.inl (ticket.get hw.pass he hw.limit H ?_))
  intro E hE ho
  rw [h.one,one_mul]
  have ht := (le_div_iff₀' (Nat.cast_pos.mpr T₀.thin.pos : (0:ℚ) < T₀.thin.w)).mpr (hw.scaled h.thin H)
  refine h.lim.pass hm hw.prime hw.limit hw.dim ht (hE.trans hA) (fun _ hu => (ho _ hu).1) ?_
  exact fun hc hx => ha ⟨hc.trans_le (card_le_card (fun γ hγ =>
    mem_filter.mpr ⟨hE hγ,ho γ hγ⟩)),hx⟩


end Ladder
end Rect

end
end Koala7054

end RectMetricBook7054

section RectMetricTotal7054

set_option maxHeartbeats 800000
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

theorem RingCap.joint (h : RingCap R₀ e m n d b T₀) (hh : Deep R₀ e m)
    (book : JointBook R₀ M T₀ m e n n d b)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hA : A ⊆ Γ)
    (hf : ∀ γ ∈ A, baseOf (R₀.floor m) (mark M F γ))
    (ha : ∀ γ ∈ A, Good R₀ d b (mark M F γ)) :
    (A.card:ℚ) ≤ jointTotal T₀ h.v := by
  obtain ⟨π⟩ := R₀.pilot n
  apply book.cost h.vp (π:=π) (F:=F) hA A (Subset.refl _)
  intro γ hγ
  have hr := h.at_mark (π:=π) hh hA (ha γ hγ).1 (ha γ hγ).2 (hf γ hγ)
  rcases hr.safe.cases with ⟨W,hw,hq,hl⟩|⟨W,hw,hl⟩|⟨h₂,h₁⟩
  · exact .inl (book.first.enter h hh rule hm hA hw ⟨hl,fun _ => hq⟩ ha hγ)
  · exact book.curve h hh rule hm hA hw hl (ha γ hγ)
  exact .inr (.inr (.inr (h.final_fee hh hr.safe (ha γ hγ).1 (ha γ hγ).2 h₂ h₁)))


end Ladder
end Rect

end
end Koala7054

end RectMetricTotal7054

section RectMetricSwitch7054

set_option maxHeartbeats 770000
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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

lemma thick_length {S : Type*} [CommRing S] [IsNoetherianRing S] {I J H : Ideal S}
    (hi : I.IsPrime) (hj : J.IsPrime) (he : I < J)
    (hle : H ≤ I ⊔ J ^ r) : (r : ℕ∞) ≤ localLength H J hj := by
  letI := hj
  let A := Localization.AtPrime J
  let ι := algebraMap S A
  have hp : (I.map ι).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint J.primeCompl A I hi
      (Set.disjoint_left.mpr fun _ hy hx => hy (he.le hx))
  have hq : (J.map ι).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint J.primeCompl A J hj disjoint_compl_left
  have hlt : I.map ι < J.map ι := by
    refine lt_of_le_not_ge (Ideal.map_mono he.le) fun hx => he.not_ge ?_
    intro x hx'
    obtain ⟨u,hu,hux⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      J.primeCompl A I x).mp (hx (Ideal.mem_map_of_mem _ hx'))
    exact (hi.mem_or_mem hux).resolve_left (fun h => hu (he.le h))
  let T (i : ℕ) := I.map ι ⊔ J.map ι ^ i
  have chain (i : ℕ) : (i : ℕ∞) ≤ Order.coheight (T i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hstep : T (i+1) < T i :=
        lt_of_le_not_ge (sup_le_sup le_rfl (Ideal.pow_le_pow_right (Nat.le_succ i)))
          (fun h => thick_strict hp hlt hq i (le_sup_right.trans h))
      rw [Nat.cast_succ]
      exact (add_le_add_left ih 1).trans (Order.coheight_add_one_le hstep)
  have h' : H.map ι ≤ T r := by
    have h := Ideal.map_mono (f:=ι) hle
    rwa [Ideal.map_sup,Ideal.map_pow] at h
  exact ((chain r).trans (Order.coheight_anti h')).trans_eq
    (Module.length_quotient (R:=A) (M:=A) (N:=H.map ι)).symm


end Ladder
end Rect

end
end Koala7054

end RectMetricSwitch7054

section RectMetricGraded7054

set_option maxHeartbeats 770000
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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
namespace Fifth
open MvPolynomial
variable {L : Type*} [Field L] {n : ℕ}
variable {P : Ideal (MvPolynomial (Fin 5) L)} {f g v : (MvPolynomial (Fin 5) L)} {t : Fin 5}


open Koala6978.Jet4.AlgGeo Koala6977.HigherDetect

variable {p : ℕ} [CharP L p]

abbrev grad5 (i : Fin 5) : Derivation L (MvPolynomial (Fin 5) L) (MvPolynomial (Fin 5) L) := pderiv i

lemma five_hasse (hp : P.IsPrime) (hn : n < p) (h : pass (grad5 (L:=L)) P n g)
    (α : Fin 5 →₀ ℕ) (hα : (∑ i, α i) ≤ n) : H α g ∈ P := by
  induction n generalizing α g with
  | zero =>
    have hg : α = 0 := by
      ext j
      have := Finset.single_le_sum (f := fun t => α t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change α j = 0
      omega
    rw [hg,H_zero]
    exact h.base
  | succ n ih =>
    by_cases h0 : α = 0
    · rw [h0,H_zero];exact h.base
    obtain ⟨i,hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra! he
      exact h0 (Finsupp.ext he)
    let β := α - Finsupp.single i 1
    have he : β + Finsupp.single i 1 = α :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
    rw [←he] at hα ⊢
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hα
    have hii := Finset.single_le_sum (f := fun t => β t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hn0 : ((β i : L) + 1) ≠ 0 := by
      rw [←Nat.cast_succ,Ne,CharP.cast_eq_zero_iff L p]
      exact fun hd => (not_le_of_gt (show β i + 1 < p by omega)) (Nat.le_of_dvd (Nat.succ_pos _) hd)
    have hu : IsUnit (C (σ := Fin 5) ((β i : L) + 1)) :=
      (isUnit_iff_ne_zero.mpr hn0).map C
    have hh : H β (pderiv i g) ∈ P := ih (by omega) (h.step i) β (by omega)
    rw [H_pderiv] at hh
    exact (hp.mem_or_mem hh).resolve_right (fun e => hp.ne_top (Ideal.eq_top_of_isUnit_mem P e hu))

lemma five_in_power [Algebra.FormallySmooth L ((MvPolynomial (Fin 5) L) ⧸ P)] (hp : P.IsPrime) (hn : n < p)
    (h : pass (grad5 (L:=L)) P n g) : g ∈ P^(n+1) := by
  apply taylor_in_power
  intro α hα
  rw [multiOrder_eq_sum_univ] at hα
  exact five_hasse hp hn h α (by omega)


end Fifth

open MvPolynomial
lemma contact_five {q : Jets5} (he : 0 < e)
    (h : ∀ w, wordWt e w ≤ e*r → iterateD w q ∈ liftIdeal W) :
    Slim.pass (Fifth.grad5 (L:=BaseField)) (liftIdeal W) r q := by
  induction r generalizing q with
  | zero => exact h [] (Nat.zero_le _)
  | succ r ih =>
    rw [Slim.pass]
    rw [Nat.mul_succ] at h
    refine ⟨ih (fun w hw => h w (by omega)),fun i => ?_⟩
    apply ih
    intro w hw
    have h0 : wordWt e [i] ≤ e := by simpa [wordWt] using stepWt_le he i
    have hv := h (w++[i]) (by rw [wordWt_append];omega)
    rw [iterateD_append] at hv
    exact hv


end Ladder
end Rect

end
end Koala7054

end RectMetricGraded7054

section RectMetricMarked7054

set_option maxHeartbeats 770000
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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open MvPolynomial
lemma smooth_mark : Algebra.FormallySmooth BaseField (Jets5 ⧸ liftIdeal (mark M F γ)) := by
  let y := lifted parameter (jetPoint M F γ)
  have ha : Function.Surjective (aeval y : Jets5 →ₐ[BaseField] BaseField) :=
    fun x => ⟨MvPolynomial.C x,by simp⟩
  have he : liftIdeal (mark M F γ) = RingHom.ker (aeval y : Jets5 →ₐ[BaseField] BaseField).toRingHom := by
    ext q
    rw [mark,in_mark,RingHom.mem_ker]
    simp [y,aeval_eq_eval]
  rw [he]
  exact Algebra.FormallySmooth.of_equiv (Ideal.quotientKerAlgEquivOfSurjective ha).symm

lemma Deep.mark_power (hh : Deep R₀ e m) (he : 0 < e)
    (hb : baseOf (R₀.floor m) (mark M F γ))
    (hf : f ∈ R₀.floor n) (hr : n+e*r ≤ m) (hp : r < p7000) :
    f ∈ (mark M F γ)^(r+1) := by
  have : (mark M F γ).IsPrime := point_prime _ _
  have hp' : (liftIdeal (mark M F γ)).IsPrime := Ideal.map_isPrime_of_equiv _
  have hs := smooth_mark (M:=M) (F:=F) (γ:=γ)
  have hh' := contact_five (r:=r) (q:=pack BaseField f) (W:=mark M F γ) he
    (fun w hw => hh le_rfl hb hf w (by omega))
  rw [←mem_pack (K:=BaseField),Ideal.map_pow]
  exact Fifth.five_in_power hp' hp hh'


end Ladder
end Rect

end
end Koala7054

end RectMetricMarked7054

section RectMetricMarkedFee7054

set_option maxHeartbeats 1080000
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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

structure Rescue (R₀ : Ramp) (D : Bounds) (κ : ℚ) (m e n : ℕ) where
  r : ℕ
  ep : 0 < e
  cap : n+e*r ≤ m
  small : r < p7000
  adequate : 1 ≤ κ * (r+1)
  fit : rows R₀ D 4

lemma Rescue.fee (h : Rescue R₀ D κ m e n) (hh : Deep R₀ e m)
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
    hq γ hγ _ (R₀.rises (show n ≤ m by have := h.cap;omega) hf)
  have hm (γ) (hγ : γ ∈ Δ) : (W ⊔ Ideal.span {f}).IsMinimalPrime (mark M F γ) :=
    min_point hp hw (hl γ hγ) ha (mem γ hγ)
  have hpay := divisor D.shape W ∅ 4 hp (by simp) (by simpa using hb)
    f (D.fits _ (h.fit _ _ hf)) ha Δ (mark M F) (fun _ => h.r+1) hi (fun γ hγ =>
      ⟨hm γ hγ,thick_length hp (point_prime _ _)
        (lt_of_le_not_ge (hl γ hγ) (fun he => ha (he (mem γ hγ))))
        (sup_le_sup le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr
          (hh.mark_power h.ep (hq γ hγ) hf h.cap h.small)))⟩)
  calc
    _ = 1 * (Δ.card : ℚ) := (one_mul _).symm
    _ ≤ (κ * (h.r+1)) * (Δ.card : ℚ) := mul_le_mul_of_nonneg_right h.adequate (by positivity)
    _ = κ * ∑ _ ∈ Δ, ((↑(h.r+1:ℕ):ℚ) * 1) := by simp [mul_assoc,mul_comm,add_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hpay) hk
      exact sum_le_sum fun γ hγ => mul_le_mul_of_nonneg_left
        (mass_one D.shape (after_prime (d:=0) hp hb ha (hm γ hγ).le)
          (point_proper parameter _)) (Nat.cast_nonneg _)


end Ladder
end Rect

end
end Koala7054

end RectMetricMarkedFee7054

section RectMetricPools7054

set_option maxHeartbeats 770000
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

/-- The available interpolation systems can grow on a closed subvariety.
They depend only on the projection that forgets the last coordinate. -/
structure Pool where
  atV : Ideal Poly5 → Ramp
  grow : ∀ ⦃W V : Ideal Poly5⦄, W ≤ V → ∀ i, (atV W).floor i ≤ (atV V).floor i
  same : ∀ ⦃W V : Ideal Poly5⦄, ordinary W = ordinary V → atV W = atV V

variable {U : Pool}

def Pool.finish (U : Pool) (j : ℕ) (W : Ideal Poly5) := baseOf ((U.atV W).floor j) W

structure Allowed (U : Pool) (m d b : ℕ) (V : Ideal Poly5) : Prop where
  finish : U.finish m V
  clear : ∀ W, W ≤ V → Good (U.atV W) d b W

lemma Pool.face (U : Pool) (W : Ideal Poly5) :
    U.atV (locus parameter (ordinary W)) = U.atV W :=
  U.same (locus_comap parameter (ordinary W))

lemma Pool.attach (U : Pool) (h : U.finish m V) (hw : W ≤ V) :
    baseOf ((U.atV W).floor m) V :=
  fun f hf => h f (U.grow hw _ hf)

lemma Pool.transfer {a' : Fin 5} (hs : W ≤ V) (h : rows (U.atV V) D a') :
    rows (U.atV W) D a' :=
  fun j f hf => h j f (U.grow hs _ hf)

lemma Crown.along (hs : W ≤ V)
    (h : Crown (U.atV V) D w j) : Crown (U.atV W) D w j :=
  { h with rows := ⟨Pool.transfer hs h.rows.1,Pool.transfer hs h.rows.2.1,
      Pool.transfer hs h.rows.2.2⟩ }


end Ladder
end Rect

end
end Koala7054

end RectMetricPools7054

section RectMetricPoolCut7054

set_option maxHeartbeats 770000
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


lemma cut_sum (hp : W.IsPrime) (hw : Bound W 2) (ha : graph parameter ∉ W)
    (hg : Size (graph parameter) (D.c 3) (D.b 3))
    (h0 : 0 ≤ κ') (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (hh : ∀ V, trait W (graph parameter) V → ∀ E : Finset K, E ⊆ Δ →
      (∀ γ ∈ E, V ≤ mark M F γ) → (E.card:ℚ) ≤ κ' * mass D.shape V {4}) :
    (Δ.card:ℚ) ≤ κ' * mass D.shape W {3,4} := by
  let P := trait W (graph parameter)
  let Q := fun V γ => V ≤ mark M F γ
  have hall (γ) (hγ : γ ∈ Δ) : ∃ V, P V ∧ Q V γ := by
    have := point_prime parameter (jetPoint M F γ)
    exact Ideal.exists_minimalPrimes_le (show W ⊔ Ideal.span {graph parameter} ≤ mark M F γ from
      sup_le (hon γ hγ) ((Ideal.span_singleton_le_iff_mem _).mpr (graph_mem _ _)))
  rw [←one_mul (Δ.card : ℚ)]
  apply fiber_charge Δ P Q 1 (fun V => κ' * mass D.shape V {4}) _ hall
  · intro V hv E he hq
    change trait W (graph parameter) V at hv
    rw [one_mul]
    exact hh V hv E he hq
  · intro T ht
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ h0
    have hv := divisor D.shape W {4} 3 hp (by decide) hw _ (D.fits _ hg) ha T id
      (fun _ => 1) (Set.injOn_id _) (fun V hV => ⟨ht V hV,by simpa using one_le_localLength (ht V hV)⟩)
    simpa using hv





end Ladder
end Rect

end
end Koala7054

end RectMetricPoolCut7054

section RectMetricPoolFiber7054

set_option maxHeartbeats 940000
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


lemma SharedMetric.fiber {n₂ : ℕ} (h : SharedMetric (U.atV V) M R m e n₂ d b)
    (hh : Deep (U.atV V) e m)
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
    (h.cost.comp.use h.cost.val hh h.cost.hi hb h.cost.gap ee.le hx h.cost.ceil.small h₁ hs') h.cost.fit


end Ladder
end Rect

end
end Koala7054

end RectMetricPoolFiber7054

section RectMetricPoolBound7054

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
local instance : CommRing Poly5 := inferInstance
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

lemma ColumnMetric.pool (h : ColumnMetric (U.atV W) M R m e n d b) (hh : Deep (U.atV W) e m)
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
  exact hx.reduced h.val h.ceil.small h₁ (h.comp.use h.val hh h.hi hp.here h.gap hW hx h.ceil.small h₁ hr) h.fit



lemma Pool.surface {n₂ : ℕ} (hh : ∀ V, Deep (U.atV V) e m)
    (shared : ∀ V, SharedMetric (U.atV V) M R m e n₂ d b)
    (extra : ∀ V, Rescue (U.atV V) R.D R.rate m e n₂)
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

end RectMetricPoolBound7054
