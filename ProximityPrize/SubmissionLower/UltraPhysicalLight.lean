import ProximityPrize.SubmissionLower.UltraPhysicalPool
import ProximityPrize.SubmissionLower.UltraPhysicalRide
import ProximityPrize.SubmissionLower.FractionViews7063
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
lemma groupPoolFrac.widen (h : ¬baseOf (denseFrac M F A (cutBox d₀ w a) b₀ ss tt (tt*m)) ⊥)
    (hs : A ⊆ Γ) (hγ : γ ∈ A)
    (hf : f ∈ denseFrac M F A (cutBox d₀ w a) b₀ ss tt (tt*(2*(m-b))))
    (hc : ∀ k, HasCap4 (f.coeff k) (cutBox d₀ w b₀))
    (ht : Visible f (mark M F γ))
    (hq : Polynomial.C q ∈ denseFrac M F A (cutBox d₀ w a) b₀ ss tt (tt*(m-b)))
    (hr : Signal q (mark M F γ))
    (hd : d ≤ b) (htt : 0 < tt) (hrat : tt ≤ ss) (hn : 2*((m-b)+1) ≤ g+1) (hg : g < p7000)
    (hw₀ : w₀ ≤ w) (hw : w₀ ≤ g+g) (hx : d₀+a+b₀ < p7000)
    (hu : Tuned (denseFrac M F A (cutBox d₀ w₀ a) b₀ ss tt (tt*(m-b))) d₀ w₀ a b₀ g g)
    (ha : OpenAt (weightedRampFrac M F A (cutBox d₀ w a) b₀ ss tt m h) 4 d (mark M F γ))
    (hz : ¬cloud (weightedRampFrac M F A (cutBox d₀ w a) b₀ ss tt m h) d b (mark M F γ)) :
    Allowed (groupPoolFrac b h) m d b (mark M F γ) := by
  refine ⟨groupPoolFrac.marks h b hγ,?_⟩
  intro W hW
  have hi := groupPoolFrac.includes h b W
  refine ⟨fun V hp hl hc hv => ha V hp (hl.trans hW) hc (fun f hf => hv f (hi _ hf)),?_⟩
  intro V hp hl hd' hb
  have hl' := hl.trans hW
  have ht' : baseOf ((weightedRampFrac M F A (cutBox d₀ w a) b₀ ss tt m h).floor b) V :=
    fun f hf => hb f (hi _ hf)
  have hs' : Second (weightedRampFrac M F A (cutBox d₀ w a) b₀ ss tt m h) d b V :=
    ⟨hp,le_antisymm (Nat.le_of_not_gt fun hl =>
      ha V hp hl' hl (base_weaken ht' hd)) hd',ht',ha.along hl',hd⟩
  have hm := groupPoolFrac.again h hs (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hf) hc (by omega) ht hγ hl' hs' hl hb
  have hcq : HasCap4 q (cutBox d₀ w a) := by simpa using hq.1.cap 0
  have hv := (hr.along hl').cross hp ((slice_degree hcq).trans_lt (by omega)) (ht' _ hq) hm
  have ht₀ : baseOf (denseFrac M F A (cutBox d₀ w₀ a) b₀ ss tt (tt*(m-b))) V := by
    intro p hp
    exact ht' p ⟨hp.1.mono ⟨⟨le_rfl,hw₀,Nat.div_le_div_right hw₀,hw₀⟩,le_rfl⟩ le_rfl,hp.2⟩
  exact hz ⟨V,hs',(hu.no_peakFrac hp hs'.dim htt hrat hn hg hw hx ht₀).resolve_left (not_not.mpr hv),
    hv,hl'⟩



lemma TwinTuned.expenseFrac (h : ¬baseOf (denseFrac M F A (cutBox d₀ w a) b₀ ss tt (tt*m)) ⊥)
    (hm : RangeOK M) (hk : 0 < k) (hk' : k ≤ 140) (hy : d₀ ≤ (g+1)*k)
    (hd : d ≤ m) (hl : d < p7000) (hg : g < p7000) (htt : 0 < tt) (hrat : tt ≤ ss) (hceil : ss ≤ tt*e)
    (hw : w/2 ≤ g) (hn : 2*((m-d)+1) ≤ g+1) (hx : d₀+a+b₀ < p7000)
    (ht : TwinTuned (denseFrac M F A (cutBox d₀ w a) b₀ ss tt (tt*(m-d))) d₀ w a b₀ g)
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
  have ha := (hv _ hγ).wake hv' hp hb ht.1.size (by omega) (by omega)
  have hh' := le_antisymm (Ramp.cap_bot hb hp) hd'
  obtain ⟨x,hx',hx0,hx1,hx2,hx3,hx4,_⟩ := ht.lowFrac hp hh' hb ha hg htt hrat hw hn hx
  have hx5 : x.degreeOf 0 ≤ k :=
    Nat.le_of_mul_le_mul_left (hx4.trans hy) (Nat.succ_pos _)
  have hP : (liftIdeal V).IsPrime := Ideal.map_isPrime_of_equiv _
  have hx6 : Prime x := (Ideal.span_singleton_prime hx0).mp (hx' ▸ hP)
  have hx7 : x ∈ liftIdeal V := hx'.symm ▸ Ideal.mem_span_singleton_self x
  exact ⟨x,hx6,hx1,hx5,hx2,hx3,Ideal.map_mono hv' hx7,
    Deep.large (DeepFrac.of_mul_le (weightedRampFrac.deep h) hceil) hd hl hp hb hx' ha hf⟩

namespace Route
variable {p : Panel}
lemma LightsFrac.open_loss (h : LightsFrac M F A p ss tt) (hp : Good p) (htt : 0 < tt) (hrat : tt ≤ ss) (hceil : ss ≤ tt*p.e) (hm : RangeOK M) (hs : A ⊆ Γ)
    (hv : ViewsFrac M F p ss tt) : Loss A (fun γ => OpenAt
      (weightedRampFrac M F A p.slot p.b ss tt p.m (denseFrac.fewer hs hv.top)) 4 p.i (mark M F γ))
      p.price := by
  intro Δ hΔ ho
  unfold Panel.price
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  have hl := hp.ij.trans_lt hp.four
  exact_mod_cast TwinTuned.expenseFrac (denseFrac.fewer hs hv.top) hm hp.kp hp.kh hp.kd
    (hp.ij.trans hp.jm) (hl.trans (by decide)) hp.gp htt hrat hceil hp.gw hp.gi hp.small
    ⟨tuned_smallFrac hs hv.side.1, tuned_smallFrac hs hv.side.2⟩ (hΔ.trans hs)
    (fun _ hγ => h.side _ (hΔ hγ)) ho
end Route
end Ladder
end Rect
end
end Koala7054
