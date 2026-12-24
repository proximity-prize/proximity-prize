import ProximityPrize.SubmissionLower.BookRectRoofSingle7054
import ProximityPrize.SubmissionLower.UltraPhysicalFraction

set_option autoImplicit false
set_option Elab.async false

set_option maxHeartbeats 1370000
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
local instance FractionGrant7063Ring : CommRing Poly5 := inferInstance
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
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

open Koala7000.StaticDiff
open Koala7000.StaticSurface
open Koala7000.Bezout3Cap (LengthAt4 one_le_lengthAt4)
open Koala7024.Contact (Factors factors_exist)

variable {ss tt : ℕ}

lemma reserve.uniformFrac (h : reserve J ss tt m x) :
    ∀ w, wordWtFrac ss tt w ≤ m → iterateD w x ∈ J := by
  intro w hw
  induction w using List.reverseRecOn generalizing x m with
  | nil => exact (h 0 0 0 (by simp)).here (by simp)
  | append_singleton w i ih =>
    rw [wordWtFrac_append] at hw
    have ht : wordWtFrac ss tt [i] = stepWtFrac ss tt i := by simp [wordWtFrac]
    rw [ht] at hw
    rw [iterateD_append]
    apply ih (x:=pderiv i x) (m:=m-stepWtFrac ss tt i) _ (by omega)
    intro a b d hd
    rw [←dmix]
    by_cases hi : i.val < 3
    · rw [stepWtFrac,if_pos hi] at hd hw
      have hs := (h a b (d+1) (by rw [Nat.mul_succ];omega)).step i
      simpa [stepWt] using hs
    rw [stepWtFrac,if_neg hi] at hd hw
    rcases (show i = 3 ∨ i = 4 by omega) with rfl|rfl
    · rw [z_mix];apply h;rw [show a+1+b = (a+b)+1 by omega,Nat.mul_succ];omega
    rw [v_mix];apply h;rw [show a+(b+1) = (a+b)+1 by omega,Nat.mul_succ];omega

lemma reserve.changeFrac (h : reserve J a' t (t*m) x) (htt : 0 < tt)
    (hprice : a'*tt ≤ ss*t) : reserve J ss tt (tt*m) x := by
  intro i j d hd
  apply h
  apply Nat.le_of_mul_le_mul_left _ htt
  calc
    tt*(a'*d+t*(i+j)) = (a'*tt)*d + tt*t*(i+j) := by ring
    _ ≤ (ss*t)*d + tt*t*(i+j) := Nat.add_le_add_right (Nat.mul_le_mul_right d hprice) _
    _ = t*(ss*d+tt*(i+j)) := by ring
    _ ≤ t*(tt*m) := Nat.mul_le_mul_left _ hd
    _ = tt*(t*m) := by ring


namespace LocalCount
variable {I T : Ideal Poly4} {S : Poly4} {u₀ : Fin 4} {l₀ : List (Fin 4)}

open Koala7000.Cascade26A (exactClass4_mul exactClass4_one exactClass4_pow
  exactClass4_le_of_dvd leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {A₀ : Factors S}


lemma reduce_orderFrac (h : Room L) (hn : S ≠ 0) (hc : HasCap4 S (L,0)) (A₀ : Factors S)
    (hh : load A₀ (origin M F γ) ≤ r) (hr : r < p7000)
    (ht : 0 < a') (htt : 0 < tt) (hprice : a'*tt ≤ ss*t) (hl : n < p7000)
    (h0 : reserve (liftIdeal (mark M F γ)) a' t n (base S * x))
    (hb : a'*r + t*m ≤ n) :
    ∀ w, wordWtFrac ss tt w ≤ tt*m → iterateD w x ∈ liftIdeal (mark M F γ) := by
  have hp : (mark M F γ).IsPrime := point_prime _ _
  have hw : (liftIdeal (mark M F γ)).IsPrime := Ideal.map_isPrime_of_equiv _
  have h3 : pderiv 3 (base S) = 0 := by
    change pderiv (3:Fin 4).castSucc (base S) = 0
    rw [deriv_base,pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero (slice_degree hc)),
      base,map_zero,map_zero]
  have h4 : pderiv 4 (base S) = 0 := by rw [base,pack_v,Polynomial.derivative_C,map_zero]
  exact ((h0.drop hw h3 h4 ht (locate h hn hc A₀ hh hr) hb hl).changeFrac htt hprice).uniformFrac
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_caps stripStaticContent5 cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7000.Plucker
variable {τ v₀ : ℕ}
variable {s : Split M F d₀ w₀ a₀ b₀ τ v}
structure GrantFrac (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (A : Finset K) (L : Cap4) (a b ss tt t : ℕ) (f : Poly5) : Prop where
  deep : f ∈ denseFrac M F A (L,a) b ss tt (tt*t)
  lit : ∀ γ ∈ A, Visible f (mark M F γ)

theorem Split.grantFrac (h : Room L) (hc : leCap4 (exactCap4 s.S) L)
    (hf : leCap4 (cap4OfPoly5 s.f) c) (hs : A ⊆ Γ) (hg : ∀ γ ∈ A, s.good r γ)
    (ht : 0 < τ) (hl : v < p7000) (htt : 0 < tt) (hprice : τ*tt ≤ ss*(3*M.overhead.toNat))
    (hb : τ*r + (3*M.overhead.toNat)*t ≤ v) :
    GrantFrac M F A c a₀ b₀ ss tt t s.f := by
  have hr : r < p7000 :=
    calc
      _ ≤ τ*r := Nat.le_mul_of_pos_left r ht
      _ ≤ v := (Nat.le_add_right _ _).trans hb
      _ < _ := hl
  refine ⟨⟨s.szf.mono ⟨hf,le_rfl⟩ le_rfl,?_⟩,fun γ hγ => (hg γ hγ).2⟩
  intro γ hγ l hd
  exact reduce_orderFrac h s.sn (s.cap hc) s.fac (hg γ hγ).1 hr ht htt hprice hl
    (s.credit γ (hs hγ)) hb l hd

lemma GrantFrac.share (h : GrantFrac M F A L a₀ b₀ ss tt t f)
    (hc : leCap4 L (Slim.box d₀ w)) (ha : a₀ ≤ a) (hb : b₀ ≤ b)
    (hm : m ≤ t) : f ∈ denseFrac M F A (cutBox d₀ w a) b ss tt (tt*m) :=
  ⟨h.deep.1.mono ⟨hc,ha⟩ hb,fun γ hγ l hl => h.deep.2 γ hγ l (hl.trans (Nat.mul_le_mul_left tt hm))⟩

lemma GrantFrac.light (h : GrantFrac M F A L a₀ b₀ ss tt t f)
    (hc : leCap4 L (Slim.box d₀ w)) (ha : a₀ ≤ a) (hb : b₀ ≤ b)
    (hm : m ≤ t) (hγ : γ ∈ A) :
    Lit (denseFrac M F A (cutBox d₀ w a) b ss tt (tt*m)) (mark M F γ) :=
  ⟨f,h.share hc ha hb hm,h.lit _ hγ⟩

lemma GrantFrac.single (h : GrantFrac M F A L a₀ 0 ss tt t f) :
    ∃ q : Poly4, Polynomial.C q = f ∧ ∀ γ ∈ A, Signal q (mark M F γ) := by
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h.deep.1.deg)
  refine ⟨f.coeff 0,he.symm,?_⟩
  intro γ hγ
  obtain ⟨i,hi⟩ := h.lit γ hγ
  by_cases hh : i = 0
  · exact hh ▸ hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h.deep.1.deg.trans_lt (Nat.pos_of_ne_zero hh))] at hi
  obtain ⟨j,hj,hn⟩ := hi
  exfalso
  apply hn
  simp [zCoeff]

end LocalCount
end Ladder
end Rect
end
end Koala7054
