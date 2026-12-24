import ProximityPrize.SubmissionLower.BookSpringPrice7059
import ProximityPrize.SubmissionLower.UltraPhysicalFraction

set_option autoImplicit false
set_option Elab.async false
section RectMetricShort7054

set_option maxHeartbeats 860000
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
local instance FractionCompress7063Ring : CommRing Poly5 := inferInstance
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


variable {ss tt : ℕ}
lemma DeepFrac.jetpow (hh : DeepFrac R₀ ss tt m) (hne : n ≤ m) (hb : baseOf (R₀.floor n) W)
    (hi : f ∈ R₀.floor i) (hij : i ≤ n) (hts : tt ≤ ss) (hr : ss*r ≤ tt*(n-i)) (hx : W ≤ locus parameter C)
    (hm : (C.map toPoly3Z).IsMaximal)
    [Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z)]
    (hs : Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z) < p7000) (hr' : r < p7000) :
    toPoly3Z (specFrob f) ∈ (C.map toPoly3Z)^(r+1) := by
  let P := C.map toPoly3Z
  let : Field (Poly3Z ⧸ P) := Ideal.Quotient.field P
  have : CharP RatZ p7000 := Bezoutian3Cap7000.charP_ratZ
  have : Algebra.IsSeparable RatZ (Poly3Z ⧸ P) :=
    Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char Bezoutian3Cap7000.prime_p7000 hs
  have : Algebra.FormallyEtale RatZ (Poly3Z ⧸ P) := Algebra.FormallyEtale.of_isSeparable _ _
  have hs' := jet_project (r:=r) (e:=1) (q:=pack BaseField f)
    (fun w hw => hh hne hb hi w hij ((wordWtFrac_le_length hts w).trans ((Nat.mul_le_mul_left ss (by simpa using hw)).trans hr))) hx
  rw [reduce5_pack] at hs'
  exact hs'.in_power hm.isPrime hr'

theorem Compress.useFrac (h : Compress R₀ j r x L) (hv : Valid D M κ L) (hh : DeepFrac R₀ ss tt m) (hne : n ≤ m)
    (hb : baseOf (R₀.floor n) W) (hij : i ≤ n) (hts : tt ≤ ss) (hr : ss*r ≤ tt*(n-i)) (hx : W ≤ locus parameter C)
    (hc : Several C) (hn : j < p7000) (hd : curveDeg4 C UClass4 ≤ (j:ℚ))
    (hs : clearOn R₀ i C) : Cover x (C.map toPoly3Z) ∨ PricedCurve M L C := by
  by_cases hy : Koala7059.Spring.alone (C.map toPoly3Z) (h.width*h.step)
  case neg =>
    unfold Koala7059.Spring.alone at hy
    push Not at hy
    obtain ⟨f,hf,hf',hf0⟩ := hy
    exact .inr (hc.short hv h.lo h.hi h.edge hf hf0 hf')
  left
  have hf := rank_at hc.hp hc.dim hc.dz (hd.trans_lt (Nat.cast_lt.mpr hn))
  have := hf.finite
  refine Koala7059.Spring.cover h.tall h.grow h.step_lt (Nat.succ_pos _) hy hf.maximal
    (Nat.cast_le.mp (hf.price.trans hd)) h.fit ?_
  intro I hp hlt
  by_contra! he
  have hQ : I.comap toPoly3Z ≤ C :=
    fun f hf => (mem_map_toPoly3Z_iff hc.hp hc.dz f).mp (hlt.le hf)
  refine hlt.not_ge (Ideal.map_le_iff_le_comap.mpr (hs _ (hp.comap _) hQ ?_))
  intro f hi
  change toPoly3Z (specFrob f) ∈ I
  by_contra ha
  obtain ⟨a,b,hf'⟩ := h.reach i f hi
  exact he _ ha (hh.jetpow hne hb hi hij hts hr hx hf.maximal hf.small h.small)
    (room_iff.mpr (toPoly3Z_support_subset (Koala7000.FloorBeforeFrob.specFrob_hasCap4 hf'.deg hf'.cap)))

end Ladder
end Rect
end
end Koala7054
end RectMetricShort7054
