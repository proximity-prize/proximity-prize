import ProximityPrize.SubmissionLower.UltraPhysicalStrong
import ProximityPrize.SubmissionLower.BookRectMetricLineFit7054
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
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
local instance denseRingUltraPhysicalPool : CommRing Poly5 := inferInstance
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

variable {R₁ : Ramp}

lemma weightedRampFrac.mono {c : Class4} (hs : Δ ⊆ A)
    (h : ¬baseOf (denseFrac M F A c b₀ ss tt (tt*m)) ⊥) :
    (weightedRampFrac M F A c b₀ ss tt m h).floor ≤
      (weightedRampFrac M F Δ c b₀ ss tt m (denseFrac.fewer hs h)).floor :=
  fun _ => denseFrac.steady hs

lemma chain_dualFrac (ss tt k : ℕ) (l : List (Fin 5)) (f : Poly5) :
    iterateD l (dual (f.coeff k)) = 0 ∨
      ∃ s : List (Fin 5), wordWtFrac ss tt s = wordWtFrac ss tt l ∧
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
    have hs : stepWtFrac ss tt t.castSucc = stepWtFrac ss tt (jump t) := by fin_cases t <;> rfl
    have ht : partials (l++[t.castSucc]) f = partials l (lower t.castSucc f) := by
      apply (pack BaseField).injective
      rw [packed_partials,packed_partials,packed_lower,iterateD_append]
      rfl
    exact .inr ⟨l++[t.castSucc],by rw [wordWtFrac_append,wordWtFrac_append,hm];simp [wordWtFrac,hs],
      by rwa [ht]⟩

abbrev centralFrac (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (A : Finset K) (c : Cap4) (a b₀ ss tt m : ℕ) (h : ¬baseOf (denseFrac M F A (c,a) b₀ ss tt (tt*m)) ⊥) :=
  weightedRampFrac M F A (c,a) b₀ ss tt m h

variable {h : ¬baseOf (denseFrac M F A (c,a) b₀ ss tt (tt*m)) ⊥}

abbrev restingFrac (b : ℕ) (h : ¬baseOf (denseFrac M F A (c,a) b₀ ss tt (tt*m)) ⊥) :=
  asleep (centralFrac M F A c a b₀ ss tt m h) b M F A

lemma restingFrac.sub (b : ℕ) (h : ¬baseOf (denseFrac M F A (c,a) b₀ ss tt (tt*m)) ⊥) :
    restingFrac b h ⊆ A := filter_subset _ _

abbrev switchedFrac (b : ℕ) (h : ¬baseOf (denseFrac M F A (c,a) b₀ ss tt (tt*m)) ⊥) :=
  weightedRampFrac M F (restingFrac b h) (c,a) b₀ ss tt m (denseFrac.fewer (restingFrac.sub b h) h)

abbrev groupPoolFrac (b : ℕ) (h : ¬baseOf (denseFrac M F A (c,a) b₀ ss tt (tt*m)) ⊥) :=
  unionPool (centralFrac M F A c a b₀ ss tt m h) (switchedFrac b h) b (weightedRampFrac.mono (restingFrac.sub b h) h)

theorem dual_memFrac (hs : A ⊆ Γ) (h : ¬baseOf (denseFrac M F A (c,a) b₀ ss tt (tt*m)) ⊥)
    (hf : f ∈ denseFrac M F A (c,a) b₀ ss tt (2*(tt*(m-b)))) (hk : HasCap4 (f.coeff k) (c,b₀)) :
    swapZVConj (f.coeff k) ∈ (switchedFrac b h).floor b := by
  refine ⟨dual_up hk,?_⟩
  intro γ hγ l hl
  change iterateD l (dual (f.coeff k)) ∈ _
  rcases chain_dualFrac ss tt k l f with h0|⟨s,hs',he⟩
  · rw [h0];exact Ideal.zero_mem _
  obtain ⟨hγ',hv⟩ := mem_filter.mp hγ
  rw [he,in_dual (hs hγ'),base,mem_pack]
  have hp := hv _ (denseFrac.shift (n:=tt*(m-b)) (w:=s) hf (by omega))
  rw [Ideal.mem_map_C_iff] at hp
  exact hp k

lemma groupPoolFrac.includes (h : ¬baseOf (denseFrac M F A (c,a) b₀ ss tt (tt*m)) ⊥) (b : ℕ) (W : Ideal Poly5) :
    (centralFrac M F A c a b₀ ss tt m h).floor ≤ ((groupPoolFrac b h).atV W).floor := by
  simp only [groupPoolFrac,unionPool]
  split
  · exact weightedRampFrac.mono (restingFrac.sub b h) h
  exact le_rfl

lemma groupPoolFrac.marks (h : ¬baseOf (denseFrac M F A (c,a) b₀ ss tt (tt*m)) ⊥) (b : ℕ) (hγ : γ ∈ A) :
    (groupPoolFrac b h).finish m (mark M F γ) := by
  simp only [Pool.finish,groupPoolFrac,unionPool]
  split
  next hv => exact denseFrac.marks (show γ ∈ restingFrac b h from mem_filter.mpr ⟨hγ,hv⟩)
  exact denseFrac.marks hγ

lemma groupPoolFrac.fixed (h : ¬baseOf (denseFrac M F A (c,a) b₀ ss tt (tt*m)) ⊥)
    (hv : frozenAt (centralFrac M F A c a b₀ ss tt m h) b V) (hs : V ≤ W) :
    (groupPoolFrac b h).atV W = switchedFrac b h := by
  simp only [groupPoolFrac,unionPool,ite_eq_left (hv.rise hs)]

lemma groupPoolFrac.again (h : ¬baseOf (denseFrac M F A (c,a) b₀ ss tt (tt*m)) ⊥)
    (hs : A ⊆ Γ) (hf : f ∈ denseFrac M F A (c,a) b₀ ss tt (2*(tt*(m-b))))
    (hc : ∀ k, HasCap4 (f.coeff k) (c,b₀)) (hp : b₀ < p7000)
    (ht : Visible f (mark M F γ)) (hγ : γ ∈ A) (hl : V ≤ mark M F γ)
    (hv : Second (centralFrac M F A c a b₀ ss tt m h) d b V) (hw : V ≤ W)
    (hb : baseOf (((groupPoolFrac b h).atV W).floor b) V) :
    movingAt (liftIdeal V) 4 := by
  by_contra hm
  have hr := hv.frozenAt hm (fun _ _ hx => lt_of_le_of_lt hx.1.deg hp)
  rw [groupPoolFrac.fixed h hr hw] at hb
  obtain ⟨k,hk⟩ := ht
  exact hm (hk.rev (hs hγ) (lt_of_le_of_lt (slice_degree (hc k)) hp) hl
    (hb _ (dual_memFrac hs h hf (hc k))))

namespace Route
variable {p : Panel}
structure HoldsFrac (p : Panel) (ss tt : ℕ) (R₀ : Ramp) : Prop where
  depth : DeepFrac R₀ ss tt p.m
  strong : StrongFrac R₀ ss tt p.m
  size : ∀ i, ∀ f ∈ R₀.floor i, Size f p.slot p.b

lemma HoldsFrac.make (htt : tt ≤ ss) (h : ¬baseOf (denseFrac M F A p.slot p.b ss tt (tt*p.m)) ⊥) :
    HoldsFrac p ss tt (weightedRampFrac M F A p.slot p.b ss tt p.m h) :=
  ⟨weightedRampFrac.deep h,weightedRampFrac.strong htt h,fun _ _ hf => hf.1⟩

lemma HoldsFrac.pool (htt : tt ≤ ss) (h : ¬baseOf (denseFrac M F A p.slot p.b ss tt (tt*p.m)) ⊥)
    (V : Ideal Poly5) : HoldsFrac p ss tt ((groupPoolFrac p.j h).atV V) := by
  simp only [groupPoolFrac,unionPool]
  split
  · exact HoldsFrac.make htt _
  · exact HoldsFrac.make htt h


lemma HoldsFrac.toHolds {p : Panel} (h : HoldsFrac p ss tt R₀)
    (hceil : ss≤tt*p.e) : Holds p R₀ := by
  refine ⟨DeepFrac.of_mul_le h.depth hceil, ?_, h.size⟩
  intro D hd i hi f hf
  have hh := StrongFrac.repeated (l:=1) (j:=i+p.e) h.strong hd hf (Nat.le_add_right _ _) hi (by simpa using hceil)
  simpa using hh

end Route
end Ladder
end Rect
end
end Koala7054
