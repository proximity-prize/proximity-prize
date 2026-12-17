import ProximityPrize.SubmissionLower.Hot96Prefix
import ProximityPrize.SubmissionLower.Ridge91
import ProximityPrize.SubmissionLower.Slice95
import ProximityPrize.SubmissionLower.Conclusion88
import ProximityPrize.SubmissionLower.AugMore88
import ProximityPrize.SubmissionLower.Solve12Ledger
import ProximityPrize.SubmissionLower.Proof05

/-!
Allocation 01. A retained assignment uses one set of bins from start to finish.
The full and divided strategies split occurrences of the supplied equation,
independently of the chart partition of the vanishing block.
-/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
namespace Koala6979.Solve12
noncomputable section

open Finset Join03
open P1 (K)
open K1_13 (Shape InBox Row extend)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Koala6978.Jet4.Subcase2b (genToGeo)
open Proof07 (Eligible Packing smallCost debit dot)
open Part41 (bank ch clip residual)
open scoped Classical BigOperators

variable {z root «X» v:Shape} {m n u p d cap:ℕ}
  {w:Word} {Γ:Finset K} {s:Messages} {hm:Part19.Messages6979 w Γ s}
  {H:Head w} {f W G:Jets}

def charge (H:Head w):=splitCharge (shape4 H.product).b (shape4 H.product).j

open K1_13 (Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000)
open Proof07.Retained (Grid95)

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p



local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)


private theorem conclusion (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P)
    (ready:Grid95):
    D.paid.card ≤ Part27.combinedBudget-charge H:=by
  have src:D.Source86 jetColumns24000:=
    ⟨columns_down,columns_box,columns_card,cases_on branches,
      retained_supply (fun P => (D.bin P).card) branches⟩
  by_cases regular:∀ (f:Jets),Irreducible f → 0<(shape4 f).t → (shape4 f).t<K1.p →
      Tail95.Hot (shape4 f).b (shape4 f).j → 8≤ν H.product ∨ 15≤delay w f
  case neg =>
    push Not at regular
    obtain ⟨f,hf,ht,hp,hot,low,hd⟩:=regular
    have hz:(shape4 H.product).b=0 ∧ (shape4 H.product).j=0:=by
      rcases head_state H with h|⟨hj,_⟩
      · exact h
      unfold ν at low;omega
    have hzero:charge H=0:=by rw [charge,hz.1,hz.2]; rfl
    rw [hzero,Nat.sub_zero]
    exact exceptional96 D full branches avoid hf ht hp hot (by omega)
  have modest (W:Jets) (hn:W≠0) (hw:InBox (shape4 W) bank):D.Modest86 W ∧ D.Modest88 W:=by
    have each (f:Jets) (hir:Irreducible f) (hd:f ∣ W) (hlt:Part41.weight f < 349):
        1920*Part41.mass D.data D.T f ≤ both91 (shape4 f):=by
      have hb:=Proof05.box_trans (Proof05.box_dvd hn hd) hw
      have hp:=hb.1.trans_lt (by decide:bank.b < K1.p)
      have safety (ht:0<(shape4 f).t) (live:Crit01.live91 (shape4 f)) :
          8≤ν H.product ∨ 15≤delay w f :=
        regular f hir ht ((f.degreeOf_le_totalDegree 3).trans_lt hp) live
      by_cases clean:(shape4 f).t≠0 → ¬Proof08.ridge91 (shape4 f).b (shape4 f).j
      · have safe:=safety
        have single:=clean
        have hs:=small D full avoid hir hp safe
          (fun h => medium86 (head_weight H) (eligible D hir hb h) hlt single)
        have hc:=Part41.direct_price D.data D.mixed hir.ne_zero
          (hs.input branches avoid)
        have hs':=small D full avoid hir hp safe
          (fun h => medium_tilted88 (head_weight H) (eligible D hir hb h) hlt single)
        have hc':=Part41.direct_price D.data D.mixed hir.ne_zero
          (hs'.input branches avoid)
        rw [mul_one] at hc hc'
        exact le_min hc hc'
      push Not at clean
      exact ridge_price91 D full branches avoid hir (Nat.pos_of_ne_zero clean.1)
        ((f.degreeOf_le_totalDegree 3).trans_lt hp) hp (safety (Nat.pos_of_ne_zero clean.1)) clean.2
    exact ⟨fun f hf hd hlt=>(each f hf hd hlt).trans (min_le_left _ _),
           fun f hf hd hlt=>(each f hf hd hlt).trans (min_le_right _ _)⟩
  rcases D.T.eq_empty_or_nonempty with he | ne
  · rw [D.paid_card,he,sum_empty]
    exact Nat.zero_le _
  have pos (hj:3 ≤ (shape4 H.product).j):1 ≤ (shape4 H.product).t:=
    (le_max_left _ _).trans (head_third H hj)
  obtain ⟨E,hl,hs,sub,pow⟩:=augMore88 (fun P => (D.bin P).card) branches H
  cases head_route H with
  | initial h =>
    have losses:=Part41.losses_of_prime_cases D.data src.down src.box D.height src.cases
      (show 765<766 by decide)
    have one:(shape4 (1:Jets)).b=0 ∧ (shape4 (1:Jets)).j=0:=by
      simp [shape4,MvPolynomial.weightedTotalDegree,MvPolynomial.support_one]
    refine le_trans ?_ h
    refine Proof07.Retained.Pressure.finish (D:=D) (J:=jetColumns24000)
      (cap:=256800000000000000) ⟨src,D.data,1,399,3,Or.inl ⟨rfl,rfl⟩,fun i hi=>losses i (by omega),losses,
        src.supply,fun _=>le_rfl,one_ne_zero,?_,?_,?_,?_,modest⟩ ready (fun i hi => letI:i.IsPrime := (branches i hi).prime; (branches i hi).smooth)
    · intro P hP
      exact (D.prime P hP).one_notMem
    · simp [Part41.weight,one.1,one.2]
    · simp
    rw [one.1,one.2]
    unfold Budget88
    decide
  | panel hj fee =>
    exact Proof07.Retained.Pressure.finish (D:=D) (J:=jetColumns24000)
      (cap:=Part27.combinedBudget-charge H) ⟨src,E,H.product,382,14,Or.inr ⟨rfl,rfl⟩,fun i hi=>hl i (by omega),hl,
        hs,sub,H.ne,avoid,(head_weight H).trans_lt (by decide :80 < 349),pow,fee,modest⟩ ready (fun i hi => letI:i.IsPrime := (branches i hi).prime; (branches i hi).smooth)


  | direct95 hj a l r cert z test bounds =>
    obtain ⟨hb,ht,hp,hle⟩:=bounds
    obtain ⟨G,hg,hgB,hon⟩:=delayedChart96 (fun P => (D.bin P).card) branches H.product H.ne H.early avoid (pos hj) (Proof07.index_range H.product).2 hb test
    have paid:=cut (cap:=Part27.combinedBudget-charge H) D full avoid (fun _ _ _ _ => Or.inl (by unfold ν;omega))
      (priced88 r cert hp hb le_rfl (ht.trans (head_third H hj)) (head_weight H) hle)
    obtain ⟨fee,cuts⟩:=paid.cuts branches avoid D.mixed
    have fits:Part27.Fits r.b r.j r.t G:=by
      obtain ⟨a,b,c⟩:=Proof07.wd_shape G
      rw [Part27.fits_iff,←a,←b,←c]
      exact hgB
    rw [D.paid_card]
    exact Part27.root_assignment D.T D.prime D.free hg fits hon (fun P=>(D.bin P).card) fee _
      (fun g hi hf he => (cuts g hi hf he).1)
      (fun g hi hf he => (cuts g hi hf he).2)

theorem accountAll88 (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P)
    (ready:Grid95):
    charge H + D.paid.card ≤ 256800000000000000:=by
  have hs:=conclusion D full branches avoid ready
  have hf:charge H ≤ Part27.combinedBudget:=head_fee H
  change charge H + _ ≤ Part27.combinedBudget
  exact (Nat.add_le_add (Nat.le_refl (charge H)) hs).trans (Nat.add_sub_of_le hf).le
end
end Koala6979.Solve12

