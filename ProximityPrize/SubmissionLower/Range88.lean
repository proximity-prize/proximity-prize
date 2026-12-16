import ProximityPrize.SubmissionLower.Band88
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore
open Part41
open Part19 (Messages6979)
open scoped Classical BigOperators
local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

open Pass86
namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

open Part41.Slices88
open Solve12 (Budget88 rent88)

def checkedRange (pivot j:ℕ):ℕ → List Band → Bool
 | u,[] => decide (pivot≤u)
 | u,B::bs =>
   decide (u≤B.stop ∧ B.stop<398 ∧ norm89 u=norm89 B.stop) &&
   (decide (13920/(430-B.stop)<j) ||
      coverCheck88 u B.stop j (max ((j+2)/3) (norm89 u-5*j)) (32160/(430-B.stop)) 0 (j/3) B.plan) &&
   checkedRange pivot j (B.stop+1) bs


theorem range_ok88 {p j u:ℕ} (bands:List Band) (h:checkedRange p j u bands=true) (go:Eligible88 j p):Eligible88 j u:=by
  induction bands generalizing u with
  | nil =>
    rw [checkedRange] at h
    have := of_decide_eq_true h
    intro w Γ s hm D J cap P i lo hi
    exact go w Γ s hm D J cap P i (by omega) hi
  | cons B bands ih =>
    rw [checkedRange] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hs,ok⟩,later⟩:=h
    have hu:=of_decide_eq_true hs
    intro w Γ s hm D J cap P i lo hi all f hf hp hw hj common
    by_cases test:i≤B.stop
    · have hcommon:∀ W∈layer D.data J (B.stop+1),f∣W:=by
        intro W hW
        exact common W (layer_anti D.data J (show i+1≤B.stop+1 by omega) hW)
      have nm:norm89 u=norm89 i:=le_antisymm (norm_anti lo) ((norm_anti test).trans_eq hu.2.2.symm)
      have openU:D.AllOpen88 J u:=by
        unfold AllOpen88
        rw [nm]
        refine ⟨?_,all.2⟩
        intro g hg gp gw
        obtain ⟨Q,hQ,hdiv⟩:=all.1 g hg gp gw
        exact ⟨Q,layer_anti D.data J lo hQ,hdiv⟩
      have hb:=P.common_bounds hf hp hu.2.1 hcommon
      rw [←nm] at hw
      rw [hj] at ok
      rcases Bool.or_eq_true_iff.mp ok with z|good
      · have:=of_decide_eq_true z;omega
      have ha:=jbound86 f
      have ht:=(index_range f).2
      change norm89 u≤(shape4 f).b +5*(shape4 f).j at hw
      exact P.covered openU hf hp hw hcommon (by omega) hb.1 (Nat.zero_le _)
        (by omega) good
    exact ih (u:=B.stop+1) later w Γ s hm D J cap P i (by omega) hi all f hf hp hw hj common


theorem finish_range88 (j:ℕ):Eligible88 j 398:=by
  intro w Γ s hm D J cap P i lo hi
  omega


end Retained
end
end Koala6979.Proof07

