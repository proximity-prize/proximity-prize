import ProximityPrize.SubmissionLower.Link09Height
import ProximityPrize.SubmissionLower.Contact99
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Koala6980.Height2415
section Banks2415
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open Koala6971.TrimBank

theorem firstLayer2415 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2427) :
    Low6969Fat.HasRank27 w P L (Bank.first).box 900108443 1:=by
  let h:=P.H.natDegree
  let loss:=901105589 + 18 * h - 900108443
  have room:loss ≤ P0_9_4_1.rawBase .first + 2300 * h:=by
    change 901105589 + 18 * h - 900108443 ≤ 11264571 + 2300 * h
    omega
  let W:Window .first h:= ⟨loss,10690,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .first + 2300 * h - W.loss = 10267425 + 2282 * h:=by
    change 11264571 + 2300 * h - (901105589 + 18 * h - 900108443) = _
    omega
  apply layer_physical .first w P L W 18 900108443 1 0 (by decide) (by decide) (by dsimp [W]; decide)
  · change 901105589 + 9089 * h - (901105589 + 18 * h - 900108443) ≤ 900108443 + 9071 * h
    omega
  · change 1 + 262144 * ((10690 + 1) * 10861223999654) + h * Koala6971.LayerCard.cost (Bank.first).box 18 10690 0 ≤
      (10690 + 1) * moment 6789 (P0_9_4_1.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6789,affine6789]
    change h ≤ 2427 at hh
    omega


open Koala6971.HeightFactors
def req99 (i:ℕ) := if i=1 then 21444000000000000 else if i=2 then 20200000000000000 else if i=3 then 19578000000000000 else if i=4 then 19223000000000000 else if i=5 then 18956000000000000 else 32550000000000000
def rhs99 (i:ℕ) := if i=1 then 2226416 else if i=2 then 2305275 else if i=3 then 2344705 else if i=4 then 2367209 else if i=5 then 2384135 else 1522386
def cut99 (i:ℕ) := 903324512-rhs99 i

def plan99 (cut charge:ℕ) : Profile :=
  ⟨2427,cut,7281*charge+1,charge,by decide,by exact Nat.lt_succ_self _⟩

abbrev main99 (i:ℕ):=plan99 (cut99 i) (req99 i)

abbrev Accepted (cut charge:ℕ) := 893904219 ≤ cut ∧ cut ≤ 904081950 ∧
  7281*charge+1 + 262144*(15206*10861479166272) + 2427*633415345784184101 ≤
    15206*((cut-893904219+2300*2427)*7512946471+11226084124875+(131071+2427)*21445461275685)

theorem second99 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2427) {cut charge:ℕ} (ht:Accepted cut charge) :
    Low6969Fat.HasRank27 w P L (Bank.second).box cut (7281*charge+1):=by
  rcases ht with ⟨ha,hb,hc⟩
  let h:=P.H.natDegree
  let loss:=904081950 + 0 * h - cut
  have room:loss ≤ P0_9_4_1.rawBase .second + 2300 * h:=by
    change 904081950 + 0 * h - cut ≤ 10177731 + 2300 * h
    omega
  let W:Window .second h:= ⟨loss,15205,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .second + 2300 * h - W.loss = (cut-893904219) + 2300 * h:=by
    change 10177731 + 2300 * h - (904081950 + 0 * h - cut) = _
    omega
  apply layer_physical .second w P L W 0 cut (7281*charge+1) 0
    (by decide) (by decide) (by dsimp [W]; decide)
  · change 904081950 + 9120 * h - (904081950 + 0 * h - cut) ≤ cut + 9120 * h
    omega
  · change (7281*charge+1) + 262144 * ((15205 + 1) * 10861479166272) +
        h * Koala6971.LayerCard.cost (Bank.second).box 0 15205 0 ≤
      (15205 + 1) * moment 6820 (P0_9_4_1.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h ≤ 2427 at hh
    linarith only [hh,hc]


theorem mainRank99 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2427) (i:ℕ) :
    Low6969Fat.HasRank27 w P L secondBox (main99 i).cut (main99 i).rank:=by
  apply second99 w P L hh (cut:=cut99 i) (charge:=req99 i)
  unfold cut99 req99 rhs99
  split_ifs <;> decide +kernel

theorem shrink99 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P) (i:ℕ)
    (f:GenericRow) (h:Forced99 (main99 0) (w:=w) (L:=L) f) :
    Forced99 (main99 i) (w:=w) (L:=L) f :=by
  have hc : cut99 i ≤ cut99 0:=by
    change cut99 i ≤ 901802126
    unfold cut99 rhs99
    split_ifs <;> decide
  intro Q hQ
  apply h
  refine Submodule.span_mono (s:=_) ?_ hQ
  rintro T ⟨t,F,a,hF,ht,rfl⟩
  exact ⟨t,F,a,hF,ht.trans hc,rfl⟩

end
end Banks2415
end Koala6980.Height2415
