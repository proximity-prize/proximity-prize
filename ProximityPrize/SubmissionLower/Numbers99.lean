import ProximityPrize.SubmissionLower.Link09Height
import ProximityPrize.SubmissionLower.Contact99

section MergedBank99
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
    (hh:P.H.natDegree ≤ 2400) :
    Low6969Fat.HasRank27 w P L (Bank.first).box 900093612 1:=by
  let h:=P.H.natDegree
  let loss:=901105589 + 18 * h - 900093612
  have room:loss ≤ P0_9_4_1.rawBase .first + 2300 * h:=by
    change 901105589 + 18 * h - 900093612 ≤ 11264571 + 2300 * h
    omega
  let W:Window .first h:= ⟨loss,10690,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .first + 2300 * h - W.loss = 10252594 + 2282 * h:=by
    change 11264571 + 2300 * h - (901105589 + 18 * h - 900093612) = _
    omega
  apply layer_physical .first w P L W 18 900093612 1 0 (by decide) (by decide) (by dsimp [W]; decide)
  · change 901105589 + 9089 * h - (901105589 + 18 * h - 900093612) ≤ 900093612 + 9071 * h
    omega
  · change 1 + 262144 * ((10690 + 1) * 10861223999654) + h * Koala6971.LayerCard.cost (Bank.first).box 18 10690 0 ≤
      (10690 + 1) * moment 6789 (P0_9_4_1.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6789,affine6789]
    change h ≤ 2400 at hh
    omega


open Koala6971.HeightFactors
def req99 (i:ℕ) := if i=1 then 21444000000000000 else if i=2 then 20200000000000000 else if i=3 then 19578000000000000 else if i=4 then 19223000000000000 else if i=5 then 18956000000000000 else 32550000000000000
def rhs99 (i:ℕ) := if i=1 then 2194472 else if i=2 then 2272874 else if i=3 then 2312075 else if i=4 then 2334449 else if i=5 then 2351276 else 1494526
def cut99 (i:ℕ) := 903228904-rhs99 i

def plan99 (cut charge:ℕ) : Profile :=
  ⟨2400,cut,7200*charge+1,charge,by decide,by exact Nat.lt_succ_self _⟩

abbrev main99 (i:ℕ):=plan99 (cut99 i) (req99 i)

abbrev Accepted (cut charge:ℕ) := 893904219 ≤ cut ∧ cut ≤ 904081950 ∧
  7200*charge+1 + 262144*(15206*10861479166272) + 2400*633415345784184101 ≤
    15206*((cut-893904219+2300*2400)*7512946471+11226084124875+(131071+2400)*21445461275685)

theorem second99 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2400) {cut charge:ℕ} (ht:Accepted cut charge) :
    Low6969Fat.HasRank27 w P L (Bank.second).box cut (7200*charge+1):=by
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
  apply layer_physical .second w P L W 0 cut (7200*charge+1) 0
    (by decide) (by decide) (by dsimp [W]; decide)
  · change 904081950 + 9120 * h - (904081950 + 0 * h - cut) ≤ cut + 9120 * h
    omega
  · change (7200*charge+1) + 262144 * ((15205 + 1) * 10861479166272) +
        h * Koala6971.LayerCard.cost (Bank.second).box 0 15205 0 ≤
      (15205 + 1) * moment 6820 (P0_9_4_1.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h ≤ 2400 at hh
    linarith only [hh,hc]


theorem mainRank99 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2400) (i:ℕ) :
    Low6969Fat.HasRank27 w P L secondBox (main99 i).cut (main99 i).rank:=by
  apply second99 w P L hh (cut:=cut99 i) (charge:=req99 i)
  unfold cut99 req99 rhs99
  split_ifs <;> decide +kernel

theorem shrink99 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P) (i:ℕ)
    (f:GenericRow) (h:Forced99 (main99 0) (w:=w) (L:=L) f) :
    Forced99 (main99 i) (w:=w) (L:=L) f :=by
  have hc : cut99 i ≤ cut99 0:=by
    change cut99 i ≤ 901734378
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

end MergedBank99

section MergedNumbers99

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 52000
noncomputable section
namespace Koala6980.Height2415
open Koala6971.HeightFactors

def fast99 (b j u:ℕ) := Contact83TaperBudget.sumRange (fun k => mixedCost b j u (1+k)) 1150
theorem fast_eq99 (b j u:ℕ): payment99 b j u = fast99 b j u:= by
  unfold payment99 fast99
  rw [Contact83TaperBudget.sumRange_eq]

def fixedB99 (i:ℕ):= if i=1 then 102 else if i=2 then 109 else if i=3 then 112 else if i=4 then 114 else if i=5 then 116 else 67
def fixedJ99 (i:ℕ):= if i=1 then 29 else if i=2 then 30 else if i=3 then 31 else if i=4 then 32 else if i=5 then 32 else 19

def maxU99:ℕ→ℕ→ℕ
  | 0,1 => 13
  | 0,2 => 11
  | 0,3 => 9
  | 0,4 => 7
  | 0,5 => 4
  | 1,1 => 29
  | 1,2 => 28
  | 1,3 => 27
  | 1,4 => 26
  | 1,5 => 24
  | 1,6 => 23
  | 1,7 => 21
  | 1,8 => 18
  | 1,9 => 16
  | 1,10 => 13
  | 1,11 => 10
  | 1,12 => 7
  | 1,13 => 4
  | 1,14 => 1
  | 2,1 => 32
  | 2,2 => 31
  | 2,3 => 30
  | 2,4 => 28
  | 2,5 => 27
  | 2,6 => 26
  | 2,7 => 24
  | 2,8 => 22
  | 2,9 => 19
  | 2,10 => 17
  | 2,11 => 14
  | 2,12 => 11
  | 2,13 => 8
  | 2,14 => 5
  | 2,15 => 3
  | 3,1 => 33
  | 3,2 => 32
  | 3,3 => 31
  | 3,4 => 30
  | 3,5 => 29
  | 3,6 => 27
  | 3,7 => 25
  | 3,8 => 24
  | 3,9 => 21
  | 3,10 => 19
  | 3,11 => 16
  | 3,12 => 13
  | 3,13 => 11
  | 3,14 => 8
  | 3,15 => 5
  | 3,16 => 3
  | 4,1 => 34
  | 4,2 => 33
  | 4,3 => 32
  | 4,4 => 31
  | 4,5 => 29
  | 4,6 => 28
  | 4,7 => 26
  | 4,8 => 25
  | 4,9 => 22
  | 4,10 => 20
  | 4,11 => 17
  | 4,12 => 15
  | 4,13 => 12
  | 4,14 => 9
  | 4,15 => 7
  | 4,16 => 4
  | 4,17 => 2
  | 5,1 => 35
  | 5,2 => 34
  | 5,3 => 33
  | 5,4 => 31
  | 5,5 => 30
  | 5,6 => 29
  | 5,7 => 27
  | 5,8 => 25
  | 5,9 => 23
  | 5,10 => 21
  | 5,11 => 18
  | 5,12 => 16
  | 5,13 => 13
  | 5,14 => 10
  | 5,15 => 8
  | 5,16 => 5
  | 5,17 => 3
  | _,_ => 0
abbrev conditions99 (a u i r n c t:ℕ) :=
  1 ≤ i ∧ i ≤ 5 ∧ 0 < r ∧ K99 i ≤ r*n ∧
  176132545+(6820*u+a*15205)*n ≤ largeMax99 i ∧
  59558500+(2300*u+2*15205)*n ≤ largeIdx99 i ∧
  Accepted t c ∧ t+48428*(r-1) < 903228904 ∧
  fast99 (a-1) 2 u ≤ c ∧
  fast99 (a-1) 4 (u+1) ≤ req99 i ∧
  fast99 (a-1) 3 (u+1+(88-fixedJ99 i)/3) ≤ req99 i

def Ticket99 (a u:ℕ) : Prop :=
  ∃ i r n c t, conditions99 a u i r n c t ∧
   ∀ B:ℕ,1≤B → B≤17 → fixedB99 i + 2*(B-a)*(maxU99 i B-u)≤342

end Koala6980.Height2415
end

end MergedNumbers99
