import ProximityPrize.SubmissionLower.QuinticRows
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Geo Iris71.Certificate.Data
variable {ι : Type} {pool : Finset ι} {w t : ι → ℚ}
variable {M k : ℕ} {E : ℚ} {i : Bin} {L : Layers (value M)}
variable {a : Interval.Terms E}

def lastBand (i : Bin) (T r p : ℕ) : CoarseRows :=
  ⟨⟨0,fun _ => 146000000000,fun b => if b=0 then 215000 else i.stop+1⟩,
    fun _ => T,fun _ => r,fun _ => p⟩

def limitTest (M : ℕ) (i : Bin) (a : Interval.Terms E) (r : CoarseRows) : Bool :=
  decide (i.hi ≤ 8100 ∧ M ≤ 100000000 ∧ r.w r.last ≤ 146000000000) &&
    r.tight 1024 100000000 M 215000 i.stop i.gap a.gl fourthR fourthP
      (unbounded 1024 100000000) cumU cumV

def Limits (M k : ℕ) (a : Interval.Terms E) : Prop :=
  ∀ i ∈ Settlement.lane k, ∃ r, limitTest M i a r = true

theorem Limits.prices (h : Limits M k a) (hi : i ∈ Settlement.lane k) : rat 200 i.hi ≤ 81/2 := by
  obtain ⟨_,h⟩ := h i hi
  have u := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
  exact ((rat_le (by decide : 0<200)).mpr u).trans (by norm_num [rat])

theorem Limits.bound (h : Limits M k a) (hi : i ∈ Settlement.lane k)
    (h₀ : CoarseSource L (value 215000) (value i.gap) (E*Dual.V) pool w t)
    (ht : ∀ P ∈ pool, t P ≤ value i.stop) : (∑ P ∈ pool, w P) ≤ 1460 := by
  obtain ⟨r,hr⟩ := h i hi
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨_,hm,hf⟩ := of_decide_eq_true hc
  have he : a.g.E*a.g.V = E*Dual.V := by rw [a.gc.heavy,a.gc.volume]
  rw [← he] at h₀
  have hl : value M ≤ 1 := (Dual.val_le.mpr hm).trans (by norm_num [Dual.val,Dual.unit,rat])
  have hg := CoarseRows.readyTight (J:=r) h₀ (PayTable.free (by decide) (by decide) hl L) commonQuad a.gv hh
  have hu := (Grid.row hg r.last le_rfl).prefix h₀.nonneg (rat_nonneg _ _) (Grid.last hg)
  rw [filter_true_of_mem ht] at hu
  exact hu.trans ((Dual.val_le.mpr hf).trans (by norm_num [Dual.val,Dual.unit,rat]))

def atEnd0 (i : Bin) : CoarseRows :=
  if i.lo = 0 then lastBand i 3843052 22405184 14194394869644370 else
  if i.lo = 1900 then lastBand i 3843052 21833753 14093261274725410 else
  if i.lo = 3000 then lastBand i 3843052 21525084 14060473494387714 else
  if i.lo = 3900 then lastBand i 3843052 21114508 13990900392901602 else
  if i.lo = 4500 then lastBand i 3843052 20773506 13933167442508738 else
  if i.lo = 4830 then lastBand i 3843052 20773506 13933167442508738 else
  if i.lo = 5080 then lastBand i 3843052 20489716 13883555201530786 else
  if i.lo = 5250 then lastBand i 3843052 20253020 13844039354923906 else
  if i.lo = 5380 then lastBand i 3843052 20253020 13844039354923906 else
  if i.lo = 5480 then lastBand i 3843052 20067924 13808193557871474 else
  if i.lo = 5570 then lastBand i 3843052 19918794 13780382570888034 else
  if i.lo = 5650 then lastBand i 3843052 19783121 13750637774879570 else
  if i.lo = 5720 then lastBand i 3843052 19729156 13744398261140290 else
  if i.lo = 5780 then lastBand i 3843052 19682854 13735170523904834 else
  if i.lo = 5830 then lastBand i 3843052 19599790 13717856436992818 else
  if i.lo = 5870 then lastBand i 3843052 19570701 13715633791417138 else
  if i.lo = 5910 then lastBand i 3843052 19478529 13695189747088162 else
  if i.lo = 5940 then lastBand i 3843052 19478529 13695189747088162 else
  if i.lo = 5970 then lastBand i 3843052 19439226 13689505357871906 else
  if i.lo = 5987 then lastBand i 3843052 19439226 13689505357871906 else
  if i.lo = 6004 then lastBand i 3843052 19337316 13665699427891986 else
  if i.lo = 6021 then lastBand i 3843052 19337316 13665699427891986 else
  if i.lo = 6038 then lastBand i 3843052 19337316 13665699427891986 else
  if i.lo = 6055 then lastBand i 3843052 19280416 13654050402843410 else
  if i.lo = 6072 then lastBand i 3843052 19280416 13654050402843410 else
  if i.lo = 6089 then lastBand i 3843052 19280416 13654050402843410 else
  if i.lo = 6106 then lastBand i 3843052 19224024 13648011678825218 else
  if i.lo = 6123 then lastBand i 3843052 19224024 13648011678825218 else
  if i.lo = 6140 then lastBand i 3843052 19224024 13648011678825218 else
  if i.lo = 6160 then lastBand i 3843052 19130323 13622641307007746 else
  if i.lo = 6190 then lastBand i 3843052 19130323 13622641307007746 else
  if i.lo = 6220 then lastBand i 3843052 19054698 13610028061801202 else
  if i.lo = 6250 then lastBand i 3843052 18978621 13597211879389922 else
  if i.lo = 6280 then lastBand i 3843052 18978621 13597211879389922 else
  if i.lo = 6300 then lastBand i 3843052 18889175 13579814040615634 else
  if i.lo = 6320 then lastBand i 3843052 18889175 13579814040615634 else
  if i.lo = 6340 then lastBand i 3843052 18889175 13579814040615634 else
  if i.lo = 6360 then lastBand i 3843052 18791812 13554280460040914 else
  if i.lo = 6380 then lastBand i 3843052 18791812 13554280460040914 else
  if i.lo = 6400 then lastBand i 3843052 18716297 13542749546592962 else
  if i.lo = 6420 then lastBand i 3843052 18716297 13542749546592962 else
  if i.lo = 6440 then lastBand i 3843052 18716297 13542749546592962 else
  if i.lo = 6460 then lastBand i 3843052 18625918 13526110843288242 else
  if i.lo = 6480 then lastBand i 3843052 18625918 13526110843288242 else
  if i.lo = 6500 then lastBand i 3843052 18525642 13506032944921250 else
  if i.lo = 6520 then lastBand i 3843052 18525642 13506032944921250 else
  if i.lo = 6545 then lastBand i 3843052 18525642 13506032944921250 else
  if i.lo = 6570 then lastBand i 3843052 18346554 13455244956646034 else
  if i.lo = 6600 then lastBand i 3843052 18070072 13376521427335778 else
  if i.lo = 6630 then lastBand i 3843052 18070072 13376521427335778 else
  if i.lo = 6660 then lastBand i 3843052 17789191 13295785705847346 else
  if i.lo = 6700 then lastBand i 3843052 17503830 13212985178831362 else
  if i.lo = 6760 then lastBand i 3843052 17503830 13212985178831362 else
  if i.lo = 6820 then lastBand i 3843052 16987908 13064834576923042 else
  if i.lo = 6880 then lastBand i 3843052 16987908 13064834576923042 else
  if i.lo = 6920 then lastBand i 3843052 16486589 12919891241843010 else
  if i.lo = 6960 then lastBand i 3843052 16486589 12919891241843010 else
  if i.lo = 7000 then lastBand i 3843052 16486589 12919891241843010 else
  if i.lo = 7100 then lastBand i 3843052 15748714 12708767829440674 else
  if i.lo = 7250 then lastBand i 3843052 14689447 12409920783759250 else
  if i.lo = 7500 then lastBand i 3843052 13161503 11991701564536210 else
  if i.lo = 7800 then lastBand i 3843052 10596270 11337662870958162 else
  lastBand i 0 0 0

theorem limits0 : Limits 11912438 0 Interval.bill0 := by
  have h : (Settlement.lane 0).all (fun i => limitTest 11912438 i Interval.bill0 (atEnd0 i)) = true := by decide +kernel
  exact fun i hi => ⟨atEnd0 i, List.all_eq_true.mp h i hi⟩
def atEnd1 (i : Bin) : CoarseRows :=
  if i.lo = 0 then lastBand i 3892699 26455599 53688186074977495251663390515063104308197793134929807561792564498787697558 else
  if i.lo = 2500 then lastBand i 3892699 25727053 870561563593051453114816846419589506779810500 else
  if i.lo = 3700 then lastBand i 3892699 22969135 14834381503970418 else
  if i.lo = 4500 then lastBand i 3892699 20774470 14188555861605282 else
  if i.lo = 5000 then lastBand i 3892699 19306468 13758250604411634 else
  if i.lo = 5400 then lastBand i 3892699 18064918 13394888854977090 else
  if i.lo = 5700 then lastBand i 3892699 17073326 13109539817765266 else
  if i.lo = 6000 then lastBand i 3892699 16027096 12812775831222450 else
  if i.lo = 6300 then lastBand i 3892699 14898857 12496285059889042 else
  if i.lo = 6600 then lastBand i 3892699 13687392 12159052817741346 else
  if i.lo = 6900 then lastBand i 3892699 12255521 11783700593357762 else
  if i.lo = 7200 then lastBand i 3892699 10326162 11313447845343010 else
  if i.lo = 7500 then lastBand i 3892699 6365225 10685409810028834 else
  lastBand i 0 0 0

theorem limits1 : Limits 12176043 1 Interval.bill1 := by
  have h : (Settlement.lane 1).all (fun i => limitTest 12176043 i Interval.bill1 (atEnd1 i)) = true := by decide +kernel
  exact fun i hi => ⟨atEnd1 i, List.all_eq_true.mp h i hi⟩
def atEnd2 (i : Bin) : CoarseRows :=
  if i.lo = 0 then lastBand i 4022479 21996617 14598917438159826 else
  if i.lo = 2500 then lastBand i 4022479 18670195 13627271281752642 else
  if i.lo = 3700 then lastBand i 4022479 16750838 13079517996366050 else
  if i.lo = 4500 then lastBand i 4022479 15292935 12671207266695042 else
  if i.lo = 5000 then lastBand i 4022479 14251573 12387411933902402 else
  if i.lo = 5400 then lastBand i 4022479 13320483 12141529351173346 else
  if i.lo = 5700 then lastBand i 4022479 12523191 11935127181570946 else
  if i.lo = 6000 then lastBand i 4022479 11666457 11720036293128642 else
  if i.lo = 6300 then lastBand i 4022479 10641424 11481825595731730 else
  if i.lo = 6600 then lastBand i 4022479 9250723 11194225995655714 else
  if i.lo = 6900 then lastBand i 4022479 6293591 10837348573091442 else
  lastBand i 0 0 0

theorem limits2 : Limits 12559854 2 Interval.bill2 := by
  have h : (Settlement.lane 2).all (fun i => limitTest 12559854 i Interval.bill2 (atEnd2 i)) = true := by decide +kernel
  exact fun i hi => ⟨atEnd2 i, List.all_eq_true.mp h i hi⟩
def atEnd3 (i : Bin) : CoarseRows :=
  if i.lo = 0 then lastBand i 3859392 22555396 14470544086907986 else
  if i.lo = 2500 then lastBand i 3859392 21759065 14344121724550162 else
  if i.lo = 3700 then lastBand i 3859392 21230972 14266543877766114 else
  if i.lo = 4500 then lastBand i 3859392 20222973 14015645846977394 else
  if i.lo = 5000 then lastBand i 3859392 18810145 13600171111856834 else
  if i.lo = 5400 then lastBand i 3859392 17622104 13251820273121810 else
  if i.lo = 5700 then lastBand i 3859392 16670517 12977584463788386 else
  if i.lo = 6000 then lastBand i 3859392 15668294 12693279103629442 else
  if i.lo = 6300 then lastBand i 3859392 14578196 12387057599100770 else
  if i.lo = 6600 then lastBand i 3859392 13457887 12079690412045810 else
  if i.lo = 6900 then lastBand i 3859392 12302419 11772722656949266 else
  if i.lo = 7200 then lastBand i 3859392 10874203 11415223537873138 else
  if i.lo = 7500 then lastBand i 3859392 8572332 10927038227654834 else
  lastBand i 0 0 0

theorem limits3 : Limits 12087628 3 Interval.bill3 := by
  have h : (Settlement.lane 3).all (fun i => limitTest 12087628 i Interval.bill3 (atEnd3 i)) = true := by decide +kernel
  exact fun i hi => ⟨atEnd3 i, List.all_eq_true.mp h i hi⟩
def atEnd4 (i : Bin) : CoarseRows :=
  if i.lo = 0 then lastBand i 3200717 4483882 9779039640326002 else
  if i.lo = 2000 then lastBand i 3200717 4050497 9776246837840146 else
  if i.lo = 3500 then lastBand i 3200717 3561192 9718407587005026 else
  if i.lo = 4400 then lastBand i 3200717 3091532 49153 else
  if i.lo = 4850 then lastBand i 3200717 2671135 49153 else
  lastBand i 0 0 0

theorem limits4 : Limits 13895017 4 Interval.bill4 := by
  have h : (Settlement.lane 4).all (fun i => limitTest 13895017 i Interval.bill4 (atEnd4 i)) = true := by decide +kernel
  exact fun i hi => ⟨atEnd4 i, List.all_eq_true.mp h i hi⟩
end Iris71.Certificate.Corridor.Auction
end
