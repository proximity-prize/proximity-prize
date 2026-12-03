import ProximityPrize.SubmissionLower.CP_NeckQuintAxis
import ProximityPrize.SubmissionLower.CP_CubicPowerRules
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.CP_CubicContactWindows
import ProximityPrize.SubmissionLower.CP_MidJoinStockLedger
set_option Elab.async false

-- merge9 module CP_NeckOwnedSpread
section Merged_CP_NeckOwnedSpread

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace Checkpoint.NeckOwnedSpread

noncomputable section
open Finset Polynomial
open K1_14 (Equation L Shape)
open K1_14_1 (CRTLift PoleData)
open K1_14_3 (Parent SeedClosure SeedField Surface)
open Research6966
open Research6969.SpreadCatalogue (shape box nodes moment node_eq pole_cap)

theorem of_bank_excluded {h e nodeRows poleMoment : ℕ} {D : PoleData h}
    (crt : CRTLift D) (word : K1.I → L) (lo : 2329 ≤ h) (hi : h ≤ 2333)
    (bank : Shape) (fits : TerminalBanks.inside bank shape)
    (top : 0 < bank.m * 179720) (small : bank.m * 179720 < K1.p)
    (boxFit : box 0 + box 1 ≤ bank.U) (charB : bank.B < K1.p)
    (width : bank.B * (131071-h) ≤ bank.m * 179720)
    (nodeCap : P1_7_1.nodeRows bank ≤ nodeRows)
    (poleCap : P1_7_1.groupedPoleMoment bank.B bank.J ≤ poleMoment)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    {S : Finset Surface} {H : Equation}
    (on : NativeWitnessBank.witnessed N (NearBook.owning N.poly S) H)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass crt word 179720 shape q)
    (ep : 0 < e)
    (exclude : PadeCutoff.excluded 179720 h e G.graphDegree e bank box nodeRows poleMoment) :
    H.natDegree < e := by
  classical
  let owned := NearBook.owning N.poly S
  have sub : owned ⊆ S := filter_subset _ _
  by_contra! high
  obtain ⟨ordinates,slope,size,graph⟩ := OwnedSpread.samples N on geo high
  have permitted := PadeCutoff.not_excluded (h:=h) (A:=179720) (e:=e)
    (by omega) (by omega) (by change h < 2130706433; omega) crt word box
    fits top small boxFit charB width nodeCap poleCap
    (fun q hq => geo q (sub hq)) (fun q hq => pass q (sub hq)) on.1 ep high ordinates slope
    ((G.primitive_map (algebraMap SeedField SeedClosure)).mpr gp) graph
  rw [Pade.Row.degree_map, size] at permitted
  exact permitted exclude

private structure Bank where
  profile : Shape
  nodeRows : ℕ
  poleMoment : ℕ
  cutoff : ℕ
  costCap : ℕ

private def bank : Fin 4 → Bank := ![
  ⟨⟨2978,4150,900,530820⟩,794969684312064,8153520265892,83,1275868013⟩,
  ⟨⟨2950,4111,900,530820⟩,778340368384000,7909447957828,37,1257679217⟩,
  ⟨⟨2925,4076,900,530820⟩,763649241907200,7694683066018,27,1239929188⟩,
  ⟨⟨2925,4057,900,530820⟩,763649241907200,7579775322151,23,1233091374⟩]

private theorem node_rows (i : Fin 4) : P1_7_1.nodeRows (bank i).profile = (bank i).nodeRows := by
  have first : 2 * (bank i).profile.J ≤ (bank i).profile.m := by fin_cases i <;> decide
  have second : (bank i).profile.m + (bank i).profile.J ≤ (bank i).profile.B+1 := by fin_cases i <;> decide
  have rank := P1_7_1_2.six_nodeRows (bank i).profile first second
  have closed : 262144*P1_7_1_2.sixPerNode ((bank i).profile.m-2*(bank i).profile.J)
      (bank i).profile.J = 6*(bank i).nodeRows := by fin_cases i <;> decide +kernel
  rw [closed] at rank
  omega

private theorem pole_moment (i : Fin 4) :
    P1_7_1.groupedPoleMoment (bank i).profile.B (bank i).profile.J ≤ (bank i).poleMoment := by
  fin_cases i <;> exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)

private theorem cost_bank (i : Fin 4) :
    SpreadInterval.costSum (bank i).profile 179720 (bank i).cutoff (i.val+3) (bank i).cutoff
      2329 2333 ≤ (bank i).costCap := by
  fin_cases i <;> exact ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem exclude_bank {h : ℕ} (i : Fin 4) (lo : 2329 ≤ h) (hi : h ≤ 2333) :
    PadeCutoff.excluded 179720 h (bank i).cutoff (i.val+3) (bank i).cutoff (bank i).profile
      box (bank i).nodeRows (bank i).poleMoment := by
  have ap : 0 < i.val+3 := by omega
  have ep : 0 < (bank i).cutoff := by fin_cases i <;> decide
  have narrow : (bank i).profile.J < SpreadInterval.D - 2333 := by fin_cases i <;> decide
  have wide : (bank i).profile.B * (SpreadInterval.D-2329) ≤ (bank i).profile.m*179720 := by
    fin_cases i <;> decide
  have order : 2 * SpreadInterval.D * SpreadInterval.maxOrder (bank i).profile (bank i).cutoff <
      (bank i).profile.m*179720 := by fin_cases i <;> decide
  apply SpreadInterval.excluded (by decide) lo hi (by decide) narrow ap ep wide order
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;> apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (cost_bank i)) _).trans_lt
  all_goals fin_cases i <;> decide +kernel

theorem bound_optimized {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : K1.I → L)
    (lo : 2329 ≤ h) (hi : h ≤ 2333)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    {S : Finset Surface} {H : Equation}
    (on : NativeWitnessBank.witnessed N (NearBook.owning N.poly S) H)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass crt word 179720 shape q) :
    (G.graphDegree = 3 → H.natDegree < 83) ∧
    (G.graphDegree = 4 → H.natDegree < 37) ∧
    (G.graphDegree = 5 → H.natDegree < 27) ∧
    (G.graphDegree = 6 → H.natDegree < 23) := by
  have step (i : Fin 4) (degree : G.graphDegree = i.val+3) : H.natDegree < (bank i).cutoff := by
    have fits : TerminalBanks.inside (bank i).profile shape := by unfold TerminalBanks.inside; fin_cases i <;> decide
    have top : 0 < (bank i).profile.m*179720 := by fin_cases i <;> decide
    have small : (bank i).profile.m*179720 < K1.p := by fin_cases i <;> decide
    have boxFit : box 0+box 1 ≤ (bank i).profile.U := by fin_cases i <;> decide
    have charB : (bank i).profile.B < K1.p := by fin_cases i <;> decide
    have width : (bank i).profile.B*(131071-h) ≤ (bank i).profile.m*179720 := by
      apply (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo _)).trans
      fin_cases i <;> decide
    have ep : 0 < (bank i).cutoff := by fin_cases i <;> decide
    apply of_bank_excluded crt word lo hi (bank i).profile fits top small boxFit charB width
      (node_rows i).le (pole_moment i) N gp on geo pass ep
    rw [degree]
    exact exclude_bank i lo hi
  exact ⟨step 0, step 1, step 2, step 3⟩

#print axioms bound_optimized

end
end Checkpoint.NeckOwnedSpread

end Merged_CP_NeckOwnedSpread

-- merge9 module CP_NeckCubicPowerData
section Merged_CP_NeckCubicPowerData

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
namespace Checkpoint.NeckCubicPower
noncomputable section
open Finset Polynomial
open K1_14 (L Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Parent Surface SeedField)
open Research6966
open CubicPowerRules

def row : Case :=
  ⟨⟨⟨2850,3962,869,530820⟩,701577873326080,6834052885123⟩,64,3,64,386213,33,80000⟩

private def fastCost (k : ℕ) : ℕ :=
  let w := ZSpreadFast.upF (2850*179720) 2329 k
  let g := min 3962 ((w+869)/128738)
  let t := Pade.layers 3 64 g 869 k
  let b := min (3962-3*t) ((w-t*386213+(869-t))/128738)
  let side := 160002-t*33
  let residual := if t*3≤3962 ∧ t≤869 ∧ t*386213≤w ∧ t*33≤160000 then
      ZSpreadFast.lexF b (869-t) 64 (k-t)*(side/2*(side-side/2)) else 0
  min (ZSpreadFast.lexF g 869 64 k*6400160001) residual

private theorem fastCost_eq (k : ℕ) : fastCost k=caseCost row 2329 2333 k := by
  unfold fastCost caseCost PowerBox.residual PowerBox.balanced PowerBox.boundGrade
  simp only [ZSpreadFast.lexF_eq, Nat.mul_comm 3]
  rfl

private def chunk (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => chunk start n + fastCost (start+n+1)

private theorem chunk_split (start len : ℕ) : chunk 0 (start+len)=chunk 0 start+chunk start len := by
  induction len with
  | zero => simp [chunk]
  | succ n ih =>
    rw [Nat.add_succ]
    change chunk 0 (start+n) + fastCost (0+(start+n)+1) =
      chunk 0 start + (chunk start n + fastCost (start+n+1))
    rw [Nat.zero_add, ih, Nat.add_assoc]

private theorem chunk_total (n : ℕ) : HelperWindowGrouping.sumCount (fun i=>fastCost (i+1)) n=chunk 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [HelperWindowGrouping.sumCount,chunk,ih,Nat.zero_add]

private theorem block0 : chunk 0 32=626258625772090464 := by decide +kernel
private theorem prefix0 : chunk 0 32=626258625772090464 := block0
private theorem block1 : chunk 32 32=612418932586248066 := by decide +kernel
private theorem prefix1 : chunk 0 64=1238677558358338530 := by
  calc
    chunk 0 64 = chunk 0 32 + chunk 32 32 := chunk_split 32 32
    _ = 1238677558358338530 := by rw [prefix0, block1]
private theorem block2 : chunk 64 32=587507507232625123 := by decide +kernel
private theorem prefix2 : chunk 0 96=1826185065590963653 := by
  calc
    chunk 0 96 = chunk 0 64 + chunk 64 32 := chunk_split 64 32
    _ = 1826185065590963653 := by rw [prefix1, block2]
private theorem block3 : chunk 96 32=547905994301330607 := by decide +kernel
private theorem prefix3 : chunk 0 128=2374091059892294260 := by
  calc
    chunk 0 128 = chunk 0 96 + chunk 96 32 := chunk_split 96 32
    _ = 2374091059892294260 := by rw [prefix2, block3]
private theorem block4 : chunk 128 32=504626118600336632 := by decide +kernel
private theorem prefix4 : chunk 0 160=2878717178492630892 := by
  calc
    chunk 0 160 = chunk 0 128 + chunk 128 32 := chunk_split 128 32
    _ = 2878717178492630892 := by rw [prefix3, block4]
private theorem block5 : chunk 160 32=463487880214256186 := by decide +kernel
private theorem prefix5 : chunk 0 192=3342205058706887078 := by
  calc
    chunk 0 192 = chunk 0 160 + chunk 160 32 := chunk_split 160 32
    _ = 3342205058706887078 := by rw [prefix4, block5]
private theorem block6 : chunk 192 32=424527343115246810 := by decide +kernel
private theorem prefix6 : chunk 0 224=3766732401822133888 := by
  calc
    chunk 0 224 = chunk 0 192 + chunk 192 32 := chunk_split 192 32
    _ = 3766732401822133888 := by rw [prefix5, block6]
private theorem block7 : chunk 224 32=387647466741150803 := by decide +kernel
private theorem prefix7 : chunk 0 256=4154379868563284691 := by
  calc
    chunk 0 256 = chunk 0 224 + chunk 224 32 := chunk_split 224 32
    _ = 4154379868563284691 := by rw [prefix6, block7]
private theorem block8 : chunk 256 32=352727271076770664 := by decide +kernel
private theorem prefix8 : chunk 0 288=4507107139640055355 := by
  calc
    chunk 0 288 = chunk 0 256 + chunk 256 32 := chunk_split 256 32
    _ = 4507107139640055355 := by rw [prefix7, block8]
private theorem block9 : chunk 288 32=319801010326595946 := by decide +kernel
private theorem prefix9 : chunk 0 320=4826908149966651301 := by
  calc
    chunk 0 320 = chunk 0 288 + chunk 288 32 := chunk_split 288 32
    _ = 4826908149966651301 := by rw [prefix8, block9]
private theorem block10 : chunk 320 32=288760866945482222 := by decide +kernel
private theorem prefix10 : chunk 0 352=5115669016912133523 := by
  calc
    chunk 0 352 = chunk 0 320 + chunk 320 32 := chunk_split 320 32
    _ = 5115669016912133523 := by rw [prefix9, block10]
private theorem block11 : chunk 352 32=259581626797670673 := by decide +kernel
private theorem prefix11 : chunk 0 384=5375250643709804196 := by
  calc
    chunk 0 384 = chunk 0 352 + chunk 352 32 := chunk_split 352 32
    _ = 5375250643709804196 := by rw [prefix10, block11]
private theorem block12 : chunk 384 32=232142476484275050 := by decide +kernel
private theorem prefix12 : chunk 0 416=5607393120194079246 := by
  calc
    chunk 0 416 = chunk 0 384 + chunk 384 32 := chunk_split 384 32
    _ = 5607393120194079246 := by rw [prefix11, block12]
private theorem block13 : chunk 416 32=206482098970916955 := by decide +kernel
private theorem prefix13 : chunk 0 448=5813875219164996201 := by
  calc
    chunk 0 448 = chunk 0 416 + chunk 416 32 := chunk_split 416 32
    _ = 5813875219164996201 := by rw [prefix12, block13]
private theorem block14 : chunk 448 32=182443554358844876 := by decide +kernel
private theorem prefix14 : chunk 0 480=5996318773523841077 := by
  calc
    chunk 0 480 = chunk 0 448 + chunk 448 32 := chunk_split 448 32
    _ = 5996318773523841077 := by rw [prefix13, block14]
private theorem block15 : chunk 480 32=159977578187481890 := by decide +kernel
private theorem prefix15 : chunk 0 512=6156296351711322967 := by
  calc
    chunk 0 512 = chunk 0 480 + chunk 480 32 := chunk_split 480 32
    _ = 6156296351711322967 := by rw [prefix14, block15]
private theorem block16 : chunk 512 32=139109057993519399 := by decide +kernel
private theorem prefix16 : chunk 0 544=6295405409704842366 := by
  calc
    chunk 0 544 = chunk 0 512 + chunk 512 32 := chunk_split 512 32
    _ = 6295405409704842366 := by rw [prefix15, block16]
private theorem block17 : chunk 544 32=119783040893126536 := by decide +kernel
private theorem prefix17 : chunk 0 576=6415188450597968902 := by
  calc
    chunk 0 576 = chunk 0 544 + chunk 544 32 := chunk_split 544 32
    _ = 6415188450597968902 := by rw [prefix16, block17]
private theorem block18 : chunk 576 32=101942585546804948 := by decide +kernel
private theorem prefix18 : chunk 0 608=6517131036144773850 := by
  calc
    chunk 0 608 = chunk 0 576 + chunk 576 32 := chunk_split 576 32
    _ = 6517131036144773850 := by rw [prefix17, block18]
private theorem block19 : chunk 608 32=85525315878414342 := by decide +kernel
private theorem prefix19 : chunk 0 640=6602656352023188192 := by
  calc
    chunk 0 640 = chunk 0 608 + chunk 608 32 := chunk_split 608 32
    _ = 6602656352023188192 := by rw [prefix18, block19]
private theorem block20 : chunk 640 32=70502344483752345 := by decide +kernel
private theorem prefix20 : chunk 0 672=6673158696506940537 := by
  calc
    chunk 0 672 = chunk 0 640 + chunk 640 32 := chunk_split 640 32
    _ = 6673158696506940537 := by rw [prefix19, block20]
private theorem block21 : chunk 672 32=56811692120402184 := by decide +kernel
private theorem prefix21 : chunk 0 704=6729970388627342721 := by
  calc
    chunk 0 704 = chunk 0 672 + chunk 672 32 := chunk_split 672 32
    _ = 6729970388627342721 := by rw [prefix20, block21]
private theorem block22 : chunk 704 32=44406020548732015 := by decide +kernel
private theorem prefix22 : chunk 0 736=6774376409176074736 := by
  calc
    chunk 0 736 = chunk 0 704 + chunk 704 32 := chunk_split 704 32
    _ = 6774376409176074736 := by rw [prefix21, block22]
private theorem block23 : chunk 736 32=33227994073522829 := by decide +kernel
private theorem prefix23 : chunk 0 768=6807604403249597565 := by
  calc
    chunk 0 768 = chunk 0 736 + chunk 736 32 := chunk_split 736 32
    _ = 6807604403249597565 := by rw [prefix22, block23]
private theorem block24 : chunk 768 32=23247600354564848 := by decide +kernel
private theorem prefix24 : chunk 0 800=6830852003604162413 := by
  calc
    chunk 0 800 = chunk 0 768 + chunk 768 32 := chunk_split 768 32
    _ = 6830852003604162413 := by rw [prefix23, block24]
private theorem block25 : chunk 800 32=14411249270265657 := by decide +kernel
private theorem prefix25 : chunk 0 832=6845263252874428070 := by
  calc
    chunk 0 832 = chunk 0 800 + chunk 800 32 := chunk_split 800 32
    _ = 6845263252874428070 := by rw [prefix24, block25]
private theorem block26 : chunk 832 32=6668762290840418 := by decide +kernel
private theorem prefix26 : chunk 0 864=6851932015165268488 := by
  calc
    chunk 0 864 = chunk 0 832 + chunk 832 32 := chunk_split 832 32
    _ = 6851932015165268488 := by rw [prefix25, block26]
private theorem block27 : chunk 864 32=870891859089285 := by decide +kernel
private theorem prefix27 : chunk 0 896=6852802907024357773 := by
  calc
    chunk 0 896 = chunk 0 864 + chunk 864 32 := chunk_split 864 32
    _ = 6852802907024357773 := by rw [prefix26, block27]
private theorem block28 : chunk 896 32=0 := by decide +kernel
private theorem prefix28 : chunk 0 928=6852802907024357773 := by
  calc
    chunk 0 928 = chunk 0 896 + chunk 896 32 := chunk_split 896 32
    _ = 6852802907024357773 := by rw [prefix27, block28]
private theorem block29 : chunk 928 3=0 := by decide +kernel
private theorem prefix29 : chunk 0 931=6852802907024357773 := by
  calc
    chunk 0 931 = chunk 0 928 + chunk 928 3 := chunk_split 928 3
    _ = 6852802907024357773 := by rw [prefix28, block29]

private theorem bill : total row 2329 2333 = 6852802907024357773 := by
  calc
    _ = HelperWindowGrouping.sumCount (fun i => fastCost (i+1)) 931 :=
      congrArg (fun f => HelperWindowGrouping.sumCount f 931) (funext fun i => (fastCost_eq (i+1)).symm)
    _ = chunk 0 931 := chunk_total 931
    _ = _ := prefix29

private theorem first_room : due row 2329 6852802907024357773 < supply row 2329 := by
  unfold supply
  rw [← ZVol.volF_eq]
  decide +kernel

private theorem last_room : due row 2333 6852802907024357773 < supply row 2333 := by
  unfold supply
  rw [← ZVol.volF_eq]
  decide +kernel

theorem checked : Positive row 2329 2333 :=
by
  constructor
  · change due row 2329 (total row 2329 2333) < supply row 2329
    rw [bill]
    exact first_room
  · change due row 2333 (total row 2329 2333) < supply row 2333
    rw [bill]
    exact last_room

private theorem node_num :
    262144 * P1_7_1_2.sixPerNode 1112 869 = 6 * 701577873326080 := by decide +kernel

private theorem nodes : P1_7_1.nodeRows row.shape = row.bank.nodeRows := by
  have six := P1_7_1_2.six_nodeRows row.shape (by decide) (by decide)
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) (six.trans node_num)

private theorem pole_bool :
    Nat.ble (Nat.add (PoleAffine6970.chargePrefix 3963 870 3094)
      (ZPoleFast.tailSumF 3962 869 1738)) 6834052885123 = true := by decide +kernel

private theorem pole : P1_7_1.groupedPoleMoment row.shape.B row.shape.J ≤ row.bank.poleMoment :=
  ZPoleFast.certified_of_fast 3962 869 6834052885123 (by decide) pole_bool

theorem ranks : P3_7_1.BankOK row.bank := ⟨nodes,pole,by decide⟩

#print axioms checked
#print axioms ranks
end
end Checkpoint.NeckCubicPower

end Merged_CP_NeckCubicPowerData

-- merge9 module CP_NeckCubicPower
section Merged_CP_NeckCubicPower

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
namespace Checkpoint.NeckCubicPower
noncomputable section
open Finset Polynomial
open K1_14 (L Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Parent Surface SeedField)
open Research6966
open CubicPowerRules

/-- Sixty-four sheets owned by the cubic force too many powers in the
physical rows as soon as its total seed degree reaches 33. -/
theorem bound {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : K1.I→L)
    (lo : 2329≤h) (hi : h≤2333) {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G)
    (gp : G.primitive) (degree : G.graphDegree=3) (seed : 33≤K1_14_2_2_2_1.seedDegree N.poly)
    {S : Finset Surface} {H : Equation}
    (on : NativeWitnessBank.witnessed N (NearBook.owning N.poly S) H)
    (geo : ∀ q∈S,Parent q) (pass : ∀ q∈S,TerminalBanks.Pass crt word 179720 Research6969.SpreadCatalogue.shape q) :
    H.natDegree≤63 := by
  classical
  by_contra! high
  obtain ⟨ys,v,num,graph⟩ := OwnedSpread.samples N on geo high
  have slope := NativeGraphMarks.slope_degree N gp
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model crt (NativeWitnessBank.irreducible N gp) (by omega)
  have wt := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-h) (by omega)
  rw [HelperWeightCap.native_degree N gp,degree,slope] at wt
  have floor : 386213 ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by omega
  apply CubicPowerRules.excluded row (by omega) lo hi (by decide) (by decide) (by decide)
    (by decide) (by decide) ranks (by decide) (by decide) checked crt word
    (show TerminalBanks.inside row.shape Research6969.SpreadCatalogue.shape by unfold TerminalBanks.inside; decide)
    (fun q hq=>geo q (mem_filter.mp hq).1) (fun q hq=>pass q (mem_filter.mp hq).1) on.1 high gp
    degree N phys floor seed ys v num (by decide) graph

#print axioms bound
end
end Checkpoint.NeckCubicPower

end Merged_CP_NeckCubicPower

-- merge9 module CP_NeckQuadTariff
section Merged_CP_NeckQuadTariff

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

namespace Research6977.NeckMixedContact
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1 LineBlocks LineRank LineContact LineSource AlternativeSource
open CurvatureSquares (Ordinate zView ordEval)
open Research6975.HighPoleChart
open scoped Polynomial Classical
private abbrev φ := algebraMap K L
private abbrev τ (j : ℕ) := iterateFrobenius L p j
private abbrev graph := (K1_14.frobeniusGraph (F:=L) p).toRingHom

/-- A two-pole interpolation row with the prescribed local orders yields
an integral ordinate on every marked word. The bonus sites can be used
by any source that supplies the node divisibilities. -/
theorem ordinate_of_row {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (sub:T⊆Γ) (_hi:M.overhead≤2333) (J:Finset I) (baseOrder bonus capY widthT:ℕ)
    (source:∀ bs:(i:Fin 2)→WeightedPole L M.E.natDegree (weight i),
      ∃ src:Coeffs L capY widthT (fun j=>baseOrder*179720+bonus*J.card+2*M.E.natDegree*capY-(131071+M.overhead.toNat)*j.val),
        row src≠0 ∧
        (∀ z (hz:z∈T) i,(Polynomial.X-C (nodeL i))^((if i∈(F.mark z (sub hz)).bad.support then baseOrder else 0)+(if i∈J then bonus else 0)) ∣
          sample (φ (M.label z)) (liftPoly (F.scalar z)) (row src)) ∧
        (∀ i t S,(bs i).E∣sample t S (bs i).eqn.form → (bs i).E^capY∣sample t S (row src))) :
    ∃ P:Ordinate,P≠0 ∧ P.natDegree≤capY ∧ (zView P).natDegree≤widthT ∧
      ∀ z∈T,ordEval (φ (M.label z)) (liftPoly (F.scalar z)) P=0 := by
  let t (z:K):=φ (M.label z)
  let g (i:Fin 2) (f:K[X]):=(liftPoly f).map (τ i.val)
  let A₁ (i:Fin 2):=g i (M.factor*M.A₀)
  let B₁ (i:Fin 2):=g i (M.factor*M.A₁)
  let Q₁ (i:Fin 2):=g i M.Q
  let n (i:Fin 2):=(Polynomial.X:L[X])^(weight i)
  have ndeg (i:Fin 2):(n i).natDegree≤weight i := by simp [n]
  let eqn₁ (i:Fin 2):=RationalOrbitPrice.equation (A₁ i) (B₁ i) (Q₁ i) (n i) 1 (weight i) (ndeg i) (by simp)
  let bs (i:Fin 2):WeightedPole L M.E.natDegree (weight i):={
    E:=g i M.E
    monic:=(M.E_monic.map φ).map _
    degree:=by simp [g,liftPoly]
    eqn:=eqn₁ i
    regular:=by
      apply cancel_coeff _ _ 1 0
      have cop:IsCoprime (A₁ i) (g i M.E):=
        ((M.coprime_factor.symm.mul_left M.first_amplitude_unit).map (mapRingHom φ)).map (mapRingHom (τ i.val))
      change IsCoprime (((RationalOrbitPrice.form (A₁ i) (B₁ i) (Q₁ i) (n i) 1).coeff 1).coeff 0) _
      have eq:(n i).eval 0=0:=by fin_cases i <;> simp [n,weight]
      have eq₀:(n i).coeff 0=0:=(coeff_zero_eq_eval_zero _).trans eq
      simpa [RationalOrbitPrice.form,RationalOrbitPrice.coeff,eq₀] using cop }


  obtain ⟨src,live,nodes,poles⟩:=source bs
  let P:Ordinate:=(row src).map Bivariate.swap.toRingHom
  have pn:P≠0:=(Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr live
  have shape:=row_caps src
  have sd:(zView P).natDegree≤widthT := by
    change (Bivariate.swap (((row src).map Bivariate.swap.toRingHom).map Bivariate.swap.toRingHom)).natDegree≤_
    have eq:(Bivariate.swap (R:=L).toRingHom).comp Bivariate.swap.toRingHom=RingHom.id _ := by
      apply RingHom.ext;intro a;exact Bivariate.swap_swap_apply a
    rw [Polynomial.map_map,eq,Polynomial.map_id];exact shape.2
  have roots (z:K) (hz:z∈T):ordEval (t z) (liftPoly (F.scalar z)) P=0 := by
    rw [show P=(row src).map Bivariate.swap.toRingHom from rfl,AffineOrbitPrice.integral]
    let S:=liftPoly (F.scalar z)
    let Q:=sample (t z) S (row src)
    let U:=(F.mark z (sub hz)).bad.support
    let ord (i:I):=(if i∈U then baseOrder else 0)+(if i∈J then bonus else 0)
    let D (i:I):=Polynomial.X-C (nodeL i)
    have nodeDiv (i:I):(D i)^(ord i)∣Q:=nodes z hz i
    have poleDiv (i:Fin 2):(bs i).E^capY∣Q := by
      apply poles;change (g i M.E)∣sample (t z) S (RationalOrbitPrice.form ..)
      rw [RationalOrbitPrice.form_sample]
      have eq:(n i).eval (t z)=τ i.val (t z) := by fin_cases i <;> simp [n,weight,τ,frobenius_def]
      simpa only [eval_one,map_one,one_mul,eq] using OrbitBlocks.conjugate_residue M F i.val z (sub hz)
    let nod:=∏ i,(D i)^(ord i)
    let pol:=∏ i,(bs i).E^capY
    have dis:Pairwise (fun i j:Fin 2=>IsCoprime (bs i).E (bs j).E) := by
      have adj:IsCoprime (liftPoly M.E) ((liftPoly M.E).map (τ 1)) := by
        rw [τ,iterateFrobenius_one,←K1_14.twist_lift];exact M.adjacent_coprime.map (mapRingHom φ)
      intro i j ne;fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) | simpa [bs,g,τ] using adj | simpa [bs,g,τ] using adj.symm
    have nd:nod∣Q := Fintype.prod_dvd_of_coprime (fun i j ne=>
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ((φ.injective.comp node.injective).ne ne)).isUnit).pow) nodeDiv
    have pd:pol∣Q := Fintype.prod_dvd_of_coprime (fun _ _ ne=>(dis ne).pow) poleDiv
    have cp:IsCoprime pol nod := by
      apply IsCoprime.prod_left;intro i _
      apply IsCoprime.prod_right;intro j _
      exact ((irreducible_X_sub_C (nodeL j)).coprime_iff_not_dvd.mpr
        (fun div=>(OrbitBlocks.conjugate_regular M F i.val z (sub hz)).2 j (dvd_iff_isRoot.mp div))).symm.pow
    let W:=baseOrder*179720+bonus*J.card+2*M.E.natDegree*capY
    have degreeQ:Q.degree<W := sample_degree_clipped src (t z) S _ W (natDegree_map_le.trans
      (Research6975.PoleHeight.scalar_degree_at M F M.overhead.toNat (by omega) (sub hz))) (fun _=>rfl)
    have wsum:(∑ i,ord i)=baseOrder*U.card+bonus*J.card := by
      simp [ord,Finset.sum_add_distrib,Finset.sum_ite_mem,Nat.mul_comm]
    have hm:pol.Monic:=monic_prod_of_monic _ _ (fun i _=>(bs i).monic.pow _)
    have nm:nod.Monic:=monic_prod_of_monic _ _ (fun i _=>(monic_X_sub_C _).pow _)
    have dp:(pol*nod).natDegree=2*(capY*M.E.natDegree)+(baseOrder*U.card+bonus*J.card) := by
      rw [natDegree_mul hm.ne_zero nm.ne_zero]
      have pp:=natDegree_prod_of_monic univ (fun i=>(bs i).E^capY) (fun i _=>(bs i).monic.pow _)
      have nn:=natDegree_prod_of_monic univ (fun i=>(D i)^(ord i)) (fun i _=>(monic_X_sub_C _).pow _)
      dsimp only [pol,nod];rw [pp,nn];simpa [natDegree_pow,WeightedPole.degree,D] using congrArg (2*(capY*M.E.natDegree)+·) wsum
    by_contra ne
    change Q≠0 at ne
    rw [degree_eq_natDegree ne] at degreeQ
    have upper:Q.natDegree<W:=by exact_mod_cast degreeQ
    have lower:=natDegree_le_of_dvd (cp.mul_dvd pd nd) ne
    rw [dp] at lower
    have ah:179720≤U.card:=(F.mark z (sub hz)).bad.agreement
    apply (Nat.not_lt_of_ge lower)
    exact upper.trans_le (by dsimp only [W]; nlinarith only [Nat.mul_le_mul_left baseOrder ah])
  exact ⟨P,pn,natDegree_map_le.trans shape.1,sd,roots⟩

/-- The two kinds of local information can come from any native law. -/
theorem of_local_nodes {extraY : ℕ} (cfg : MixedContactSource.Shape extraY) (minJ:3≤cfg.J) (maxJ:cfg.J<48) {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (sub:T⊆Γ) (_lo:2329≤M.overhead) (hi:M.overhead≤2333)
    (J : Finset I)
    (G : J → Equation L cfg.axis extraY)
    (cancel : ∀ i P, phys (Polynomial.X-C (nodeL i.val)) ∣ (G i).form*P → phys (Polynomial.X-C (nodeL i.val)) ∣ P)
    (miss : ∀ i z, z∈T → (F.scalar z).eval (node i.val) ≠ M.word i.val →
      Polynomial.X-C (nodeL i.val) ∣ sample (φ (M.label z)) (liftPoly (F.scalar z)) (G i).form)
    (active : Finset (univ\J : Finset I)) (dir : active → ContactBasis.Direction L cfg.toShape)
    (budget : Module.finrank L (MixedContactSource.Outputs cfg L J (univ\J : Finset I) M.E.natDegree) <
      Module.finrank L (MixedContactSource.Inputs cfg L J (univ\J : Finset I) active J.card M.overhead.toNat M.E.natDegree))
    (observed : ∀ i z, z∈T → (F.scalar z).eval (node i.val.val)=M.word i.val.val →
      ((dir i).poly.map (evalRingHom (φ (M.label z)))).eval ((liftPoly (F.scalar z)).derivative.eval (nodeL i.val.val))=0) :
    T.card≤(Checkpoint.DirectionalPrice.rate cfg.J + (2*cfg.J-1))*cfg.U+(cfg.J-1)*cfg.J := by
  classical
  let O:=univ\J
  let t (z:K):=φ (M.label z)
  have inject:Function.Injective t:=fun _ _ eq=>sub_left_inj.mp (φ.injective eq)
  obtain ⟨P,pn,py,sd,roots⟩:=ordinate_of_row M F T sub hi J cfg.toShape.order cfg.extra cfg.J cfg.U (by
    intro bs
    obtain ⟨src,live,yes,no,rest,poles⟩:=MixedContactSource.exists_row cfg J.card M.overhead.toNat M.E.natDegree active budget (fun i:J=>nodeL i.val) (fun i:J=>φ (M.word i.val))
      (fun i:O=>nodeL i.val) (fun i:O=>φ (M.word i.val)) G cancel dir bs
    refine ⟨src,live,?_,poles⟩
    intro z hz i
    let S:=liftPoly (F.scalar z)
    let Q:=sample (t z) S (row src)
    let U:=(F.mark z (sub hz)).bad.support
    let ord (i:I):=(if i∈U then cfg.toShape.order else 0)+(if i∈J then cfg.extra else 0)
    let D (i:I):=Polynomial.X-C (nodeL i)
    have zval (i:I) (hit:(F.scalar z).eval (node i)=M.word i):S.eval (nodeL i)=φ (M.word i) :=
      (Polynomial.eval_map_apply φ _).trans (congrArg φ hit)
    change (D i)^(ord i)∣Q
    have nodeDiv (i:I):(D i)^(ord i)∣Q := by
      by_cases j:i∈J
      · by_cases h:i∈U
        · simp only [ord,ite_eq_left h,ite_eq_left j];exact yes ⟨i,j⟩ _ _ (zval i ((F.mark z (sub hz)).scalar_hits i h))
        · simp only [ord,ite_eq_right h,ite_eq_left j,Nat.zero_add]
          by_cases extra:(F.scalar z).eval (node i)=M.word i
          · exact (pow_dvd_pow (D i) (Nat.le_add_left cfg.extra cfg.toShape.order)).trans (yes ⟨i,j⟩ _ _ (zval i extra))
          · exact no ⟨i,j⟩ _ _ (miss ⟨i,j⟩ z hz extra)
      · by_cases h:i∈U
        · simp only [ord,ite_eq_left h,ite_eq_right j,Nat.add_zero]
          let i₀ : O := ⟨i,mem_sdiff.mpr ⟨mem_univ _,j⟩⟩
          have value := (F.mark z (sub hz)).scalar_hits i h
          exact rest i₀ _ _ (zval i value) (fun hi=>observed ⟨i₀,hi⟩ z hz value)
        · simp [ord,h,j]
    exact nodeDiv i)
  have words : RetainedShortening.Word 179720 133503 M.word F.scalar T :=
    ⟨F.distinct.mono sub,fun z hz=>Research6975.PoleHeight.scalar_degree_at M F 2432 (by omega) (sub hz),fun z hz=>by
      let m:=F.mark z (sub hz);exact ⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩⟩
  have bill := LineTariff.priceOfMarked t inject P pn cfg.J minJ
    (maxJ.trans (by decide)) py roots (by
      intro U hU Q irr degree marks
      let W : RetainedShortening.Word 179720 133503 M.word F.scalar U :=
        ⟨words.distinct.mono hU,fun z hz=>words.degree z (hU hz),fun z hz=>words.hits z (hU hz)⟩
      exact Checkpoint.EarlyJoinMarked.factor W t inject irr cfg.J minJ
        (maxJ.trans (by decide)) degree marks)
  exact bill.trans (Nat.add_le_add (Nat.mul_le_mul_left _ sd) (Nat.mul_le_mul_left _ py))


end
end Research6977.NeckMixedContact

end Merged_CP_NeckQuadTariff

-- merge9 module CP_NeckQuadratic
section Merged_CP_NeckQuadratic

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000

namespace Checkpoint.NeckQuadratic
noncomputable section

open Finset Polynomial
open K1 (K I p node)
open K1_14 (Jet L jetAt liftPoly)
open K1_14_1 (nodeL CRTLift PoleData evaluated MarkResidues)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Research6975.HighPoleChart
open Research6977
open Research6977.SingularRay (Usable term)
open Research6977.AlternativeSource (NodeAux order weight)
open Research6977.LineRank (Box Layers)
open Research6977.LineSource (Coeffs dimLT)
open scoped Polynomial Classical

private def seedBound (wide : Bool) : ℕ := if wide then 147 else 80
private def parameterBound (wide : Bool) : ℕ := if wide then 1460000000000 else 730000000000
private def wordBound (wide : Bool) : ℕ := 866*parameterBound wide+90
private abbrev cfg (wide : Bool) : MixedContactSource.Shape :=
  ⟨⟨2,3,10,parameterBound wide,seedBound wide*(p+1),by decide,by cases wide <;> decide⟩,
    2,by cases wide <;> decide,by cases wide <;> decide,by cases wide <;> decide⟩

private abbrev narrowRow : MixedContactSource.Shape :=
  ⟨⟨2,3,10,730000000000,80*(p+1),by decide,by decide⟩,2,by decide,by decide,by decide⟩
private abbrev wideRow : MixedContactSource.Shape :=
  ⟨⟨2,3,10,1460000000000,147*(p+1),by decide,by decide⟩,2,by decide,by decide,by decide⟩

private theorem budget (wide : Bool) {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ] (r h e : ℕ)
    (active : Finset κ) (size : Fintype.card ι = r) (other : Fintype.card κ + r = 262144)
    (num : Fintype.card κ ≤ active.card) (lo : 2329 ≤ h) (en : h ≤ e) :
    Module.finrank k (MixedContactSource.Outputs (cfg wide) k ι κ e) <
      Module.finrank k (MixedContactSource.Inputs (cfg wide) k ι κ active r h e) := by
  have pos := card_le_univ active
  cases wide
  case' false =>
    change Module.finrank k (MixedContactSource.Outputs narrowRow k ι κ e) <
      Module.finrank k (MixedContactSource.Inputs narrowRow k ι κ active r h e)
  case' true =>
    change Module.finrank k (MixedContactSource.Outputs wideRow k ι κ e) <
      Module.finrank k (MixedContactSource.Inputs wideRow k ι κ active r h e)
  all_goals simp only [MixedContactSource.Outputs,MixedContactSource.Inputs,MixedContactSource.Source,MixedContactSource.Read,
    NodeAux,Layers,Box,Coeffs,ContactBasis.Witness,
    Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,dimLT,sum_const,card_univ,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul,mul_one,size]
  all_goals simp only [MixedContactSource.Shape.axis,MixedContactSource.width,order,narrowRow,wideRow,ContactBasis.Shape.order,ContactBasis.Shape.top,
    Nat.reduceAdd,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_unique,Finset.sum_singleton]
  all_goals simp only [show (default:Fin 1)=0 from rfl,show weight 0=1 from rfl,show weight (Fin.succ (0:Fin 1))=2130706433 from rfl,
    show p=2130706433 from rfl,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.mul_one,Nat.mul_assoc,Nat.cast_id,Nat.cast_ofNat,Nat.mul_zero,Nat.zero_mul,Nat.sub_zero]
  all_goals simp only [Fin.val_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.mul_zero,Nat.zero_mul,Nat.sub_zero] at *
  all_goals omega

private theorem price_law (wide : Bool) {top : ℕ} {u : P1.Words} {del : Finset I} {Γ : Finset K}
    (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (T : Finset K) (sub : T⊆Γ)
    (lo : 2329≤M.overhead) (hi : M.overhead≤2333) (A B : Law L)
    (sa : seedCap A (seedBound wide)) (sb : seedCap B (seedBound wide)) (ya : A.natDegree≤1) (yb : B.natDegree≤2)
    (primitive : ∀ x : L, atCentre x A≠0 ∨ atCentre x B≠0)
    (law : ∀ z∈T, jetAt (Research6975.HighCommonFactor.native A B) (M.label z) (F.scalar z)=0) :
    T.card≤wordBound wide := by
  let φ := algebraMap K L
  let J := univ.filter fun i : I => ¬Usable A B (nodeL i) (φ (M.word i))
  let O := univ\J
  let active : Finset O := univ
  have rad (i : J) : ¬Usable A B (nodeL i.val) (φ (M.word i.val)) :=
    (mem_filter.mp i.property).2
  have regular (i : active) : Usable A B (nodeL i.val.val) (φ (M.word i.val.val)) := by
    by_contra no
    exact (mem_sdiff.mp i.val.property).2 (mem_filter.mpr ⟨mem_univ _,no⟩)
  have atDeep (i : J) := DeepFiber.alternative_with (seedBound wide) (by cases wide <;> decide) M F T A B i.val 1 ya yb sb
    (primitive _) (RadialTemplate.first (rad i)) (rad i) law
  choose G cancel miss using atDeep
  have atRegular (i : active) := regular i
  choose D atNode using fun i : active => MixedContact.direction_at (cfg wide).toShape (seedBound wide)
    (by cases wide <;> decide) (by cases wide <;> decide) A B (nodeL i.val.val) (φ (M.word i.val.val)) sa sb
    (atRegular i).choose (atRegular i).choose_spec.1 (atRegular i).choose_spec.2
    ((SingularRay.bounds A B _ _ (atRegular i).choose (seedBound wide) 2 sa sb (by omega) yb).1)
  have total : Fintype.card O + J.card = 262144 := by
    simp only [O,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact Nat.sub_add_cancel (show J.card ≤ 262144 by simpa using card_le_univ J)
  have enough := budget wide (k:=L) (ι:=J) J.card M.overhead.toNat M.E.natDegree active
    (Fintype.card_coe J) total (by simp [active]) (by omega)
    (by unfold P1.ModelAt.overhead; omega)
  have paid := NeckMixedContact.of_local_nodes (cfg wide) (by cases wide <;> decide) (by cases wide <;> decide) M F T sub lo hi J G
    cancel miss active D enough (fun i z hz hit => atNode i (M.label z) (liftPoly (F.scalar z))
      ((Polynomial.eval_map_apply φ _).trans (congrArg φ hit))
      ((Research6975.HighCommonFactor.native_law ..).mp (law z hz)))
  exact paid.trans (by cases wide <;> decide +kernel)

/-- Count the actual roots of the chosen linear-slope quadratic on the
69.71 marked family, using a degree-ten integral ordinate. -/
theorem price {top : ℕ} {u : P1.Words} {del : Finset I} {Γ : Finset K}
    (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (T : Finset K) (sub : T⊆Γ)
    (lo : 2329≤M.overhead) (hi : M.overhead≤2333) (G : Jet)
    (slope : G.natDegree=1) (quadratic : jetDegree G≤2) (seed : seedDegree G≤80)
    (roots : ∀ z∈T, jetAt G (M.label z) (F.scalar z)=0) : T.card≤632180000000090 := by
  obtain ⟨A,B,sa,sb,ya,yb,primitive,transfer⟩ :=
    ClearedContact.representation G slope 2 80 quadratic seed
  exact price_law false M F T sub lo hi A B sa sb ya yb primitive
    (fun z hz => transfer _ _ (roots z hz))

/-- Affordable graph specialization through the integer immediately before
the wide-seed terminal witness takes over. -/
theorem graph_price {top : ℕ} {u : P1.Words} {del : Finset I} {Γ : Finset K}
    (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (T : Finset K) (sub : T⊆Γ)
    (lo : 2329≤M.overhead) (hi : M.overhead≤2333) (G : Jet)
    (slope : G.natDegree=1) (quadratic : jetDegree G≤2) (seed : seedDegree G≤147)
    (roots : ∀ z∈T, jetAt G (M.label z) (F.scalar z)=0) : T.card≤1264360000000090 := by
  obtain ⟨A,B,sa,sb,ya,yb,prim,transfer⟩ := ClearedContact.representation G slope 2 147 quadratic seed
  exact price_law true M F T sub lo hi A B sa sb ya yb prim (fun z hz=>transfer _ _ (roots z hz))

#print axioms price
#print axioms graph_price

end
end Checkpoint.NeckQuadratic

end Merged_CP_NeckQuadratic
