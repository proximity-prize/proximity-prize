import ProximityPrize.SubmissionLower.TierMeter7117
set_option linter.all false
set_option maxRecDepth 36000
set_option maxHeartbeats 48000000
namespace Iris71.Certificate.Corridor.Settlement
def cornerCost (i : Bin) : ℕ :=
  if i.lo = 0 ∧ i.gap = 5780203 ∧ i.stop = 4918000 ∧ i.hi = 2200 then 2560922753834611467 else
  if i.lo = 2200 ∧ i.gap = 5870454 ∧ i.stop = 4918000 ∧ i.hi = 3800 then 2558554036747764020 else
  if i.lo = 3800 ∧ i.gap = 5982288 ∧ i.stop = 4918000 ∧ i.hi = 4600 then 2556582881243187986 else
  if i.lo = 4600 ∧ i.gap = 6074648 ∧ i.stop = 4918000 ∧ i.hi = 5050 then 2555429923586658919 else
  if i.lo = 5050 ∧ i.gap = 6127355 ∧ i.stop = 4918000 ∧ i.hi = 5350 then 2554536698277519035 else
  if i.lo = 5350 ∧ i.gap = 6170026 ∧ i.stop = 4918000 ∧ i.hi = 5600 then 2553734611548909494 else
  if i.lo = 5600 ∧ i.gap = 6208540 ∧ i.stop = 4918000 ∧ i.hi = 5800 then 2553040882586615920 else
  if i.lo = 5800 ∧ i.gap = 6242056 ∧ i.stop = 4918000 ∧ i.hi = 5960 then 2552429749230330782 else
  if i.lo = 5960 ∧ i.gap = 6271933 ∧ i.stop = 4918000 ∧ i.hi = 6120 then 2551767969199973895 else
  if i.lo = 6120 ∧ i.gap = 6304400 ∧ i.stop = 4940000 ∧ i.hi = 6220 then 2551374817785690059 else
  if i.lo = 6220 ∧ i.gap = 6324821 ∧ i.stop = 4940000 ∧ i.hi = 6320 then 2550908626431012571 else
  if i.lo = 6320 ∧ i.gap = 6347758 ∧ i.stop = 4940000 ∧ i.hi = 6430 then 2550356233826636287 else
  if i.lo = 6430 ∧ i.gap = 6374961 ∧ i.stop = 4940000 ∧ i.hi = 6540 then 2549752883294660968 else
  if i.lo = 6540 ∧ i.gap = 6404672 ∧ i.stop = 4940000 ∧ i.hi = 6660 then 2549043507152256573 else
  if i.lo = 6660 ∧ i.gap = 6439364 ∧ i.stop = 4940000 ∧ i.hi = 6780 then 2548237814855351456 else
  if i.lo = 6780 ∧ i.gap = 6478657 ∧ i.stop = 4940000 ∧ i.hi = 6915 then 2547226114092314932 else
  if i.lo = 6915 ∧ i.gap = 6527363 ∧ i.stop = 4940000 ∧ i.hi = 8640 then 2545640859983422013 else
  if i.lo = 0 ∧ i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.hi = 2200 then 2553499985196656836 else
  if i.lo = 2200 ∧ i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.hi = 3800 then 2552029604573915578 else
  if i.lo = 3800 ∧ i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.hi = 4600 then 2543120166683901142 else
  if i.lo = 4600 ∧ i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.hi = 5050 then 2549004251343327549 else
  if i.lo = 4600 ∧ i.gap = 7047516 ∧ i.stop = 4940000 ∧ i.hi = 5050 then 2516444561775715537 else
  if i.lo = 5050 ∧ i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.hi = 5350 then 2550605173345634983 else
  if i.lo = 5050 ∧ i.gap = 6787516 ∧ i.stop = 5025000 ∧ i.hi = 5350 then 2548927188573703592 else
  if i.lo = 5050 ∧ i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.hi = 5600 then 2542535842317789665 else
  if i.lo = 5050 ∧ i.gap = 7227516 ∧ i.stop = 5050000 ∧ i.hi = 5600 then 2537498852861242207 else
  if i.lo = 5050 ∧ i.gap = 7507516 ∧ i.stop = 5050000 ∧ i.hi = 5960 then 2527852946590033195 else
  if i.lo = 5050 ∧ i.gap = 7787516 ∧ i.stop = 4940000 ∧ i.hi = 6120 then 2515461244734257320 else
  if i.lo = 5350 ∧ i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.hi = 5600 then 2550375426373331662 else
  if i.lo = 5350 ∧ i.gap = 6787516 ∧ i.stop = 5035000 ∧ i.hi = 5600 then 2548720893589614577 else
  if i.lo = 5600 ∧ i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.hi = 5800 then 2550191628795489004 else
  if i.lo = 5600 ∧ i.gap = 6787516 ∧ i.stop = 5041000 ∧ i.hi = 5800 then 2548551175657319498 else
  if i.lo = 5600 ∧ i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.hi = 5800 then 2542352044739947008 else
  if i.lo = 5600 ∧ i.gap = 7227516 ∧ i.stop = 5050000 ∧ i.hi = 6120 then 2537020979158851298 else
  if i.lo = 5800 ∧ i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.hi = 5960 then 2550044590733214878 else
  if i.lo = 5800 ∧ i.gap = 6787516 ∧ i.stop = 5046000 ∧ i.hi = 5960 then 2548415875479466760 else
  if i.lo = 5800 ∧ i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.hi = 5960 then 2542205006677672882 else
  if i.lo = 5960 ∧ i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.hi = 6120 then 2549897552670940753 else
  if i.lo = 5960 ∧ i.gap = 6787516 ∧ i.stop = 5050000 ∧ i.hi = 6120 then 2548278230898748505 else
  if i.lo = 5960 ∧ i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.hi = 6120 then 2542057968615398756 else
  if i.lo = 5960 ∧ i.gap = 7507516 ∧ i.stop = 5050000 ∧ i.hi = 6320 then 2527522110949916412 else
  if i.lo = 6120 ∧ i.gap = 6787516 ∧ i.stop = 5050000 ∧ i.hi = 6220 then 2548186332109827177 else
  if i.lo = 6120 ∧ i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.hi = 6320 then 2541874171037556099 else
  if i.lo = 6120 ∧ i.gap = 7227516 ∧ i.stop = 5050000 ∧ i.hi = 6320 then 2536837181581008641 else
  if i.lo = 6120 ∧ i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.hi = 6430 then 2549612666425284634 else
  if i.lo = 6120 ∧ i.gap = 7787516 ∧ i.stop = 4940000 ∧ i.hi = 6430 then 2515176358488601202 else
  if i.lo = 6220 ∧ i.gap = 6787516 ∧ i.stop = 5050000 ∧ i.hi = 6320 then 2548094433320905848 else
  if i.lo = 6320 ∧ i.gap = 6787516 ∧ i.stop = 5050000 ∧ i.hi = 6430 then 2547993344653092387 else
  if i.lo = 6320 ∧ i.gap = 7227516 ∧ i.stop = 5050000 ∧ i.hi = 6540 then 2536635004245381718 else
  if i.lo = 6320 ∧ i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.hi = 6660 then 2541561715155223581 else
  if i.lo = 6320 ∧ i.gap = 7507516 ∧ i.stop = 5050000 ∧ i.hi = 6660 then 2527209655067583894 else
  if i.lo = 6430 ∧ i.gap = 6787516 ∧ i.stop = 5050000 ∧ i.hi = 6540 then 2547892255985278925 else
  if i.lo = 6430 ∧ i.gap = 7787516 ∧ i.stop = 4940000 ∧ i.hi = 6780 then 2514854712727376551 else
  if i.lo = 6430 ∧ i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.hi = 6915 then 2549166957299016190 else
  if i.lo = 6540 ∧ i.gap = 6787516 ∧ i.stop = 5050000 ∧ i.hi = 6660 then 2547781977438573331 else
  if i.lo = 6540 ∧ i.gap = 7227516 ∧ i.stop = 5050000 ∧ i.hi = 6660 then 2536524725698676123 else
  if i.lo = 6660 ∧ i.gap = 7227516 ∧ i.stop = 5050000 ∧ i.hi = 6780 then 2536414447151970529 else
  if i.lo = 6660 ∧ i.gap = 6787516 ∧ i.stop = 5050000 ∧ i.hi = 6915 then 2547547635526823943 else
  if i.lo = 6660 ∧ i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.hi = 6915 then 2541327373243474193 else
  if i.lo = 6660 ∧ i.gap = 7507516 ∧ i.stop = 5050000 ∧ i.hi = 6915 then 2526975313155834506 else
  if i.lo = 6780 ∧ i.gap = 7227516 ∧ i.stop = 5050000 ∧ i.hi = 6915 then 2536290383786926735 else
  if i.lo = 6780 ∧ i.gap = 7787516 ∧ i.stop = 4940000 ∧ i.hi = 6915 then 2514730649362332758 else
  if i.lo = 6915 ∧ i.gap = 7227516 ∧ i.stop = 5050000 ∧ i.hi = 7050 then 2536166320421882941 else
  if i.lo = 6915 ∧ i.gap = 7507516 ∧ i.stop = 5050000 ∧ i.hi = 7050 then 2526851249790790713 else
  if i.lo = 6915 ∧ i.gap = 7787516 ∧ i.stop = 4940000 ∧ i.hi = 7050 then 2514606585997288964 else
  if i.lo = 6915 ∧ i.gap = 6787516 ∧ i.stop = 5050000 ∧ i.hi = 7220 then 2547267344220613890 else
  if i.lo = 6915 ∧ i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.hi = 7220 then 2541047081937264141 else
  if i.lo = 6915 ∧ i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.hi = 7731 then 2548417063181418148 else
  if i.lo = 7050 ∧ i.gap = 7227516 ∧ i.stop = 5050000 ∧ i.hi = 7220 then 2536010092480716683 else
  if i.lo = 7050 ∧ i.gap = 7507516 ∧ i.stop = 5050000 ∧ i.hi = 7220 then 2526695021849624454 else
  if i.lo = 7050 ∧ i.gap = 7787516 ∧ i.stop = 4940000 ∧ i.hi = 7220 then 2514450358056122705 else
  if i.lo = 7220 ∧ i.gap = 7227516 ∧ i.stop = 5050000 ∧ i.hi = 7480 then 2535771155629521228 else
  if i.lo = 7220 ∧ i.gap = 7507516 ∧ i.stop = 5050000 ∧ i.hi = 7480 then 2526456084998428999 else
  if i.lo = 7220 ∧ i.gap = 7787516 ∧ i.stop = 4940000 ∧ i.hi = 7656 then 2514049679336425712 else
  if i.lo = 7220 ∧ i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.hi = 7707 then 2540599534835217270 else
  if i.lo = 7220 ∧ i.gap = 6787516 ∧ i.stop = 5050000 ∧ i.hi = 7800 then 2546734331244870184 else
  if i.lo = 7480 ∧ i.gap = 7507516 ∧ i.stop = 5050000 ∧ i.hi = 7709 then 2526245636771799157 else
  if i.lo = 7480 ∧ i.gap = 7227516 ∧ i.stop = 5050000 ∧ i.hi = 7733 then 2535538651693550267 else
  0
theorem cornerSafe (tight : Bool) :
    (cornerPaths tight).all (auditFor tight 11130545 14977 cornerCost) = true := by
  cases tight <;> decide +kernel

theorem tierSafe {i j : Bin} {tight : Bool}
    (tr : ∃ l ∈ cornerPaths tight, i ∈ l ∧ j ∈ l)
    (adj : i = j ∨ i.hi = j.lo) :
    (mkFrame 11130545 14977 i j).safeFor tight (cornerCost i) := by
  obtain ⟨l,hl,hi,hj⟩ := tr
  exact auditFor.safe (List.all_eq_true.mp (cornerSafe tight) l hl) hi hj adj
end Iris71.Certificate.Corridor.Settlement
namespace Iris71.Certificate.Corridor.Section
theorem corner_screen : checkList (cb0::cornerLane) 11130545 14977 = true := by decide +kernel
end Iris71.Certificate.Corridor.Section
