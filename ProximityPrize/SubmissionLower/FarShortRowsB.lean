import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2

set_option Elab.async false
set_option maxRecDepth 18000

namespace KShort
open Lower6960
open P1_7_1_3 (blockEstimate block_append momentEstimate)

namespace Row2
def bank (w : ℕ) : P1_7.Bank := ⟨⟨919,1284,265,w⟩,22622253875200,72210151616⟩
private theorem b0 : blockEstimate 1284 265 265 193 = 1387226100 := by decide +kernel
private theorem b1 : blockEstimate 1284 265 458 194 = 8013512485 := by decide +kernel
private theorem b2 : blockEstimate 1284 265 265 387 = 9400738585 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1284 265 652 193 = 14294937755 := by decide +kernel
private theorem b4 : blockEstimate 1284 265 845 194 = 16923596305 := by decide +kernel
private theorem b5 : blockEstimate 1284 265 652 387 = 31218534060 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1284 265 265 774 = 40619272645 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1284 265 1039 193 = 15536675630 := by decide +kernel
private theorem b8 : blockEstimate 1284 265 1232 194 = 10662040423 := by decide +kernel
private theorem b9 : blockEstimate 1284 265 1039 387 = 26198716053 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1284 265 1426 194 = 4648894707 := by decide +kernel
private theorem b11 : blockEstimate 1284 265 1620 194 = 743268211 := by decide +kernel
private theorem b12 : blockEstimate 1284 265 1426 388 = 5392162918 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1284 265 1039 775 = 31590878971 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1284 265 265 1549 = 72210151616 := block_append b6 b13 rfl rfl rfl
private theorem receipt : momentEstimate 1284 265 = 72210151616 := b14
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=919) (B:=1284) (J:=265) (N:=22622253875200) (M:=72210151616)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row2

namespace Row4
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1012,1414,292,w⟩,30208354680832,106185699747⟩
private theorem b0 : blockEstimate 1414 292 292 213 = 2049860525 := by decide +kernel
private theorem b1 : blockEstimate 1414 292 505 213 = 11751931724 := by decide +kernel
private theorem b2 : blockEstimate 1414 292 292 426 = 13801792249 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1414 292 718 213 = 21066365980 := by decide +kernel
private theorem b4 : blockEstimate 1414 292 931 214 = 24931443836 := by decide +kernel
private theorem b5 : blockEstimate 1414 292 718 427 = 45997809816 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1414 292 292 853 = 59799602065 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1414 292 1145 213 = 22878473704 := by decide +kernel
private theorem b8 : blockEstimate 1414 292 1358 213 = 15600476719 := by decide +kernel
private theorem b9 : blockEstimate 1414 292 1145 426 = 38478950423 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1414 292 1571 213 = 6811029348 := by decide +kernel
private theorem b11 : blockEstimate 1414 292 1784 214 = 1096117911 := by decide +kernel
private theorem b12 : blockEstimate 1414 292 1571 427 = 7907147259 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1414 292 1145 853 = 46386097682 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1414 292 292 1706 = 106185699747 := block_append b6 b13 rfl rfl rfl
private theorem receipt : momentEstimate 1414 292 = 106185699747 := b14
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1012) (B:=1414) (J:=292) (N:=30208354680832) (M:=106185699747)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row4

namespace Row6
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1472,2057,425,w⟩,92868353196032,474846141224⟩
private theorem b0 : blockEstimate 2057 425 425 155 = 1228406465 := by decide +kernel
private theorem b1 : blockEstimate 2057 425 580 155 = 7922155865 := by decide +kernel
private theorem b2 : blockEstimate 2057 425 425 310 = 9150562330 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 2057 425 735 155 = 19655844865 := by decide +kernel
private theorem b4 : blockEstimate 2057 425 890 155 = 32929524165 := by decide +kernel
private theorem b5 : blockEstimate 2057 425 735 310 = 52585369030 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 2057 425 425 620 = 61735931360 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 2057 425 1045 155 = 43466096340 := by decide +kernel
private theorem b8 : blockEstimate 2057 425 1200 155 = 50829927015 := by decide +kernel
private theorem b9 : blockEstimate 2057 425 1045 310 = 94296023355 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 2057 425 1355 155 = 55021016190 := by decide +kernel
private theorem b11 : blockEstimate 2057 425 1510 156 = 56397325062 := by decide +kernel
private theorem b12 : blockEstimate 2057 425 1355 311 = 111418341252 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 2057 425 1045 621 = 205714364607 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 2057 425 425 1241 = 267450295967 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 2057 425 1666 155 = 53860770045 := by decide +kernel
private theorem b16 : blockEstimate 2057 425 1821 155 = 48513165420 := by decide +kernel
private theorem b17 : blockEstimate 2057 425 1666 310 = 102373935465 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 2057 425 1976 155 = 40037230856 := by decide +kernel
private theorem b19 : blockEstimate 2057 425 2131 155 = 29721330877 := by decide +kernel
private theorem b20 : blockEstimate 2057 425 1976 310 = 69758561733 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 2057 425 1666 620 = 172132497198 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 2057 425 2286 155 = 19608813043 := by decide +kernel
private theorem b23 : blockEstimate 2057 425 2441 155 = 10792438244 := by decide +kernel
private theorem b24 : blockEstimate 2057 425 2286 310 = 30401251287 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 2057 425 2596 155 = 4216011072 := by decide +kernel
private theorem b26 : blockEstimate 2057 425 2751 156 = 646085700 := by decide +kernel
private theorem b27 : blockEstimate 2057 425 2596 311 = 4862096772 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 2057 425 2286 621 = 35263348059 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 2057 425 1666 1241 = 207395845257 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 2057 425 425 2482 = 474846141224 := block_append b14 b29 rfl rfl rfl
private theorem receipt : momentEstimate 2057 425 = 474846141224 := b30
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1472) (B:=2057) (J:=425) (N:=92868353196032) (M:=474846141224)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row6

namespace Row7
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1945,2718,562,w⟩,214195331399680,1446878611304⟩
private theorem b0 : blockEstimate 2718 562 562 205 = 3737038275 := by decide +kernel
private theorem b1 : blockEstimate 2718 562 767 205 = 24163583700 := by decide +kernel
private theorem b2 : blockEstimate 2718 562 562 410 = 27900621975 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 2718 562 972 205 = 59993159508 := by decide +kernel
private theorem b4 : blockEstimate 2718 562 1177 205 = 100518963025 := by decide +kernel
private theorem b5 : blockEstimate 2718 562 972 410 = 160512122533 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 2718 562 562 820 = 188412744508 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 2718 562 1382 205 = 132673004950 := by decide +kernel
private theorem b8 : blockEstimate 2718 562 1587 205 = 155126416125 := by decide +kernel
private theorem b9 : blockEstimate 2718 562 1382 410 = 287799421075 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 2718 562 1792 205 = 167879196550 := by decide +kernel
private theorem b11 : blockEstimate 2718 562 1997 205 = 170931346225 := by decide +kernel
private theorem b12 : blockEstimate 2718 562 1792 410 = 338810542775 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 2718 562 1382 820 = 626609963850 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 2718 562 562 1640 = 815022708358 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 2718 562 2202 205 = 164282865150 := by decide +kernel
private theorem b16 : blockEstimate 2718 562 2407 205 = 147933753325 := by decide +kernel
private theorem b17 : blockEstimate 2718 562 2202 410 = 312216618475 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 2718 562 2612 205 = 122023872342 := by decide +kernel
private theorem b19 : blockEstimate 2718 562 2817 205 = 90519740302 := by decide +kernel
private theorem b20 : blockEstimate 2718 562 2612 410 = 212543612644 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 2718 562 2202 820 = 524760231119 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 2718 562 3022 205 = 59656076811 := by decide +kernel
private theorem b23 : blockEstimate 2718 562 3227 205 = 32769257224 := by decide +kernel
private theorem b24 : blockEstimate 2718 562 3022 410 = 92425334035 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 2718 562 3432 205 = 12745965810 := by decide +kernel
private theorem b26 : blockEstimate 2718 562 3637 205 = 1924371982 := by decide +kernel
private theorem b27 : blockEstimate 2718 562 3432 410 = 14670337792 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 2718 562 3022 820 = 107095671827 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 2718 562 2202 1640 = 631855902946 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 2718 562 562 3280 = 1446878611304 := block_append b14 b29 rfl rfl rfl
private theorem receipt : momentEstimate 2718 562 = 1446878611304 := b30
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1945) (B:=2718) (J:=562) (N:=214195331399680) (M:=1446878611304)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row7

namespace Row8
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1370,1915,395,w⟩,74808329502720,356333429758⟩
private theorem b0 : blockEstimate 1915 395 395 144 = 918481620 := by decide +kernel
private theorem b1 : blockEstimate 1915 395 539 144 = 5919408660 := by decide +kernel
private theorem b2 : blockEstimate 1915 395 395 288 = 6837890280 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1915 395 683 144 = 14686505613 := by decide +kernel
private theorem b4 : blockEstimate 1915 395 827 145 = 24812933310 := by decide +kernel
private theorem b5 : blockEstimate 1915 395 683 289 = 39499438923 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1915 395 395 577 = 46337329203 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1915 395 972 144 = 32545312272 := by decide +kernel
private theorem b8 : blockEstimate 1915 395 1116 145 = 38329055820 := by decide +kernel
private theorem b9 : blockEstimate 1915 395 972 289 = 70874368092 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1915 395 1261 144 = 41205518640 := by decide +kernel
private theorem b11 : blockEstimate 1915 395 1405 145 = 42253626690 := by decide +kernel
private theorem b12 : blockEstimate 1915 395 1261 289 = 83459145330 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1915 395 972 578 = 154333513422 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1915 395 395 1155 = 200670842625 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 1915 395 1550 144 = 40340322000 := by decide +kernel
private theorem b16 : blockEstimate 1915 395 1694 144 = 36353660112 := by decide +kernel
private theorem b17 : blockEstimate 1915 395 1550 288 = 76693982112 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 1915 395 1838 144 = 30032828914 := by decide +kernel
private theorem b19 : blockEstimate 1915 395 1982 145 = 22450193649 := by decide +kernel
private theorem b20 : blockEstimate 1915 395 1838 289 = 52483022563 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 1915 395 1550 577 = 129177004675 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 1915 395 2127 144 = 14704676471 := by decide +kernel
private theorem b23 : blockEstimate 1915 395 2271 145 = 8144124900 := by decide +kernel
private theorem b24 : blockEstimate 1915 395 2127 289 = 22848801371 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 1915 395 2416 144 = 3152689626 := by decide +kernel
private theorem b26 : blockEstimate 1915 395 2560 145 = 484091461 := by decide +kernel
private theorem b27 : blockEstimate 1915 395 2416 289 = 3636781087 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 1915 395 2127 578 = 26485582458 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 1915 395 1550 1155 = 155662587133 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 1915 395 395 2310 = 356333429758 := block_append b14 b29 rfl rfl rfl
private theorem receipt : momentEstimate 1915 395 = 356333429758 := b30
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1370) (B:=1915) (J:=395) (N:=74808329502720) (M:=356333429758)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row8

namespace Row9
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1570,2195,453,w⟩,112599566647296,614971364555⟩
private theorem b0 : blockEstimate 2195 453 453 165 = 1579599560 := by decide +kernel
private theorem b1 : blockEstimate 2195 453 618 166 = 10298214625 := by decide +kernel
private theorem b2 : blockEstimate 2195 453 453 331 = 11877814185 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 2195 453 784 165 = 25414364844 := by decide +kernel
private theorem b4 : blockEstimate 2195 453 949 166 = 42831490233 := by decide +kernel
private theorem b5 : blockEstimate 2195 453 784 331 = 68245855077 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 2195 453 453 662 = 80123669262 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 2195 453 1115 165 = 56188105765 := by decide +kernel
private theorem b8 : blockEstimate 2195 453 1280 166 = 66093154063 := by decide +kernel
private theorem b9 : blockEstimate 2195 453 1115 331 = 122281259828 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 2195 453 1446 165 = 71102424580 := by decide +kernel
private theorem b11 : blockEstimate 2195 453 1611 166 = 72840907485 := by decide +kernel
private theorem b12 : blockEstimate 2195 453 1446 331 = 143943332065 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 2195 453 1115 662 = 266224591893 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 2195 453 453 1324 = 346348261155 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 2195 453 1777 165 = 69602314375 := by decide +kernel
private theorem b16 : blockEstimate 2195 453 1942 166 = 63074750499 := by decide +kernel
private theorem b17 : blockEstimate 2195 453 1777 331 = 132677064874 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 2195 453 2108 165 = 51743217202 := by decide +kernel
private theorem b19 : blockEstimate 2195 453 2273 166 = 38631604099 := by decide +kernel
private theorem b20 : blockEstimate 2195 453 2108 331 = 90374821301 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 2195 453 1777 662 = 223051886175 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 2195 453 2439 165 = 25317409512 := by decide +kernel
private theorem b23 : blockEstimate 2195 453 2604 166 = 14003141208 := by decide +kernel
private theorem b24 : blockEstimate 2195 453 2439 331 = 39320550720 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 2195 453 2770 165 = 5421327050 := by decide +kernel
private theorem b26 : blockEstimate 2195 453 2935 166 = 829339455 := by decide +kernel
private theorem b27 : blockEstimate 2195 453 2770 331 = 6250666505 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 2195 453 2439 662 = 45571217225 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 2195 453 1777 1324 = 268623103400 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 2195 453 453 2648 = 614971364555 := block_append b14 b29 rfl rfl rfl
private theorem receipt : momentEstimate 2195 453 = 614971364555 := b30
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1570) (B:=2195) (J:=453) (N:=112599566647296) (M:=614971364555)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row9

namespace Row12
def bank (w : ℕ) : P1_7.Bank := ⟨⟨3066,4286,885,w⟩,837581131218944,8926320004875⟩
private theorem b0 : blockEstimate 4286 885 885 161 = 2951865126 := by decide +kernel
private theorem b1 : blockEstimate 4286 885 1046 162 = 19974989799 := by decide +kernel
private theorem b2 : blockEstimate 4286 885 885 323 = 22926854925 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 4286 885 1208 161 = 51679092150 := by decide +kernel
private theorem b4 : blockEstimate 4286 885 1369 162 = 97027222491 := by decide +kernel
private theorem b5 : blockEstimate 4286 885 1208 323 = 148706314641 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 4286 885 885 646 = 171633169566 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 4286 885 1531 161 = 152040201880 := by decide +kernel
private theorem b8 : blockEstimate 4286 885 1692 162 = 217515622709 := by decide +kernel
private theorem b9 : blockEstimate 4286 885 1531 323 = 369555824589 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 4286 885 1854 161 = 280202034105 := by decide +kernel
private theorem b11 : blockEstimate 4286 885 2015 162 = 339147827631 := by decide +kernel
private theorem b12 : blockEstimate 4286 885 1854 323 = 619349861736 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 4286 885 1531 646 = 988905686325 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 4286 885 885 1292 = 1160538855891 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 4286 885 2177 161 = 386473232782 := by decide +kernel
private theorem b16 : blockEstimate 4286 885 2338 162 = 431104545837 := by decide +kernel
private theorem b17 : blockEstimate 4286 885 2177 323 = 817577778619 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 4286 885 2500 161 = 462980202391 := by decide +kernel
private theorem b19 : blockEstimate 4286 885 2661 162 = 493112163987 := by decide +kernel
private theorem b20 : blockEstimate 4286 885 2500 323 = 956092366378 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 4286 885 2177 646 = 1773670144997 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 4286 885 2823 161 = 509722942932 := by decide +kernel
private theorem b23 : blockEstimate 4286 885 2984 162 = 525170682081 := by decide +kernel
private theorem b24 : blockEstimate 4286 885 2823 323 = 1034893625013 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 4286 885 3146 162 = 529972258077 := by decide +kernel
private theorem b26 : blockEstimate 4286 885 3308 162 = 527240126457 := by decide +kernel
private theorem b27 : blockEstimate 4286 885 3146 324 = 1057212384534 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 4286 885 2823 647 = 2092106009547 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 4286 885 2177 1293 = 3865776154544 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 4286 885 885 2585 = 5026315010435 := block_append b14 b29 rfl rfl rfl
private theorem b31 : blockEstimate 4286 885 3470 161 = 513829935241 := by decide +kernel
private theorem b32 : blockEstimate 4286 885 3631 162 = 499307722767 := by decide +kernel
private theorem b33 : blockEstimate 4286 885 3470 323 = 1013137658008 := block_append b31 b32 rfl rfl rfl
private theorem b34 : blockEstimate 4286 885 3793 161 = 471187839262 := by decide +kernel
private theorem b35 : blockEstimate 4286 885 3954 162 = 441426219021 := by decide +kernel
private theorem b36 : blockEstimate 4286 885 3793 323 = 912614058283 := block_append b34 b35 rfl rfl rfl
private theorem b37 : blockEstimate 4286 885 3470 646 = 1925751716291 := block_append b33 b36 rfl rfl rfl
private theorem b38 : blockEstimate 4286 885 4116 161 = 398781514215 := by decide +kernel
private theorem b39 : blockEstimate 4286 885 4277 162 = 354405164760 := by decide +kernel
private theorem b40 : blockEstimate 4286 885 4116 323 = 753186678975 := block_append b38 b39 rfl rfl rfl
private theorem b41 : blockEstimate 4286 885 4439 162 = 304947452230 := by decide +kernel
private theorem b42 : blockEstimate 4286 885 4601 162 = 255435721298 := by decide +kernel
private theorem b43 : blockEstimate 4286 885 4439 324 = 560383173528 := block_append b41 b42 rfl rfl rfl
private theorem b44 : blockEstimate 4286 885 4116 647 = 1313569852503 := block_append b40 b43 rfl rfl rfl
private theorem b45 : blockEstimate 4286 885 3470 1293 = 3239321568794 := block_append b37 b44 rfl rfl rfl
private theorem b46 : blockEstimate 4286 885 4763 161 = 206099803993 := by decide +kernel
private theorem b47 : blockEstimate 4286 885 4924 162 = 161890289548 := by decide +kernel
private theorem b48 : blockEstimate 4286 885 4763 323 = 367990093541 := block_append b46 b47 rfl rfl rfl
private theorem b49 : blockEstimate 4286 885 5086 161 = 119324773378 := by decide +kernel
private theorem b50 : blockEstimate 4286 885 5247 162 = 82837067921 := by decide +kernel
private theorem b51 : blockEstimate 4286 885 5086 323 = 202161841299 := block_append b49 b50 rfl rfl rfl
private theorem b52 : blockEstimate 4286 885 4763 646 = 570151934840 := block_append b48 b51 rfl rfl rfl
private theorem b53 : blockEstimate 4286 885 5409 161 = 51344377777 := by decide +kernel
private theorem b54 : blockEstimate 4286 885 5570 162 = 27304320608 := by decide +kernel
private theorem b55 : blockEstimate 4286 885 5409 323 = 78648698385 := block_append b53 b54 rfl rfl rfl
private theorem b56 : blockEstimate 4286 885 5732 162 = 10349231824 := by decide +kernel
private theorem b57 : blockEstimate 4286 885 5894 162 = 1533560597 := by decide +kernel
private theorem b58 : blockEstimate 4286 885 5732 324 = 11882792421 := block_append b56 b57 rfl rfl rfl
private theorem b59 : blockEstimate 4286 885 5409 647 = 90531490806 := block_append b55 b58 rfl rfl rfl
private theorem b60 : blockEstimate 4286 885 4763 1293 = 660683425646 := block_append b52 b59 rfl rfl rfl
private theorem b61 : blockEstimate 4286 885 3470 2586 = 3900004994440 := block_append b45 b60 rfl rfl rfl
private theorem b62 : blockEstimate 4286 885 885 5171 = 8926320004875 := block_append b30 b61 rfl rfl rfl
private theorem receipt : momentEstimate 4286 885 = 8926320004875 := b62
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=3066) (B:=4286) (J:=885) (N:=837581131218944) (M:=8926320004875)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row12

namespace Row15
def bank (w : ℕ) : P1_7.Bank := ⟨⟨4113,5751,1186,w⟩,2019614409359360,28892382211357⟩
private theorem b0 : blockEstimate 5751 1186 1186 216 = 9519433686 := by decide +kernel
private theorem b1 : blockEstimate 5751 1186 1402 217 = 64419886629 := by decide +kernel
private theorem b2 : blockEstimate 5751 1186 1186 433 = 73939320315 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 5751 1186 1619 217 = 168123002460 := by decide +kernel
private theorem b4 : blockEstimate 5751 1186 1836 217 = 313976659416 := by decide +kernel
private theorem b5 : blockEstimate 5751 1186 1619 434 = 482099661876 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 5751 1186 1186 867 = 556038982191 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 5751 1186 2053 216 = 492583624974 := by decide +kernel
private theorem b8 : blockEstimate 5751 1186 2269 217 = 703396307110 := by decide +kernel
private theorem b9 : blockEstimate 5751 1186 2053 433 = 1195979932084 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 5751 1186 2486 217 = 911820387156 := by decide +kernel
private theorem b11 : blockEstimate 5751 1186 2703 217 = 1096831655486 := by decide +kernel
private theorem b12 : blockEstimate 5751 1186 2486 434 = 2008652042642 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 5751 1186 2053 867 = 3204631974726 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 5751 1186 1186 1734 = 3760670956917 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 5751 1186 2920 216 = 1251457642008 := by decide +kernel
private theorem b16 : blockEstimate 5751 1186 3136 217 = 1393505996106 := by decide +kernel
private theorem b17 : blockEstimate 5751 1186 2920 433 = 2644963638114 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 5751 1186 3353 217 = 1505854228536 := by decide +kernel
private theorem b19 : blockEstimate 5751 1186 3570 217 = 1593944185904 := by decide +kernel
private theorem b20 : blockEstimate 5751 1186 3353 434 = 3099798414440 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 5751 1186 2920 867 = 5744762052554 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 5751 1186 3787 216 = 1650026954160 := by decide +kernel
private theorem b23 : blockEstimate 5751 1186 4003 217 = 1697222546586 := by decide +kernel
private theorem b24 : blockEstimate 5751 1186 3787 433 = 3347249500746 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 5751 1186 4220 217 = 1712649468054 := by decide +kernel
private theorem b26 : blockEstimate 5751 1186 4437 217 = 1703818114460 := by decide +kernel
private theorem b27 : blockEstimate 5751 1186 4220 434 = 3416467582514 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 5751 1186 3787 867 = 6763717083260 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 5751 1186 2920 1734 = 12508479135814 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 5751 1186 1186 3468 = 16269150092731 := block_append b14 b29 rfl rfl rfl
private theorem b31 : blockEstimate 5751 1186 4654 216 = 1663142174136 := by decide +kernel
private theorem b32 : blockEstimate 5751 1186 4870 217 = 1613700495204 := by decide +kernel
private theorem b33 : blockEstimate 5751 1186 4654 433 = 3276842669340 := block_append b31 b32 rfl rfl rfl
private theorem b34 : blockEstimate 5751 1186 5087 217 = 1532206105710 := by decide +kernel
private theorem b35 : blockEstimate 5751 1186 5304 217 = 1426453441154 := by decide +kernel
private theorem b36 : blockEstimate 5751 1186 5087 434 = 2958659546864 := block_append b34 b35 rfl rfl rfl
private theorem b37 : blockEstimate 5751 1186 4654 867 = 6235502216204 := block_append b33 b36 rfl rfl rfl
private theorem b38 : blockEstimate 5751 1186 5521 216 = 1290803301936 := by decide +kernel
private theorem b39 : blockEstimate 5751 1186 5737 217 = 1145471320404 := by decide +kernel
private theorem b40 : blockEstimate 5751 1186 5521 433 = 2436274622340 := block_append b38 b39 rfl rfl rfl
private theorem b41 : blockEstimate 5751 1186 5954 217 = 985787742611 := by decide +kernel
private theorem b42 : blockEstimate 5751 1186 6171 217 = 825927500558 := by decide +kernel
private theorem b43 : blockEstimate 5751 1186 5954 434 = 1811715243169 := block_append b41 b42 rfl rfl rfl
private theorem b44 : blockEstimate 5751 1186 5521 867 = 4247989865509 := block_append b40 b43 rfl rfl rfl
private theorem b45 : blockEstimate 5751 1186 4654 1734 = 10483492081713 := block_append b37 b44 rfl rfl rfl
private theorem b46 : blockEstimate 5751 1186 6388 216 = 667548098107 := by decide +kernel
private theorem b47 : blockEstimate 5751 1186 6604 217 = 523628765907 := by decide +kernel
private theorem b48 : blockEstimate 5751 1186 6388 433 = 1191176864014 := block_append b46 b47 rfl rfl rfl
private theorem b49 : blockEstimate 5751 1186 6821 217 = 388169040251 := by decide +kernel
private theorem b50 : blockEstimate 5751 1186 7038 217 = 267603182798 := by decide +kernel
private theorem b51 : blockEstimate 5751 1186 6821 434 = 655772223049 := block_append b49 b50 rfl rfl rfl
private theorem b52 : blockEstimate 5751 1186 6388 867 = 1846949087063 := block_append b48 b51 rfl rfl rfl
private theorem b53 : blockEstimate 5751 1186 7255 217 = 166701953149 := by decide +kernel
private theorem b54 : blockEstimate 5751 1186 7472 217 = 87900382579 := by decide +kernel
private theorem b55 : blockEstimate 5751 1186 7255 434 = 254602335728 := block_append b53 b54 rfl rfl rfl
private theorem b56 : blockEstimate 5751 1186 7689 217 = 33277253822 := by decide +kernel
private theorem b57 : blockEstimate 5751 1186 7906 217 = 4911360300 := by decide +kernel
private theorem b58 : blockEstimate 5751 1186 7689 434 = 38188614122 := block_append b56 b57 rfl rfl rfl
private theorem b59 : blockEstimate 5751 1186 7255 868 = 292790949850 := block_append b55 b58 rfl rfl rfl
private theorem b60 : blockEstimate 5751 1186 6388 1735 = 2139740036913 := block_append b52 b59 rfl rfl rfl
private theorem b61 : blockEstimate 5751 1186 4654 3469 = 12623232118626 := block_append b45 b60 rfl rfl rfl
private theorem b62 : blockEstimate 5751 1186 1186 6937 = 28892382211357 := block_append b30 b61 rfl rfl rfl
private theorem receipt : momentEstimate 5751 1186 = 28892382211357 := b62
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=4113) (B:=5751) (J:=1186) (N:=2019614409359360) (M:=28892382211357)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row15

namespace Row16
def bank (w : ℕ) : P1_7.Bank := ⟨⟨5267,7352,1533,w⟩,4270504724135936,77812994093461⟩
private theorem b0 : blockEstimate 7352 1533 1533 138 = 3244619315 := by decide +kernel
private theorem b1 : blockEstimate 7352 1533 1671 139 = 22340046640 := by decide +kernel
private theorem b2 : blockEstimate 7352 1533 1533 277 = 25584665955 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 7352 1533 1810 139 = 59504318597 := by decide +kernel
private theorem b4 : blockEstimate 7352 1533 1949 139 = 113617532063 := by decide +kernel
private theorem b5 : blockEstimate 7352 1533 1810 278 = 173121850660 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 7352 1533 1533 555 = 198706516615 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 7352 1533 2088 138 = 181953866180 := by decide +kernel
private theorem b8 : blockEstimate 7352 1533 2226 139 = 267552295045 := by decide +kernel
private theorem b9 : blockEstimate 7352 1533 2088 277 = 449506161225 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 7352 1533 2365 139 = 365699149487 := by decide +kernel
private theorem b11 : blockEstimate 7352 1533 2504 139 = 476323389803 := by decide +kernel
private theorem b12 : blockEstimate 7352 1533 2365 278 = 842022539290 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 7352 1533 2088 555 = 1291528700515 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 7352 1533 1533 1110 = 1490235217130 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 7352 1533 2643 138 = 593540177870 := by decide +kernel
private theorem b16 : blockEstimate 7352 1533 2781 139 = 729539293375 := by decide +kernel
private theorem b17 : blockEstimate 7352 1533 2643 277 = 1323079471245 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 7352 1533 2920 139 = 870814677227 := by decide +kernel
private theorem b19 : blockEstimate 7352 1533 3059 139 = 1017903189345 := by decide +kernel
private theorem b20 : blockEstimate 7352 1533 2920 278 = 1888717866572 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 7352 1533 2643 555 = 3211797337817 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 7352 1533 3198 139 = 1159826408598 := by decide +kernel
private theorem b23 : blockEstimate 7352 1533 3337 139 = 1293510474945 := by decide +kernel
private theorem b24 : blockEstimate 7352 1533 3198 278 = 2453336883543 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 7352 1533 3476 139 = 1418955062200 := by decide +kernel
private theorem b26 : blockEstimate 7352 1533 3615 139 = 1536160170363 := by decide +kernel
private theorem b27 : blockEstimate 7352 1533 3476 278 = 2955115232563 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 7352 1533 3198 556 = 5408452116106 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 7352 1533 2643 1111 = 8620249453923 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 7352 1533 1533 2221 = 10110484671053 := block_append b14 b29 rfl rfl rfl
private theorem b31 : blockEstimate 7352 1533 3754 138 = 1632920765437 := by decide +kernel
private theorem b32 : blockEstimate 7352 1533 3892 139 = 1745156726040 := by decide +kernel
private theorem b33 : blockEstimate 7352 1533 3754 277 = 3378077491477 := block_append b31 b32 rfl rfl rfl
private theorem b34 : blockEstimate 7352 1533 4031 139 = 1837702673755 := by decide +kernel
private theorem b35 : blockEstimate 7352 1533 4170 139 = 1922009142378 := by decide +kernel
private theorem b36 : blockEstimate 7352 1533 4031 278 = 3759711816133 := block_append b34 b35 rfl rfl rfl
private theorem b37 : blockEstimate 7352 1533 3754 555 = 7137789307610 := block_append b33 b36 rfl rfl rfl
private theorem b38 : blockEstimate 7352 1533 4309 138 = 1983449375947 := by decide +kernel
private theorem b39 : blockEstimate 7352 1533 4447 139 = 2065445099835 := by decide +kernel
private theorem b40 : blockEstimate 7352 1533 4309 277 = 4048894475782 := block_append b38 b39 rfl rfl rfl
private theorem b41 : blockEstimate 7352 1533 4586 139 = 2125092408010 := by decide +kernel
private theorem b42 : blockEstimate 7352 1533 4725 139 = 2176500237093 := by decide +kernel
private theorem b43 : blockEstimate 7352 1533 4586 278 = 4301592645103 := block_append b41 b42 rfl rfl rfl
private theorem b44 : blockEstimate 7352 1533 4309 555 = 8350487120885 := block_append b40 b43 rfl rfl rfl
private theorem b45 : blockEstimate 7352 1533 3754 1110 = 15488276428495 := block_append b37 b44 rfl rfl rfl
private theorem b46 : blockEstimate 7352 1533 4864 138 = 2203565129857 := by decide +kernel
private theorem b47 : blockEstimate 7352 1533 5002 139 = 2254375596330 := by decide +kernel
private theorem b48 : blockEstimate 7352 1533 4864 277 = 4457940726187 := block_append b46 b47 rfl rfl rfl
private theorem b49 : blockEstimate 7352 1533 5141 139 = 2281124264965 := by decide +kernel
private theorem b50 : blockEstimate 7352 1533 5280 139 = 2299633454508 := by decide +kernel
private theorem b51 : blockEstimate 7352 1533 5141 278 = 4580757719473 := block_append b49 b50 rfl rfl rfl
private theorem b52 : blockEstimate 7352 1533 4864 555 = 9038698445660 := block_append b48 b51 rfl rfl rfl
private theorem b53 : blockEstimate 7352 1533 5419 139 = 2309903164959 := by decide +kernel
private theorem b54 : blockEstimate 7352 1533 5558 139 = 2311933396318 := by decide +kernel
private theorem b55 : blockEstimate 7352 1533 5419 278 = 4621836561277 := block_append b53 b54 rfl rfl rfl
private theorem b56 : blockEstimate 7352 1533 5697 139 = 2305724148585 := by decide +kernel
private theorem b57 : blockEstimate 7352 1533 5836 139 = 2291275421760 := by decide +kernel
private theorem b58 : blockEstimate 7352 1533 5697 278 = 4596999570345 := block_append b56 b57 rfl rfl rfl
private theorem b59 : blockEstimate 7352 1533 5419 556 = 9218836131622 := block_append b55 b58 rfl rfl rfl
private theorem b60 : blockEstimate 7352 1533 4864 1111 = 18257534577282 := block_append b52 b59 rfl rfl rfl
private theorem b61 : blockEstimate 7352 1533 3754 2221 = 33745811005777 := block_append b45 b60 rfl rfl rfl
private theorem b62 : blockEstimate 7352 1533 1533 4442 = 43856295676830 := block_append b30 b61 rfl rfl rfl
private theorem b63 : blockEstimate 7352 1533 5975 138 = 2252367015847 := by decide +kernel
private theorem b64 : blockEstimate 7352 1533 6113 139 = 2237911457353 := by decide +kernel
private theorem b65 : blockEstimate 7352 1533 5975 277 = 4490278473200 := block_append b63 b64 rfl rfl rfl
private theorem b66 : blockEstimate 7352 1533 6252 139 = 2198803570080 := by decide +kernel
private theorem b67 : blockEstimate 7352 1533 6391 139 = 2151456203715 := by decide +kernel
private theorem b68 : blockEstimate 7352 1533 6252 278 = 4350259773795 := block_append b66 b67 rfl rfl rfl
private theorem b69 : blockEstimate 7352 1533 5975 555 = 8840538246995 := block_append b65 b68 rfl rfl rfl
private theorem b70 : blockEstimate 7352 1533 6530 138 = 2081009221837 := by decide +kernel
private theorem b71 : blockEstimate 7352 1533 6668 139 = 2032531641088 := by decide +kernel
private theorem b72 : blockEstimate 7352 1533 6530 277 = 4113540862925 := block_append b70 b71 rfl rfl rfl
private theorem b73 : blockEstimate 7352 1533 6807 139 = 1960525114275 := by decide +kernel
private theorem b74 : blockEstimate 7352 1533 6946 139 = 1880279108370 := by decide +kernel
private theorem b75 : blockEstimate 7352 1533 6807 278 = 3840804222645 := block_append b73 b74 rfl rfl rfl
private theorem b76 : blockEstimate 7352 1533 6530 555 = 7954345085570 := block_append b72 b75 rfl rfl rfl
private theorem b77 : blockEstimate 7352 1533 5975 1110 = 16794883332565 := block_append b69 b76 rfl rfl rfl
private theorem b78 : blockEstimate 7352 1533 7085 138 = 1779238571227 := by decide +kernel
private theorem b79 : blockEstimate 7352 1533 7223 139 = 1695794355723 := by decide +kernel
private theorem b80 : blockEstimate 7352 1533 7085 277 = 3475032926950 := block_append b78 b79 rfl rfl rfl
private theorem b81 : blockEstimate 7352 1533 7362 139 = 1592128069957 := by decide +kernel
private theorem b82 : blockEstimate 7352 1533 7501 139 = 1485720998127 := by decide +kernel
private theorem b83 : blockEstimate 7352 1533 7362 278 = 3077849068084 := block_append b81 b82 rfl rfl rfl
private theorem b84 : blockEstimate 7352 1533 7085 555 = 6552881995034 := block_append b80 b83 rfl rfl rfl
private theorem b85 : blockEstimate 7352 1533 7640 139 = 1378117735517 := by decide +kernel
private theorem b86 : blockEstimate 7352 1533 7779 139 = 1270105559139 := by decide +kernel
private theorem b87 : blockEstimate 7352 1533 7640 278 = 2648223294656 := block_append b85 b86 rfl rfl rfl
private theorem b88 : blockEstimate 7352 1533 7918 139 = 1162446366073 := by decide +kernel
private theorem b89 : blockEstimate 7352 1533 8057 139 = 1055876695434 := by decide +kernel
private theorem b90 : blockEstimate 7352 1533 7918 278 = 2218323061507 := block_append b88 b89 rfl rfl rfl
private theorem b91 : blockEstimate 7352 1533 7640 556 = 4866546356163 := block_append b87 b90 rfl rfl rfl
private theorem b92 : blockEstimate 7352 1533 7085 1111 = 11419428351197 := block_append b84 b91 rfl rfl rfl
private theorem b93 : blockEstimate 7352 1533 5975 2221 = 28214311683762 := block_append b77 b92 rfl rfl rfl
private theorem b94 : blockEstimate 7352 1533 8196 138 = 944633862632 := by decide +kernel
private theorem b95 : blockEstimate 7352 1533 8334 139 = 849550579697 := by decide +kernel
private theorem b96 : blockEstimate 7352 1533 8196 277 = 1794184442329 := block_append b94 b95 rfl rfl rfl
private theorem b97 : blockEstimate 7352 1533 8473 139 = 750390036900 := by decide +kernel
private theorem b98 : blockEstimate 7352 1533 8612 139 = 655006972593 := by decide +kernel
private theorem b99 : blockEstimate 7352 1533 8473 278 = 1405397009493 := block_append b97 b98 rfl rfl rfl
private theorem b100 : blockEstimate 7352 1533 8196 555 = 3199581451822 := block_append b96 b99 rfl rfl rfl
private theorem b101 : blockEstimate 7352 1533 8751 139 = 564010163787 := by decide +kernel
private theorem b102 : blockEstimate 7352 1533 8890 139 = 477353692938 := by decide +kernel
private theorem b103 : blockEstimate 7352 1533 8751 278 = 1041363856725 := block_append b101 b102 rfl rfl rfl
private theorem b104 : blockEstimate 7352 1533 9029 139 = 396116598775 := by decide +kernel
private theorem b105 : blockEstimate 7352 1533 9168 139 = 321427712205 := by decide +kernel
private theorem b106 : blockEstimate 7352 1533 9029 278 = 717544310980 := block_append b104 b105 rfl rfl rfl
private theorem b107 : blockEstimate 7352 1533 8751 556 = 1758908167705 := block_append b103 b106 rfl rfl rfl
private theorem b108 : blockEstimate 7352 1533 8196 1111 = 4958489619527 := block_append b100 b107 rfl rfl rfl
private theorem b109 : blockEstimate 7352 1533 9307 138 = 252037393176 := by decide +kernel
private theorem b110 : blockEstimate 7352 1533 9445 139 = 193503296871 := by decide +kernel
private theorem b111 : blockEstimate 7352 1533 9307 277 = 445540690047 := block_append b109 b110 rfl rfl rfl
private theorem b112 : blockEstimate 7352 1533 9584 139 = 140502947561 := by decide +kernel
private theorem b113 : blockEstimate 7352 1533 9723 139 = 95448173229 := by decide +kernel
private theorem b114 : blockEstimate 7352 1533 9584 278 = 235951120790 := block_append b112 b113 rfl rfl rfl
private theorem b115 : blockEstimate 7352 1533 9307 555 = 681491810837 := block_append b111 b114 rfl rfl rfl
private theorem b116 : blockEstimate 7352 1533 9862 139 = 58688936805 := by decide +kernel
private theorem b117 : blockEstimate 7352 1533 10001 139 = 30575214985 := by decide +kernel
private theorem b118 : blockEstimate 7352 1533 9862 278 = 89264151790 := block_append b116 b117 rfl rfl rfl
private theorem b119 : blockEstimate 7352 1533 10140 139 = 11456970525 := by decide +kernel
private theorem b120 : blockEstimate 7352 1533 10279 139 = 1684180190 := by decide +kernel
private theorem b121 : blockEstimate 7352 1533 10140 278 = 13141150715 := block_append b119 b120 rfl rfl rfl
private theorem b122 : blockEstimate 7352 1533 9862 556 = 102405302505 := block_append b118 b121 rfl rfl rfl
private theorem b123 : blockEstimate 7352 1533 9307 1111 = 783897113342 := block_append b115 b122 rfl rfl rfl
private theorem b124 : blockEstimate 7352 1533 8196 2222 = 5742386732869 := block_append b108 b123 rfl rfl rfl
private theorem b125 : blockEstimate 7352 1533 5975 4443 = 33956698416631 := block_append b93 b124 rfl rfl rfl
private theorem b126 : blockEstimate 7352 1533 1533 8885 = 77812994093461 := block_append b62 b125 rfl rfl rfl
private theorem receipt : momentEstimate 7352 1533 = 77812994093461 := b126
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=5267) (B:=7352) (J:=1533) (N:=4270504724135936) (M:=77812994093461)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row16

namespace Row19
def bank (w : ℕ) : P1_7.Bank := ⟨⟨525,732,154,w⟩,4290000977920,7781470079⟩
private theorem b0 : blockEstimate 732 154 154 221 = 1007434280 := by decide +kernel
private theorem b1 : blockEstimate 732 154 375 222 = 3379778875 := by decide +kernel
private theorem b2 : blockEstimate 732 154 154 443 = 4387213155 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 732 154 597 221 = 2813263993 := by decide +kernel
private theorem b4 : blockEstimate 732 154 818 222 = 580992931 := by decide +kernel
private theorem b5 : blockEstimate 732 154 597 443 = 3394256924 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 732 154 154 886 = 7781470079 := block_append b2 b5 rfl rfl rfl
private theorem receipt : momentEstimate 732 154 = 7781470079 := b6
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=525) (B:=732) (J:=154) (N:=4290000977920) (M:=7781470079)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row19

namespace Row20
def bank (w : ℕ) : P1_7.Bank := ⟨⟨460,641,135,w⟩,2890541301760,4586988475⟩
private theorem b0 : blockEstimate 641 135 135 194 = 597437630 := by decide +kernel
private theorem b1 : blockEstimate 641 135 329 194 = 1988713788 := by decide +kernel
private theorem b2 : blockEstimate 641 135 135 388 = 2586151418 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 641 135 523 194 = 1660122691 := by decide +kernel
private theorem b4 : blockEstimate 641 135 717 194 = 340714366 := by decide +kernel
private theorem b5 : blockEstimate 641 135 523 388 = 2000837057 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 641 135 135 776 = 4586988475 := block_append b2 b5 rfl rfl rfl
private theorem receipt : momentEstimate 641 135 = 4586988475 := b6
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=460) (B:=641) (J:=135) (N:=2890541301760) (M:=4586988475)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row20

namespace Row21
def bank (w : ℕ) : P1_7.Bank := ⟨⟨536,747,158,w⟩,4581550194688,8472441750⟩
private theorem b0 : blockEstimate 747 158 158 226 = 1099070328 := by decide +kernel
private theorem b1 : blockEstimate 747 158 384 226 = 3670945572 := by decide +kernel
private theorem b2 : blockEstimate 747 158 158 452 = 4770015900 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 747 158 610 226 = 3069002243 := by decide +kernel
private theorem b4 : blockEstimate 747 158 836 227 = 633423607 := by decide +kernel
private theorem b5 : blockEstimate 747 158 610 453 = 3702425850 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 747 158 158 905 = 8472441750 := block_append b2 b5 rfl rfl rfl
private theorem receipt : momentEstimate 747 158 = 8472441750 := b6
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=536) (B:=747) (J:=158) (N:=4581550194688) (M:=8472441750)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row21

namespace Row24
def bank (w : ℕ) : P1_7.Bank := ⟨⟨816,1137,241,w⟩,16139382161408,45372450751⟩
private theorem b0 : blockEstimate 1137 241 241 172 = 870474585 := by decide +kernel
private theorem b1 : blockEstimate 1137 241 413 172 = 5001240143 := by decide +kernel
private theorem b2 : blockEstimate 1137 241 241 344 = 5871714728 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1137 241 585 172 = 9026570234 := by decide +kernel
private theorem b4 : blockEstimate 1137 241 757 173 = 10702770771 := by decide +kernel
private theorem b5 : blockEstimate 1137 241 585 345 = 19729341005 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1137 241 241 689 = 25601055733 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1137 241 930 172 = 9780484934 := by decide +kernel
private theorem b8 : blockEstimate 1137 241 1102 172 = 6628987039 := by decide +kernel
private theorem b9 : blockEstimate 1137 241 930 344 = 16409471973 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1137 241 1274 172 = 2894101559 := by decide +kernel
private theorem b11 : blockEstimate 1137 241 1446 173 = 467821486 := by decide +kernel
private theorem b12 : blockEstimate 1137 241 1274 345 = 3361923045 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1137 241 930 689 = 19771395018 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1137 241 241 1378 = 45372450751 := block_append b6 b13 rfl rfl rfl
private theorem receipt : momentEstimate 1137 241 = 45372450751 := b14
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=816) (B:=1137) (J:=241) (N:=16139382161408) (M:=45372450751)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row24

namespace Row25
def bank (w : ℕ) : P1_7.Bank := ⟨⟨724,1009,210,w⟩,11126915727360,27767960714⟩
private theorem b0 : blockEstimate 1009 210 210 152 = 534676758 := by decide +kernel
private theorem b1 : blockEstimate 1009 210 362 152 = 3061095567 := by decide +kernel
private theorem b2 : blockEstimate 1009 210 210 304 = 3595772325 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1009 210 514 152 = 5500412144 := by decide +kernel
private theorem b4 : blockEstimate 1009 210 666 153 = 6527794776 := by decide +kernel
private theorem b5 : blockEstimate 1009 210 514 305 = 12028206920 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1009 210 210 609 = 15623979245 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1009 210 819 152 = 5979728184 := by decide +kernel
private theorem b8 : blockEstimate 1009 210 971 153 = 4098762945 := by decide +kernel
private theorem b9 : blockEstimate 1009 210 819 305 = 10078491129 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1009 210 1124 152 = 1777252130 := by decide +kernel
private theorem b11 : blockEstimate 1009 210 1276 153 = 288238210 := by decide +kernel
private theorem b12 : blockEstimate 1009 210 1124 305 = 2065490340 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1009 210 819 610 = 12143981469 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1009 210 210 1219 = 27767960714 := block_append b6 b13 rfl rfl rfl
private theorem receipt : momentEstimate 1009 210 = 27767960714 := b14
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=724) (B:=1009) (J:=210) (N:=11126915727360) (M:=27767960714)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row25

namespace Row26
def bank (w : ℕ) : P1_7.Bank := ⟨⟨849,1183,251,w⟩,18187564351488,53198611685⟩
private theorem b0 : blockEstimate 1183 251 251 179 = 1020082515 := by decide +kernel
private theorem b1 : blockEstimate 1183 251 430 179 = 5863711164 := by decide +kernel
private theorem b2 : blockEstimate 1183 251 251 358 = 6883793679 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1183 251 609 179 = 10586396520 := by decide +kernel
private theorem b4 : blockEstimate 1183 251 788 180 = 12549437460 := by decide +kernel
private theorem b5 : blockEstimate 1183 251 609 359 = 23135833980 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1183 251 251 717 = 30019627659 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1183 251 968 179 = 11468957094 := by decide +kernel
private theorem b8 : blockEstimate 1183 251 1147 179 = 7770814796 := by decide +kernel
private theorem b9 : blockEstimate 1183 251 968 358 = 19239771890 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1183 251 1326 179 = 3391516806 := by decide +kernel
private theorem b11 : blockEstimate 1183 251 1505 180 = 547695330 := by decide +kernel
private theorem b12 : blockEstimate 1183 251 1326 359 = 3939212136 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1183 251 968 717 = 23178984026 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1183 251 251 1434 = 53198611685 := block_append b6 b13 rfl rfl rfl
private theorem receipt : momentEstimate 1183 251 = 53198611685 := b14
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=849) (B:=1183) (J:=251) (N:=18187564351488) (M:=53198611685)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row26

namespace Row30
def bank (w : ℕ) : P1_7.Bank := ⟨⟨2673,3726,785,w⟩,562542020132864,5180954916759⟩
private theorem b0 : blockEstimate 3726 785 785 140 = 1692009165 := by decide +kernel
private theorem b1 : blockEstimate 3726 785 925 141 = 11449325631 := by decide +kernel
private theorem b2 : blockEstimate 3726 785 785 281 = 13141334796 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 3726 785 1066 141 = 29877004650 := by decide +kernel
private theorem b4 : blockEstimate 3726 785 1207 141 = 55789283739 := by decide +kernel
private theorem b5 : blockEstimate 3726 785 1066 282 = 85666288389 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 3726 785 785 563 = 98807623185 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 3726 785 1348 141 = 88000400415 := by decide +kernel
private theorem b8 : blockEstimate 3726 785 1489 141 = 125220347160 := by decide +kernel
private theorem b9 : blockEstimate 3726 785 1348 282 = 213220747575 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 3726 785 1630 141 = 162903340581 := by decide +kernel
private theorem b11 : blockEstimate 3726 785 1771 141 = 196445549850 := by decide +kernel
private theorem b12 : blockEstimate 3726 785 1630 282 = 359348890431 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 3726 785 1348 564 = 572569638006 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 3726 785 785 1127 = 671377261191 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 3726 785 1912 141 = 225581095707 := by decide +kernel
private theorem b16 : blockEstimate 3726 785 2053 141 = 250309978152 := by decide +kernel
private theorem b17 : blockEstimate 3726 785 1912 282 = 475891073859 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 3726 785 2194 141 = 270632197185 := by decide +kernel
private theorem b19 : blockEstimate 3726 785 2335 141 = 286547752806 := by decide +kernel
private theorem b20 : blockEstimate 3726 785 2194 282 = 557179949991 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 3726 785 1912 564 = 1033071023850 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 3726 785 2476 141 = 298056645015 := by decide +kernel
private theorem b23 : blockEstimate 3726 785 2617 141 = 305158873812 := by decide +kernel
private theorem b24 : blockEstimate 3726 785 2476 282 = 603215518827 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 3726 785 2758 141 = 307854439197 := by decide +kernel
private theorem b26 : blockEstimate 3726 785 2899 141 = 306143341170 := by decide +kernel
private theorem b27 : blockEstimate 3726 785 2758 282 = 613997780367 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 3726 785 2476 564 = 1217213299194 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 3726 785 1912 1128 = 2250284323044 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 3726 785 785 2255 = 2921661584235 := block_append b14 b29 rfl rfl rfl
private theorem b31 : blockEstimate 3726 785 3040 141 = 300025579731 := by decide +kernel
private theorem b32 : blockEstimate 3726 785 3181 141 = 289501154880 := by decide +kernel
private theorem b33 : blockEstimate 3726 785 3040 282 = 589526734611 := block_append b31 b32 rfl rfl rfl
private theorem b34 : blockEstimate 3726 785 3322 141 = 274570066617 := by decide +kernel
private theorem b35 : blockEstimate 3726 785 3463 141 = 255232314942 := by decide +kernel
private theorem b36 : blockEstimate 3726 785 3322 282 = 529802381559 := block_append b34 b35 rfl rfl rfl
private theorem b37 : blockEstimate 3726 785 3040 564 = 1119329116170 := block_append b33 b36 rfl rfl rfl
private theorem b38 : blockEstimate 3726 785 3604 141 = 231489238680 := by decide +kernel
private theorem b39 : blockEstimate 3726 785 3745 141 = 204139446865 := by decide +kernel
private theorem b40 : blockEstimate 3726 785 3604 282 = 435628685545 := block_append b38 b39 rfl rfl rfl
private theorem b41 : blockEstimate 3726 785 3886 141 = 175652842748 := by decide +kernel
private theorem b42 : blockEstimate 3726 785 4027 141 = 147159709272 := by decide +kernel
private theorem b43 : blockEstimate 3726 785 3886 282 = 322812552020 := block_append b41 b42 rfl rfl rfl
private theorem b44 : blockEstimate 3726 785 3604 564 = 758441237565 := block_append b40 b43 rfl rfl rfl
private theorem b45 : blockEstimate 3726 785 3040 1128 = 1877770353735 := block_append b37 b44 rfl rfl rfl
private theorem b46 : blockEstimate 3726 785 4168 141 = 119435654680 := by decide +kernel
private theorem b47 : blockEstimate 3726 785 4309 141 = 93203114111 := by decide +kernel
private theorem b48 : blockEstimate 3726 785 4168 282 = 212638768791 := block_append b46 b47 rfl rfl rfl
private theorem b49 : blockEstimate 3726 785 4450 141 = 69080366840 := by decide +kernel
private theorem b50 : blockEstimate 3726 785 4591 141 = 47626933077 := by decide +kernel
private theorem b51 : blockEstimate 3726 785 4450 282 = 116707299917 := block_append b49 b50 rfl rfl rfl
private theorem b52 : blockEstimate 3726 785 4168 564 = 329346068708 := block_append b48 b51 rfl rfl rfl
private theorem b53 : blockEstimate 3726 785 4732 141 = 29685116595 := by decide +kernel
private theorem b54 : blockEstimate 3726 785 4873 141 = 15666760014 := by decide +kernel
private theorem b55 : blockEstimate 3726 785 4732 282 = 45351876609 := block_append b53 b54 rfl rfl rfl
private theorem b56 : blockEstimate 3726 785 5014 141 = 5942410666 := by decide +kernel
private theorem b57 : blockEstimate 3726 785 5155 141 = 882622806 := by decide +kernel
private theorem b58 : blockEstimate 3726 785 5014 282 = 6825033472 := block_append b56 b57 rfl rfl rfl
private theorem b59 : blockEstimate 3726 785 4732 564 = 52176910081 := block_append b55 b58 rfl rfl rfl
private theorem b60 : blockEstimate 3726 785 4168 1128 = 381522978789 := block_append b52 b59 rfl rfl rfl
private theorem b61 : blockEstimate 3726 785 3040 2256 = 2259293332524 := block_append b45 b60 rfl rfl rfl
private theorem b62 : blockEstimate 3726 785 785 4511 = 5180954916759 := block_append b30 b61 rfl rfl rfl
private theorem receipt : momentEstimate 3726 785 = 5180954916759 := b62
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=2673) (B:=3726) (J:=785) (N:=562542020132864) (M:=5180954916759)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row30

namespace Row32
def bank (w : ℕ) : P1_7.Bank := ⟨⟨3611,5033,1058,w⟩,1383761917247488,17207988050876⟩
private theorem b0 : blockEstimate 5033 1058 1058 190 = 5680110800 := by decide +kernel
private theorem b1 : blockEstimate 5033 1058 1248 190 = 38092252125 := by decide +kernel
private theorem b2 : blockEstimate 5033 1058 1058 380 = 43772362925 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 5033 1058 1438 190 = 99151006950 := by decide +kernel
private theorem b4 : blockEstimate 5033 1058 1628 191 = 186185663168 := by decide +kernel
private theorem b5 : blockEstimate 5033 1058 1438 381 = 285336670118 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 5033 1058 1058 761 = 329109033043 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 5033 1058 1819 190 = 292179195315 := by decide +kernel
private theorem b8 : blockEstimate 5033 1058 2009 190 = 415425838527 := by decide +kernel
private theorem b9 : blockEstimate 5033 1058 1819 380 = 707605033842 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 5033 1058 2199 190 = 539991904830 := by decide +kernel
private theorem b11 : blockEstimate 5033 1058 2389 191 = 654551788374 := by decide +kernel
private theorem b12 : blockEstimate 5033 1058 2199 381 = 1194543693204 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 5033 1058 1819 761 = 1902148727046 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 5033 1058 1058 1522 = 2231257760089 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 5033 1058 2580 190 = 747666580920 := by decide +kernel
private theorem b16 : blockEstimate 5033 1058 2770 190 = 829402107120 := by decide +kernel
private theorem b17 : blockEstimate 5033 1058 2580 380 = 1577068688040 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 5033 1058 2960 190 = 896610271320 := by decide +kernel
private theorem b19 : blockEstimate 5033 1058 3150 191 = 954401017506 := by decide +kernel
private theorem b20 : blockEstimate 5033 1058 2960 381 = 1851011288826 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 5033 1058 2580 761 = 3428079976866 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 5033 1058 3341 190 = 987606890190 := by decide +kernel
private theorem b23 : blockEstimate 5033 1058 3531 191 = 1016514995640 := by decide +kernel
private theorem b24 : blockEstimate 5033 1058 3341 381 = 2004121885830 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 5033 1058 3722 190 = 1020187819440 := by decide +kernel
private theorem b26 : blockEstimate 5033 1058 3912 191 = 1019905833156 := by decide +kernel
private theorem b27 : blockEstimate 5033 1058 3722 381 = 2040093652596 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 5033 1058 3341 762 = 4044215538426 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 5033 1058 2580 1523 = 7472295515292 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 5033 1058 1058 3045 = 9703553275381 := block_append b14 b29 rfl rfl rfl
private theorem b31 : blockEstimate 5033 1058 4103 190 = 994353059070 := by decide +kernel
private theorem b32 : blockEstimate 5033 1058 4293 190 = 959640309870 := by decide +kernel
private theorem b33 : blockEstimate 5033 1058 4103 380 = 1953993368940 := block_append b31 b32 rfl rfl rfl
private theorem b34 : blockEstimate 5033 1058 4483 190 = 910400198670 := by decide +kernel
private theorem b35 : blockEstimate 5033 1058 4673 191 = 850894306674 := by decide +kernel
private theorem b36 : blockEstimate 5033 1058 4483 381 = 1761294505344 := block_append b34 b35 rfl rfl rfl
private theorem b37 : blockEstimate 5033 1058 4103 761 = 3715287874284 := block_append b33 b36 rfl rfl rfl
private theorem b38 : blockEstimate 5033 1058 4864 190 = 767889806745 := by decide +kernel
private theorem b39 : blockEstimate 5033 1058 5054 191 = 680788074415 := by decide +kernel
private theorem b40 : blockEstimate 5033 1058 4864 381 = 1448677881160 := block_append b38 b39 rfl rfl rfl
private theorem b41 : blockEstimate 5033 1058 5245 190 = 582684359414 := by decide +kernel
private theorem b42 : blockEstimate 5033 1058 5435 191 = 490682430753 := by decide +kernel
private theorem b43 : blockEstimate 5033 1058 5245 381 = 1073366790167 := block_append b41 b42 rfl rfl rfl
private theorem b44 : blockEstimate 5033 1058 4864 762 = 2522044671327 := block_append b40 b43 rfl rfl rfl
private theorem b45 : blockEstimate 5033 1058 4103 1523 = 6237332545611 := block_append b37 b44 rfl rfl rfl
private theorem b46 : blockEstimate 5033 1058 5626 190 = 396089515796 := by decide +kernel
private theorem b47 : blockEstimate 5033 1058 5816 190 = 309239659882 := by decide +kernel
private theorem b48 : blockEstimate 5033 1058 5626 380 = 705329175678 := block_append b46 b47 rfl rfl rfl
private theorem b49 : blockEstimate 5033 1058 6006 190 = 229366213328 := by decide +kernel
private theorem b50 : blockEstimate 5033 1058 6196 191 = 158960964615 := by decide +kernel
private theorem b51 : blockEstimate 5033 1058 6006 381 = 388327177943 := block_append b49 b50 rfl rfl rfl
private theorem b52 : blockEstimate 5033 1058 5626 761 = 1093656353621 := block_append b48 b51 rfl rfl rfl
private theorem b53 : blockEstimate 5033 1058 6387 190 = 98537678899 := by decide +kernel
private theorem b54 : blockEstimate 5033 1058 6577 191 = 52266762436 := by decide +kernel
private theorem b55 : blockEstimate 5033 1058 6387 381 = 150804441335 := block_append b53 b54 rfl rfl rfl
private theorem b56 : blockEstimate 5033 1058 6768 190 = 19702560720 := by decide +kernel
private theorem b57 : blockEstimate 5033 1058 6958 191 = 2938874208 := by decide +kernel
private theorem b58 : blockEstimate 5033 1058 6768 381 = 22641434928 := block_append b56 b57 rfl rfl rfl
private theorem b59 : blockEstimate 5033 1058 6387 762 = 173445876263 := block_append b55 b58 rfl rfl rfl
private theorem b60 : blockEstimate 5033 1058 5626 1523 = 1267102229884 := block_append b52 b59 rfl rfl rfl
private theorem b61 : blockEstimate 5033 1058 4103 3046 = 7504434775495 := block_append b45 b60 rfl rfl rfl
private theorem b62 : blockEstimate 5033 1058 1058 6091 = 17207988050876 := block_append b30 b61 rfl rfl rfl
private theorem receipt : momentEstimate 5033 1058 = 17207988050876 := b62
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=3611) (B:=5033) (J:=1058) (N:=1383761917247488) (M:=17207988050876)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row32

end KShort
