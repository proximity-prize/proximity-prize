import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2

set_option Elab.async false
set_option maxRecDepth 18000

namespace KShort
open Lower6960
open P1_7_1_3 (blockEstimate block_append momentEstimate)

namespace Row0
def bank (w : ℕ) : P1_7.Bank := ⟨⟨760,1062,219,w⟩,12802161377280,33819070329⟩
private theorem b0 : blockEstimate 1062 219 219 160 = 655701480 := by decide +kernel
private theorem b1 : blockEstimate 1062 219 379 160 = 3748000405 := by decide +kernel
private theorem b2 : blockEstimate 1062 219 219 320 = 4403701885 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1062 219 539 160 = 6711029600 := by decide +kernel
private theorem b4 : blockEstimate 1062 219 699 160 = 7902197600 := by decide +kernel
private theorem b5 : blockEstimate 1062 219 539 320 = 14613227200 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1062 219 219 640 = 19016929085 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1062 219 859 160 = 7291125600 := by decide +kernel
private theorem b8 : blockEstimate 1062 219 1019 160 = 4979321244 := by decide +kernel
private theorem b9 : blockEstimate 1062 219 859 320 = 12270446844 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1062 219 1179 160 = 2178710558 := by decide +kernel
private theorem b11 : blockEstimate 1062 219 1339 161 = 352983842 := by decide +kernel
private theorem b12 : blockEstimate 1062 219 1179 321 = 2531694400 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1062 219 859 641 = 14802141244 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1062 219 219 1281 = 33819070329 := block_append b6 b13 rfl rfl rfl
private theorem receipt : momentEstimate 1062 219 = 33819070329 := b14
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=760) (B:=1062) (J:=219) (N:=12802161377280) (M:=33819070329)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row0

namespace Row1
def bank (w : ℕ) : P1_7.Bank := ⟨⟨871,1217,251,w⟩,19255759208448,58267679675⟩
private theorem b0 : blockEstimate 1217 251 251 183 = 1121796710 := by decide +kernel
private theorem b1 : blockEstimate 1217 251 434 184 = 6477771175 := by decide +kernel
private theorem b2 : blockEstimate 1217 251 251 367 = 7599567885 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1217 251 618 183 = 11544487290 := by decide +kernel
private theorem b4 : blockEstimate 1217 251 801 184 = 13665217608 := by decide +kernel
private theorem b5 : blockEstimate 1217 251 618 367 = 25209704898 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1217 251 251 734 = 32809272783 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1217 251 985 183 = 12534574752 := by decide +kernel
private theorem b8 : blockEstimate 1217 251 1168 184 = 8594035282 := by decide +kernel
private theorem b9 : blockEstimate 1217 251 985 367 = 21128610034 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1217 251 1352 183 = 3727997764 := by decide +kernel
private theorem b11 : blockEstimate 1217 251 1535 184 = 601799094 := by decide +kernel
private theorem b12 : blockEstimate 1217 251 1352 367 = 4329796858 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1217 251 985 734 = 25458406892 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1217 251 251 1468 = 58267679675 := block_append b6 b13 rfl rfl rfl
private theorem receipt : momentEstimate 1217 251 = 58267679675 := b14
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=871) (B:=1217) (J:=251) (N:=19255759208448) (M:=58267679675)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row1

namespace Row3
def bank (w : ℕ) : P1_7.Bank := ⟨⟨977,1365,282,w⟩,27193228132352,92265005105⟩
private theorem b0 : blockEstimate 1365 282 282 205 = 1765805220 := by decide +kernel
private theorem b1 : blockEstimate 1365 282 487 206 = 10207063045 := by decide +kernel
private theorem b2 : blockEstimate 1365 282 282 411 = 11972868265 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1365 282 693 206 = 18334662702 := by decide +kernel
private theorem b4 : blockEstimate 1365 282 899 206 = 21601216238 := by decide +kernel
private theorem b5 : blockEstimate 1365 282 693 412 = 39935878940 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1365 282 282 823 = 51908747205 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1365 282 1105 206 = 19919901918 := by decide +kernel
private theorem b8 : blockEstimate 1365 282 1311 206 = 13576165220 := by decide +kernel
private theorem b9 : blockEstimate 1365 282 1105 412 = 33496067138 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1365 282 1517 206 = 5915361552 := by decide +kernel
private theorem b11 : blockEstimate 1365 282 1723 206 = 944829210 := by decide +kernel
private theorem b12 : blockEstimate 1365 282 1517 412 = 6860190762 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1365 282 1105 824 = 40356257900 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1365 282 282 1647 = 92265005105 := block_append b6 b13 rfl rfl rfl
private theorem receipt : momentEstimate 1365 282 = 92265005105 := b14
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=977) (B:=1365) (J:=282) (N:=27193228132352) (M:=92265005105)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row3

namespace Row5
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1237,1728,357,w⟩,55129899794432,236653480134⟩
private theorem b0 : blockEstimate 1728 357 357 130 = 611164125 := by decide +kernel
private theorem b1 : blockEstimate 1728 357 487 130 = 3933674550 := by decide +kernel
private theorem b2 : blockEstimate 1728 357 357 260 = 4544838675 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1728 357 617 130 = 9756001523 := by decide +kernel
private theorem b4 : blockEstimate 1728 357 747 131 = 16500006095 := by decide +kernel
private theorem b5 : blockEstimate 1728 357 617 261 = 26256007618 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1728 357 357 521 = 30800846293 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1728 357 878 130 = 21628615645 := by decide +kernel
private theorem b8 : blockEstimate 1728 357 1008 130 = 25285961545 := by decide +kernel
private theorem b9 : blockEstimate 1728 357 878 260 = 46914577190 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1728 357 1138 130 = 27370255445 := by decide +kernel
private theorem b11 : blockEstimate 1728 357 1268 131 = 28093871716 := by decide +kernel
private theorem b12 : blockEstimate 1728 357 1138 261 = 55464127161 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1728 357 878 521 = 102378704351 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1728 357 357 1042 = 133179550644 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 1728 357 1399 130 = 26805422735 := by decide +kernel
private theorem b16 : blockEstimate 1728 357 1529 130 = 24158460235 := by decide +kernel
private theorem b17 : blockEstimate 1728 357 1399 260 = 50963882970 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 1728 357 1659 130 = 19959405917 := by decide +kernel
private theorem b19 : blockEstimate 1728 357 1789 131 = 14933246811 := by decide +kernel
private theorem b20 : blockEstimate 1728 357 1659 261 = 34892652728 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 1728 357 1399 521 = 85856535698 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 1728 357 1920 130 = 9776002349 := by decide +kernel
private theorem b23 : blockEstimate 1728 357 2050 131 = 5420199450 := by decide +kernel
private theorem b24 : blockEstimate 1728 357 1920 261 = 15196201799 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 1728 357 2181 130 = 2098025215 := by decide +kernel
private theorem b26 : blockEstimate 1728 357 2311 131 = 323166778 := by decide +kernel
private theorem b27 : blockEstimate 1728 357 2181 261 = 2421191993 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 1728 357 1920 522 = 17617393792 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 1728 357 1399 1043 = 103473929490 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 1728 357 357 2085 = 236653480134 := block_append b14 b29 rfl rfl rfl
private theorem receipt : momentEstimate 1728 357 = 236653480134 := b30
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1237) (B:=1728) (J:=357) (N:=55129899794432) (M:=236653480134)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row5

namespace Row10
def bank (w : ℕ) : P1_7.Bank := ⟨⟨2237,3127,645,w⟩,325236093878272,2528940567927⟩
private theorem b0 : blockEstimate 3127 645 645 235 = 6465762505 := by decide +kernel
private theorem b1 : blockEstimate 3127 645 880 236 = 42159003597 := by decide +kernel
private theorem b2 : blockEstimate 3127 645 645 471 = 48624766102 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 3127 645 1116 236 = 104918113717 := by decide +kernel
private theorem b4 : blockEstimate 3127 645 1352 236 = 175860473410 := by decide +kernel
private theorem b5 : blockEstimate 3127 645 1116 472 = 280778587127 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 3127 645 645 943 = 329403353229 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 3127 645 1588 235 = 231036223275 := by decide +kernel
private theorem b8 : blockEstimate 3127 645 1823 236 = 271255775326 := by decide +kernel
private theorem b9 : blockEstimate 3127 645 1588 471 = 502291998601 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 3127 645 2059 236 = 293617106670 := by decide +kernel
private theorem b11 : blockEstimate 3127 645 2295 236 = 298996059262 := by decide +kernel
private theorem b12 : blockEstimate 3127 645 2059 472 = 592613165932 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 3127 645 1588 943 = 1094905164533 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 3127 645 645 1886 = 1424308517762 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 3127 645 2531 235 = 286223181240 := by decide +kernel
private theorem b16 : blockEstimate 3127 645 2766 236 = 258963781642 := by decide +kernel
private theorem b17 : blockEstimate 3127 645 2531 471 = 545186962882 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 3127 645 3002 236 = 213693989080 := by decide +kernel
private theorem b19 : blockEstimate 3127 645 3238 236 = 158502494972 := by decide +kernel
private theorem b20 : blockEstimate 3127 645 3002 472 = 372196484052 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 3127 645 2531 943 = 917383446934 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 3127 645 3474 235 = 104068706121 := by decide +kernel
private theorem b23 : blockEstimate 3127 645 3709 236 = 57468021964 := by decide +kernel
private theorem b24 : blockEstimate 3127 645 3474 471 = 161536728085 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 3127 645 3945 236 = 22343831236 := by decide +kernel
private theorem b26 : blockEstimate 3127 645 4181 236 = 3368043910 := by decide +kernel
private theorem b27 : blockEstimate 3127 645 3945 472 = 25711875146 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 3127 645 3474 943 = 187248603231 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 3127 645 2531 1886 = 1104632050165 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 3127 645 645 3772 = 2528940567927 := block_append b14 b29 rfl rfl rfl
private theorem receipt : momentEstimate 3127 645 = 2528940567927 := b30
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=2237) (B:=3127) (J:=645) (N:=325236093878272) (M:=2528940567927)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row10

namespace Row11
def bank (w : ℕ) : P1_7.Bank := ⟨⟨3627,5068,1048,w⟩,1387348936359936,17465162298552⟩
private theorem b0 : blockEstimate 5068 1048 1048 191 = 5810198608 := by decide +kernel
private theorem b1 : blockEstimate 5068 1048 1239 191 = 38968800976 := by decide +kernel
private theorem b2 : blockEstimate 5068 1048 1048 382 = 44778999584 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 5068 1048 1430 191 = 101441236641 := by decide +kernel
private theorem b4 : blockEstimate 5068 1048 1621 191 = 189234915520 := by decide +kernel
private theorem b5 : blockEstimate 5068 1048 1430 382 = 290676152161 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 5068 1048 1048 764 = 335455151745 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 5068 1048 1812 191 = 298357247530 := by decide +kernel
private theorem b8 : blockEstimate 5068 1048 2003 191 = 424196559585 := by decide +kernel
private theorem b9 : blockEstimate 5068 1048 1812 382 = 722553807115 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 5068 1048 2194 191 = 549934563814 := by decide +kernel
private theorem b11 : blockEstimate 5068 1048 2385 192 = 665334275456 := by decide +kernel
private theorem b12 : blockEstimate 5068 1048 2194 383 = 1215268839270 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 5068 1048 1812 765 = 1937822646385 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 5068 1048 1048 1529 = 2273277798130 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 5068 1048 2577 191 = 759120980636 := by decide +kernel
private theorem b16 : blockEstimate 5068 1048 2768 191 = 841474941124 := by decide +kernel
private theorem b17 : blockEstimate 5068 1048 2577 382 = 1600595921760 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 5068 1048 2959 191 = 909210308254 := by decide +kernel
private theorem b19 : blockEstimate 5068 1048 3150 191 = 962327082026 := by decide +kernel
private theorem b20 : blockEstimate 5068 1048 2959 382 = 1871537390280 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 5068 1048 2577 764 = 3472133312040 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 5068 1048 3341 191 = 1000825262440 := by decide +kernel
private theorem b23 : blockEstimate 5068 1048 3532 191 = 1024704849496 := by decide +kernel
private theorem b24 : blockEstimate 5068 1048 3341 382 = 2025530111936 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 5068 1048 3723 191 = 1033965843194 := by decide +kernel
private theorem b26 : blockEstimate 5068 1048 3914 192 = 1033953815360 := by decide +kernel
private theorem b27 : blockEstimate 5068 1048 3723 383 = 2067919658554 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 5068 1048 3341 765 = 4093449770490 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 5068 1048 2577 1529 = 7565583082530 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 5068 1048 1048 3058 = 9838860880660 := block_append b14 b29 rfl rfl rfl
private theorem b31 : blockEstimate 5068 1048 4106 191 = 1008488994190 := by decide +kernel
private theorem b32 : blockEstimate 5068 1048 4297 191 = 973817670676 := by decide +kernel
private theorem b33 : blockEstimate 5068 1048 4106 382 = 1982306664866 := block_append b31 b32 rfl rfl rfl
private theorem b34 : blockEstimate 5068 1048 4488 191 = 924527753804 := by decide +kernel
private theorem b35 : blockEstimate 5068 1048 4679 191 = 860619243574 := by decide +kernel
private theorem b36 : blockEstimate 5068 1048 4488 382 = 1785146997378 := block_append b34 b35 rfl rfl rfl
private theorem b37 : blockEstimate 5068 1048 4106 764 = 3767453662244 := block_append b33 b36 rfl rfl rfl
private theorem b38 : blockEstimate 5068 1048 4870 191 = 782092139986 := by decide +kernel
private theorem b39 : blockEstimate 5068 1048 5061 191 = 690608892203 := by decide +kernel
private theorem b40 : blockEstimate 5068 1048 4870 382 = 1472701032189 := block_append b38 b39 rfl rfl rfl
private theorem b41 : blockEstimate 5068 1048 5252 191 = 594449513998 := by decide +kernel
private theorem b42 : blockEstimate 5068 1048 5443 192 = 500554179339 := by decide +kernel
private theorem b43 : blockEstimate 5068 1048 5252 383 = 1095003693337 := block_append b41 b42 rfl rfl rfl
private theorem b44 : blockEstimate 5068 1048 4870 765 = 2567704725526 := block_append b40 b43 rfl rfl rfl
private theorem b45 : blockEstimate 5068 1048 4106 1529 = 6335158387770 := block_append b37 b44 rfl rfl rfl
private theorem b46 : blockEstimate 5068 1048 5635 191 = 404005264943 := by decide +kernel
private theorem b47 : blockEstimate 5068 1048 5826 191 = 315324859101 := by decide +kernel
private theorem b48 : blockEstimate 5068 1048 5635 382 = 719330124044 := block_append b46 b47 rfl rfl rfl
private theorem b49 : blockEstimate 5068 1048 6017 191 = 233804433629 := by decide +kernel
private theorem b50 : blockEstimate 5068 1048 6208 191 = 161249296737 := by decide +kernel
private theorem b51 : blockEstimate 5068 1048 6017 382 = 395053730366 := block_append b49 b50 rfl rfl rfl
private theorem b52 : blockEstimate 5068 1048 5635 764 = 1114383854410 := block_append b48 b51 rfl rfl rfl
private theorem b53 : blockEstimate 5068 1048 6399 191 = 100523504584 := by decide +kernel
private theorem b54 : blockEstimate 5068 1048 6590 191 = 53075859448 := by decide +kernel
private theorem b55 : blockEstimate 5068 1048 6399 382 = 153599364032 := block_append b53 b54 rfl rfl rfl
private theorem b56 : blockEstimate 5068 1048 6781 191 = 20154050176 := by decide +kernel
private theorem b57 : blockEstimate 5068 1048 6972 192 = 3005761504 := by decide +kernel
private theorem b58 : blockEstimate 5068 1048 6781 383 = 23159811680 := block_append b56 b57 rfl rfl rfl
private theorem b59 : blockEstimate 5068 1048 6399 765 = 176759175712 := block_append b55 b58 rfl rfl rfl
private theorem b60 : blockEstimate 5068 1048 5635 1529 = 1291143030122 := block_append b52 b59 rfl rfl rfl
private theorem b61 : blockEstimate 5068 1048 4106 3058 = 7626301417892 := block_append b45 b60 rfl rfl rfl
private theorem b62 : blockEstimate 5068 1048 1048 6116 = 17465162298552 := block_append b30 b61 rfl rfl rfl
private theorem receipt : momentEstimate 5068 1048 = 17465162298552 := b62
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=3627) (B:=5068) (J:=1048) (N:=1387348936359936) (M:=17465162298552)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row11

namespace Row13
def bank (w : ℕ) : P1_7.Bank := ⟨⟨4148,5796,1200,w⟩,2076785410310144,29899329427534⟩
private theorem b0 : blockEstimate 5796 1200 1200 218 = 9861229455 := by decide +kernel
private theorem b1 : blockEstimate 5796 1200 1418 219 = 66729594336 := by decide +kernel
private theorem b2 : blockEstimate 5796 1200 1200 437 = 76590823791 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 5796 1200 1637 218 = 173032738989 := by decide +kernel
private theorem b4 : blockEstimate 5796 1200 1855 219 = 324414994095 := by decide +kernel
private theorem b5 : blockEstimate 5796 1200 1637 437 = 497447733084 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 5796 1200 1200 874 = 574038556875 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 5796 1200 2074 218 = 509244505896 := by decide +kernel
private theorem b8 : blockEstimate 5796 1200 2292 219 = 727491294625 := by decide +kernel
private theorem b9 : blockEstimate 5796 1200 2074 437 = 1236735800521 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 5796 1200 2511 219 = 943896109954 := by decide +kernel
private theorem b11 : blockEstimate 5796 1200 2730 219 = 1136053583050 := by decide +kernel
private theorem b12 : blockEstimate 5796 1200 2511 438 = 2079949693004 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 5796 1200 2074 875 = 3316685493525 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 5796 1200 1200 1749 = 3890724050400 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 5796 1200 2949 218 = 1296690823156 := by decide +kernel
private theorem b16 : blockEstimate 5796 1200 3167 219 = 1444090915090 := by decide +kernel
private theorem b17 : blockEstimate 5796 1200 2949 437 = 2740781738246 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 5796 1200 3386 218 = 1553322470394 := by decide +kernel
private theorem b19 : blockEstimate 5796 1200 3604 219 = 1651671296308 := by decide +kernel
private theorem b20 : blockEstimate 5796 1200 3386 437 = 3204993766702 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 5796 1200 2949 874 = 5945775504948 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 5796 1200 3823 218 = 1709955874348 := by decide +kernel
private theorem b23 : blockEstimate 5796 1200 4041 219 = 1758794726704 := by decide +kernel
private theorem b24 : blockEstimate 5796 1200 3823 437 = 3468750601052 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 5796 1200 4260 219 = 1774692647140 := by decide +kernel
private theorem b26 : blockEstimate 5796 1200 4479 219 = 1765361259058 := by decide +kernel
private theorem b27 : blockEstimate 5796 1200 4260 438 = 3540053906198 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 5796 1200 3823 875 = 7008804507250 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 5796 1200 2949 1749 = 12954580012198 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 5796 1200 1200 3498 = 16845304062598 := block_append b14 b29 rfl rfl rfl
private theorem b31 : blockEstimate 5796 1200 4698 218 = 1723014047098 := by decide +kernel
private theorem b32 : blockEstimate 5796 1200 4916 219 = 1671340909204 := by decide +kernel
private theorem b33 : blockEstimate 5796 1200 4698 437 = 3394354956302 := block_append b31 b32 rfl rfl rfl
private theorem b34 : blockEstimate 5796 1200 5135 218 = 1579423892268 := by decide +kernel
private theorem b35 : blockEstimate 5796 1200 5353 219 = 1476863608528 := by decide +kernel
private theorem b36 : blockEstimate 5796 1200 5135 437 = 3056287500796 := block_append b34 b35 rfl rfl rfl
private theorem b37 : blockEstimate 5796 1200 4698 874 = 6450642457098 := block_append b33 b36 rfl rfl rfl
private theorem b38 : blockEstimate 5796 1200 5572 218 = 1335835494154 := by decide +kernel
private theorem b39 : blockEstimate 5796 1200 5790 219 = 1184875401498 := by decide +kernel
private theorem b40 : blockEstimate 5796 1200 5572 437 = 2520710895652 := block_append b38 b39 rfl rfl rfl
private theorem b41 : blockEstimate 5796 1200 6009 219 = 1019485500473 := by decide +kernel
private theorem b42 : blockEstimate 5796 1200 6228 219 = 853950403899 := by decide +kernel
private theorem b43 : blockEstimate 5796 1200 6009 438 = 1873435904372 := block_append b41 b42 rfl rfl rfl
private theorem b44 : blockEstimate 5796 1200 5572 875 = 4394146800024 := block_append b40 b43 rfl rfl rfl
private theorem b45 : blockEstimate 5796 1200 4698 1749 = 10844789257122 := block_append b37 b44 rfl rfl rfl
private theorem b46 : blockEstimate 5796 1200 6447 218 = 690015535105 := by decide +kernel
private theorem b47 : blockEstimate 5796 1200 6665 219 = 541017941038 := by decide +kernel
private theorem b48 : blockEstimate 5796 1200 6447 437 = 1231033476143 := block_append b46 b47 rfl rfl rfl
private theorem b49 : blockEstimate 5796 1200 6884 218 = 399298744194 := by decide +kernel
private theorem b50 : blockEstimate 5796 1200 7102 219 = 276643393355 := by decide +kernel
private theorem b51 : blockEstimate 5796 1200 6884 437 = 675942137549 := block_append b49 b50 rfl rfl rfl
private theorem b52 : blockEstimate 5796 1200 6447 874 = 1906975613692 := block_append b48 b51 rfl rfl rfl
private theorem b53 : blockEstimate 5796 1200 7321 218 = 171657239472 := by decide +kernel
private theorem b54 : blockEstimate 5796 1200 7539 219 = 91047585035 := by decide +kernel
private theorem b55 : blockEstimate 5796 1200 7321 437 = 262704824507 := block_append b53 b54 rfl rfl rfl
private theorem b56 : blockEstimate 5796 1200 7758 219 = 34468838085 := by decide +kernel
private theorem b57 : blockEstimate 5796 1200 7977 219 = 5086831530 := by decide +kernel
private theorem b58 : blockEstimate 5796 1200 7758 438 = 39555669615 := block_append b56 b57 rfl rfl rfl
private theorem b59 : blockEstimate 5796 1200 7321 875 = 302260494122 := block_append b55 b58 rfl rfl rfl
private theorem b60 : blockEstimate 5796 1200 6447 1749 = 2209236107814 := block_append b52 b59 rfl rfl rfl
private theorem b61 : blockEstimate 5796 1200 4698 3498 = 13054025364936 := block_append b45 b60 rfl rfl rfl
private theorem b62 : blockEstimate 5796 1200 1200 6996 = 29899329427534 := block_append b30 b61 rfl rfl rfl
private theorem receipt : momentEstimate 5796 1200 = 29899329427534 := b62
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=4148) (B:=5796) (J:=1200) (N:=2076785410310144) (M:=29899329427534)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row13

namespace Row14
def bank (w : ℕ) : P1_7.Bank := ⟨⟨4769,6663,1379,w⟩,3154517829877760,52193807912618⟩
private theorem b0 : blockEstimate 6663 1379 1379 251 = 17270974413 := by decide +kernel
private theorem b1 : blockEstimate 6663 1379 1630 251 = 116084766861 := by decide +kernel
private theorem b2 : blockEstimate 6663 1379 1379 502 = 133355741274 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 6663 1379 1881 251 = 302377463841 := by decide +kernel
private theorem b4 : blockEstimate 6663 1379 2132 252 = 567102396735 := by decide +kernel
private theorem b5 : blockEstimate 6663 1379 1881 503 = 869479860576 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 6663 1379 1379 1005 = 1002835601850 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 6663 1379 2384 251 = 891178403568 := by decide +kernel
private theorem b8 : blockEstimate 6663 1379 2635 251 = 1266832532517 := by decide +kernel
private theorem b9 : blockEstimate 6663 1379 2384 502 = 2158010936085 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 6663 1379 2886 251 = 1642360250430 := by decide +kernel
private theorem b11 : blockEstimate 6663 1379 3137 252 = 1984391792460 := by decide +kernel
private theorem b12 : blockEstimate 6663 1379 2886 503 = 3626752042890 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 6663 1379 2384 1005 = 5784762978975 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 6663 1379 1379 2010 = 6787598580825 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 6663 1379 3389 251 = 2266884602760 := by decide +kernel
private theorem b16 : blockEstimate 6663 1379 3640 251 = 2512972178850 := by decide +kernel
private theorem b17 : blockEstimate 6663 1379 3389 502 = 4779856781610 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 6663 1379 3891 251 = 2715415182180 := by decide +kernel
private theorem b19 : blockEstimate 6663 1379 4142 252 = 2885923947060 := by decide +kernel
private theorem b20 : blockEstimate 6663 1379 3891 503 = 5601339129240 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 6663 1379 3389 1005 = 10381195910850 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 6663 1379 4394 251 = 2989738963110 := by decide +kernel
private theorem b23 : blockEstimate 6663 1379 4645 252 = 3073354241580 := by decide +kernel
private theorem b24 : blockEstimate 6663 1379 4394 503 = 6063093204690 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 6663 1379 4897 251 = 3088788229200 := by decide +kernel
private theorem b26 : blockEstimate 6663 1379 5148 252 = 3084811716420 := by decide +kernel
private theorem b27 : blockEstimate 6663 1379 4897 503 = 6173599945620 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 6663 1379 4394 1006 = 12236693150310 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 6663 1379 3389 2011 = 22617889061160 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 6663 1379 1379 4021 = 29405487641985 := block_append b14 b29 rfl rfl rfl
private theorem b31 : blockEstimate 6663 1379 5400 251 = 3012562980450 := by decide +kernel
private theorem b32 : blockEstimate 6663 1379 5651 251 = 2908972326180 := by decide +kernel
private theorem b33 : blockEstimate 6663 1379 5400 502 = 5921535306630 := block_append b31 b32 rfl rfl rfl
private theorem b34 : blockEstimate 6663 1379 5902 251 = 2761737099150 := by decide +kernel
private theorem b35 : blockEstimate 6663 1379 6153 252 = 2580659697420 := by decide +kernel
private theorem b36 : blockEstimate 6663 1379 5902 503 = 5342396796570 := block_append b34 b35 rfl rfl rfl
private theorem b37 : blockEstimate 6663 1379 5400 1005 = 11263932103200 := block_append b33 b36 rfl rfl rfl
private theorem b38 : blockEstimate 6663 1379 6405 251 = 2335311279000 := by decide +kernel
private theorem b39 : blockEstimate 6663 1379 6656 251 = 2062055121546 := by decide +kernel
private theorem b40 : blockEstimate 6663 1379 6405 502 = 4397366400546 := block_append b38 b39 rfl rfl rfl
private theorem b41 : blockEstimate 6663 1379 6907 251 = 1774993589321 := by decide +kernel
private theorem b42 : blockEstimate 6663 1379 7158 252 = 1493027364980 := by decide +kernel
private theorem b43 : blockEstimate 6663 1379 6907 503 = 3268020954301 := block_append b41 b42 rfl rfl rfl
private theorem b44 : blockEstimate 6663 1379 6405 1005 = 7665387354847 := block_append b40 b43 rfl rfl rfl
private theorem b45 : blockEstimate 6663 1379 5400 2010 = 18929319458047 := block_append b37 b44 rfl rfl rfl
private theorem b46 : blockEstimate 6663 1379 7410 251 = 1206849016557 := by decide +kernel
private theorem b47 : blockEstimate 6663 1379 7661 251 = 942110616154 := by decide +kernel
private theorem b48 : blockEstimate 6663 1379 7410 502 = 2148959632711 := block_append b46 b47 rfl rfl rfl
private theorem b49 : blockEstimate 6663 1379 7912 251 = 698726242200 := by decide +kernel
private theorem b50 : blockEstimate 6663 1379 8163 252 = 483609291333 := by decide +kernel
private theorem b51 : blockEstimate 6663 1379 7912 503 = 1182335533533 := block_append b49 b50 rfl rfl rfl
private theorem b52 : blockEstimate 6663 1379 7410 1005 = 3331295166244 := block_append b48 b51 rfl rfl rfl
private theorem b53 : blockEstimate 6663 1379 8415 251 = 300061026951 := by decide +kernel
private theorem b54 : blockEstimate 6663 1379 8666 252 = 158863748631 := by decide +kernel
private theorem b55 : blockEstimate 6663 1379 8415 503 = 458924775582 := block_append b53 b54 rfl rfl rfl
private theorem b56 : blockEstimate 6663 1379 8918 251 = 59895274866 := by decide +kernel
private theorem b57 : blockEstimate 6663 1379 9169 252 = 8885595894 := by decide +kernel
private theorem b58 : blockEstimate 6663 1379 8918 503 = 68780870760 := block_append b56 b57 rfl rfl rfl
private theorem b59 : blockEstimate 6663 1379 8415 1006 = 527705646342 := block_append b55 b58 rfl rfl rfl
private theorem b60 : blockEstimate 6663 1379 7410 2011 = 3859000812586 := block_append b52 b59 rfl rfl rfl
private theorem b61 : blockEstimate 6663 1379 5400 4021 = 22788320270633 := block_append b45 b60 rfl rfl rfl
private theorem b62 : blockEstimate 6663 1379 1379 8042 = 52193807912618 := block_append b30 b61 rfl rfl rfl
private theorem receipt : momentEstimate 6663 1379 = 52193807912618 := b62
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=4769) (B:=6663) (J:=1379) (N:=3154517829877760) (M:=52193807912618)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row14

namespace Row17
def bank (w : ℕ) : P1_7.Bank := ⟨⟨452,630,132,w⟩,2732591153152,4263979417⟩
private theorem b0 : blockEstimate 630 132 132 190 = 552203365 := by decide +kernel
private theorem b1 : blockEstimate 630 132 322 191 = 1850862580 := by decide +kernel
private theorem b2 : blockEstimate 630 132 132 381 = 2403065945 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 630 132 513 190 = 1541385543 := by decide +kernel
private theorem b4 : blockEstimate 630 132 703 191 = 319527929 := by decide +kernel
private theorem b5 : blockEstimate 630 132 513 381 = 1860913472 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 630 132 132 762 = 4263979417 := block_append b2 b5 rfl rfl rfl
private theorem receipt : momentEstimate 630 132 = 4263979417 := b6
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=452) (B:=630) (J:=132) (N:=2732591153152) (M:=4263979417)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row17

namespace Row18
def bank (w : ℕ) : P1_7.Bank := ⟨⟨513,715,150,w⟩,3993643515904,7069825871⟩
private theorem b0 : blockEstimate 715 150 150 216 = 918326130 := by decide +kernel
private theorem b1 : blockEstimate 715 150 366 216 = 3059098128 := by decide +kernel
private theorem b2 : blockEstimate 715 150 150 432 = 3977424258 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 715 150 582 216 = 2562255951 := by decide +kernel
private theorem b4 : blockEstimate 715 150 798 217 = 530145662 := by decide +kernel
private theorem b5 : blockEstimate 715 150 582 433 = 3092401613 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 715 150 150 865 = 7069825871 := block_append b2 b5 rfl rfl rfl
private theorem receipt : momentEstimate 715 150 = 7069825871 := b6
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=513) (B:=715) (J:=150) (N:=3993643515904) (M:=7069825871)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row18

namespace Row22
def bank (w : ℕ) : P1_7.Bank := ⟨⟨590,822,175,w⟩,6134305914880,12472818008⟩
private theorem b0 : blockEstimate 822 175 175 249 = 1616248700 := by decide +kernel
private theorem b1 : blockEstimate 822 175 424 249 = 5411029624 := by decide +kernel
private theorem b2 : blockEstimate 822 175 175 498 = 7027278324 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 822 175 673 249 = 4516200640 := by decide +kernel
private theorem b4 : blockEstimate 822 175 922 250 = 929339044 := by decide +kernel
private theorem b5 : blockEstimate 822 175 673 499 = 5445539684 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 822 175 175 997 = 12472818008 := block_append b2 b5 rfl rfl rfl
private theorem receipt : momentEstimate 822 175 = 12472818008 := b6
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=590) (B:=822) (J:=175) (N:=6134305914880) (M:=12472818008)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row22

namespace Row23
def bank (w : ℕ) : P1_7.Bank := ⟨⟨759,1057,224,w⟩,12986430259200,33902411752⟩
private theorem b0 : blockEstimate 1057 224 224 160 = 652223880 := by decide +kernel
private theorem b1 : blockEstimate 1057 224 384 160 = 3743461920 := by decide +kernel
private theorem b2 : blockEstimate 1057 224 224 320 = 4395685800 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1057 224 544 160 = 6751998000 := by decide +kernel
private theorem b4 : blockEstimate 1057 224 704 160 = 7955838000 := by decide +kernel
private theorem b5 : blockEstimate 1057 224 544 320 = 14707836000 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1057 224 224 640 = 19103521800 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1057 224 864 160 = 7316478000 := by decide +kernel
private theorem b8 : blockEstimate 1057 224 1024 160 = 4962842938 := by decide +kernel
private theorem b9 : blockEstimate 1057 224 864 320 = 12279320938 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1057 224 1184 160 = 2168372977 := by decide +kernel
private theorem b11 : blockEstimate 1057 224 1344 161 = 351196037 := by decide +kernel
private theorem b12 : blockEstimate 1057 224 1184 321 = 2519569014 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1057 224 864 641 = 14798889952 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1057 224 224 1281 = 33902411752 := block_append b6 b13 rfl rfl rfl
private theorem receipt : momentEstimate 1057 224 = 33902411752 := b14
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=759) (B:=1057) (J:=224) (N:=12986430259200) (M:=33902411752)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row23

namespace Row27
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1040,1449,307,w⟩,33357674577920,119448313737⟩
private theorem b0 : blockEstimate 1449 307 307 219 = 2281286865 := by decide +kernel
private theorem b1 : blockEstimate 1449 307 526 220 = 13226763154 := by decide +kernel
private theorem b2 : blockEstimate 1449 307 307 439 = 15508050019 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1449 307 746 219 = 23766633506 := by decide +kernel
private theorem b4 : blockEstimate 1449 307 965 220 = 28126447580 := by decide +kernel
private theorem b5 : blockEstimate 1449 307 746 439 = 51893081086 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1449 307 307 878 = 67401131105 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1449 307 1185 219 = 25735793468 := by decide +kernel
private theorem b8 : blockEstimate 1449 307 1404 220 = 17507255980 := by decide +kernel
private theorem b9 : blockEstimate 1449 307 1185 439 = 43243049448 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1449 307 1624 219 = 7584736764 := by decide +kernel
private theorem b11 : blockEstimate 1449 307 1843 220 = 1219396420 := by decide +kernel
private theorem b12 : blockEstimate 1449 307 1624 439 = 8804133184 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1449 307 1185 878 = 52047182632 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1449 307 307 1756 = 119448313737 := block_append b6 b13 rfl rfl rfl
private theorem receipt : momentEstimate 1449 307 = 119448313737 := b14
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1040) (B:=1449) (J:=307) (N:=33357674577920) (M:=119448313737)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row27

namespace Row28
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1410,1965,415,w⟩,82842096762880,402352377812⟩
private theorem b0 : blockEstimate 1965 415 415 148 = 1022523675 := by decide +kernel
private theorem b1 : blockEstimate 1965 415 563 149 = 6665063232 := by decide +kernel
private theorem b2 : blockEstimate 1965 415 415 297 = 7687586907 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 1965 415 712 149 = 16587129533 := by decide +kernel
private theorem b4 : blockEstimate 1965 415 861 149 = 27964546480 := by decide +kernel
private theorem b5 : blockEstimate 1965 415 712 298 = 44551676013 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 1965 415 415 595 = 52239262920 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 1965 415 1010 148 = 36765808352 := by decide +kernel
private theorem b8 : blockEstimate 1965 415 1158 149 = 43327063936 := by decide +kernel
private theorem b9 : blockEstimate 1965 415 1010 297 = 80092872288 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 1965 415 1307 149 = 46915100752 := by decide +kernel
private theorem b11 : blockEstimate 1965 415 1456 149 = 47750924000 := by decide +kernel
private theorem b12 : blockEstimate 1965 415 1307 298 = 94666024752 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 1965 415 1010 595 = 174758897040 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 1965 415 415 1190 = 226998159960 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 1965 415 1605 148 = 45539402272 := by decide +kernel
private theorem b16 : blockEstimate 1965 415 1753 149 = 41206436336 := by decide +kernel
private theorem b17 : blockEstimate 1965 415 1605 297 = 86745838608 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 1965 415 1902 149 = 33870436640 := by decide +kernel
private theorem b19 : blockEstimate 1965 415 2051 149 = 25095404916 := by decide +kernel
private theorem b20 : blockEstimate 1965 415 1902 298 = 58965841556 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 1965 415 1605 595 = 145711680164 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 1965 415 2200 148 = 16443024498 := by decide +kernel
private theorem b23 : blockEstimate 1965 415 2348 149 = 9111641365 := by decide +kernel
private theorem b24 : blockEstimate 1965 415 2200 297 = 25554665863 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 1965 415 2497 149 = 3549363128 := by decide +kernel
private theorem b26 : blockEstimate 1965 415 2646 149 = 538508697 := by decide +kernel
private theorem b27 : blockEstimate 1965 415 2497 298 = 4087871825 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 1965 415 2200 595 = 29642537688 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 1965 415 1605 1190 = 175354217852 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 1965 415 415 2380 = 402352377812 := block_append b14 b29 rfl rfl rfl
private theorem receipt : momentEstimate 1965 415 = 402352377812 := b30
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1410) (B:=1965) (J:=415) (N:=82842096762880) (M:=402352377812)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row28

namespace Row29
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1563,2179,456,w⟩,112047562424320,603796303809⟩
private theorem b0 : blockEstimate 2179 456 456 164 = 1539806455 := by decide +kernel
private theorem b1 : blockEstimate 2179 456 620 165 = 10037790730 := by decide +kernel
private theorem b2 : blockEstimate 2179 456 456 329 = 11577597185 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 2179 456 785 164 = 24775006618 := by decide +kernel
private theorem b4 : blockEstimate 2179 456 949 165 = 41919398950 := by decide +kernel
private theorem b5 : blockEstimate 2179 456 785 329 = 66694405568 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 2179 456 456 658 = 78272002753 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 2179 456 1114 164 = 55124441370 := by decide +kernel
private theorem b8 : blockEstimate 2179 456 1278 165 = 64916642065 := by decide +kernel
private theorem b9 : blockEstimate 2179 456 1114 329 = 120041083435 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 2179 456 1443 165 = 70303952290 := by decide +kernel
private theorem b11 : blockEstimate 2179 456 1608 165 = 71585460265 := by decide +kernel
private theorem b12 : blockEstimate 2179 456 1443 330 = 141889412555 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 2179 456 1114 659 = 261930495990 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 2179 456 456 1317 = 340202498743 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 2179 456 1773 164 = 68361157546 := by decide +kernel
private theorem b16 : blockEstimate 2179 456 1937 165 = 61885436470 := by decide +kernel
private theorem b17 : blockEstimate 2179 456 1773 329 = 130246594016 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 2179 456 2102 165 = 50953234413 := by decide +kernel
private theorem b19 : blockEstimate 2179 456 2267 165 = 37770887065 := by decide +kernel
private theorem b20 : blockEstimate 2179 456 2102 330 = 88724121478 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 2179 456 1773 659 = 218970715494 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 2179 456 2432 164 = 24764143331 := by decide +kernel
private theorem b23 : blockEstimate 2179 456 2596 165 = 13711656734 := by decide +kernel
private theorem b24 : blockEstimate 2179 456 2432 329 = 38475800065 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 2179 456 2761 165 = 5338689428 := by decide +kernel
private theorem b26 : blockEstimate 2179 456 2926 165 = 808600079 := by decide +kernel
private theorem b27 : blockEstimate 2179 456 2761 330 = 6147289507 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 2179 456 2432 659 = 44623089572 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 2179 456 1773 1318 = 263593805066 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 2179 456 456 2635 = 603796303809 := block_append b14 b29 rfl rfl rfl
private theorem receipt : momentEstimate 2179 456 = 603796303809 := b30
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1563) (B:=2179) (J:=456) (N:=112047562424320) (M:=603796303809)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row29

namespace Row31
def bank (w : ℕ) : P1_7.Bank := ⟨⟨3212,4477,943,w⟩,975550719983616,10792945467574⟩
private theorem b0 : blockEstimate 4477 943 943 169 = 3562620555 := by decide +kernel
private theorem b1 : blockEstimate 4477 943 1112 169 = 23865350210 := by decide +kernel
private theorem b2 : blockEstimate 4477 943 943 338 = 27427970765 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 4477 943 1281 169 = 62099675300 := by decide +kernel
private theorem b4 : blockEstimate 4477 943 1450 170 = 116690744565 := by decide +kernel
private theorem b5 : blockEstimate 4477 943 1281 339 = 178790419865 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 4477 943 943 677 = 206218390630 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 4477 943 1620 169 = 183003278822 := by decide +kernel
private theorem b8 : blockEstimate 4477 943 1789 170 = 261967639536 := by decide +kernel
private theorem b9 : blockEstimate 4477 943 1620 339 = 444970918358 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 4477 943 1959 169 = 338765363144 := by decide +kernel
private theorem b11 : blockEstimate 4477 943 2128 170 = 410890464440 := by decide +kernel
private theorem b12 : blockEstimate 4477 943 1959 339 = 749655827584 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 4477 943 1620 678 = 1194626745942 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 4477 943 943 1355 = 1400845136572 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 4477 943 2298 169 = 469023555728 := by decide +kernel
private theorem b16 : blockEstimate 4477 943 2467 169 = 520264046120 := by decide +kernel
private theorem b17 : blockEstimate 4477 943 2298 338 = 989287601848 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 4477 943 2636 169 = 562391521120 := by decide +kernel
private theorem b19 : blockEstimate 4477 943 2805 170 = 599009212680 := by decide +kernel
private theorem b20 : blockEstimate 4477 943 2636 339 = 1161400733800 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 4477 943 2298 677 = 2150688335648 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 4477 943 2975 169 = 619421732488 := by decide +kernel
private theorem b23 : blockEstimate 4477 943 3144 170 = 637934358840 := by decide +kernel
private theorem b24 : blockEstimate 4477 943 2975 339 = 1257356091328 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 4477 943 3314 169 = 639783870544 := by decide +kernel
private theorem b26 : blockEstimate 4477 943 3483 170 = 639974460840 := by decide +kernel
private theorem b27 : blockEstimate 4477 943 3314 339 = 1279758331384 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 4477 943 2975 678 = 2537114422712 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 4477 943 2298 1355 = 4687802758360 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 4477 943 943 2710 = 6088647894932 := block_append b14 b29 rfl rfl rfl
private theorem b31 : blockEstimate 4477 943 3653 169 = 623477935288 := by decide +kernel
private theorem b32 : blockEstimate 4477 943 3822 169 = 601652533040 := by decide +kernel
private theorem b33 : blockEstimate 4477 943 3653 338 = 1225130468328 := block_append b31 b32 rfl rfl rfl
private theorem b34 : blockEstimate 4477 943 3991 169 = 570714115400 := by decide +kernel
private theorem b35 : blockEstimate 4477 943 4160 170 = 533665367480 := by decide +kernel
private theorem b36 : blockEstimate 4477 943 3991 339 = 1104379482880 := block_append b34 b35 rfl rfl rfl
private theorem b37 : blockEstimate 4477 943 3653 677 = 2329509951208 := block_append b33 b36 rfl rfl rfl
private theorem b38 : blockEstimate 4477 943 4330 169 = 481182673026 := by decide +kernel
private theorem b39 : blockEstimate 4477 943 4499 170 = 426823467859 := by decide +kernel
private theorem b40 : blockEstimate 4477 943 4330 339 = 908006140885 := block_append b38 b39 rfl rfl rfl
private theorem b41 : blockEstimate 4477 943 4669 169 = 365069689660 := by decide +kernel
private theorem b42 : blockEstimate 4477 943 4838 170 = 307622394144 := by decide +kernel
private theorem b43 : blockEstimate 4477 943 4669 339 = 672692083804 := block_append b41 b42 rfl rfl rfl
private theorem b44 : blockEstimate 4477 943 4330 678 = 1580698224689 := block_append b40 b43 rfl rfl rfl
private theorem b45 : blockEstimate 4477 943 3653 1355 = 3910208175897 := block_append b37 b44 rfl rfl rfl
private theorem b46 : blockEstimate 4477 943 5008 169 = 248155894700 := by decide +kernel
private theorem b47 : blockEstimate 4477 943 5177 169 = 193760525287 := by decide +kernel
private theorem b48 : blockEstimate 4477 943 5008 338 = 441916419987 := block_append b46 b47 rfl rfl rfl
private theorem b49 : blockEstimate 4477 943 5346 169 = 143730501058 := by decide +kernel
private theorem b50 : blockEstimate 4477 943 5515 170 = 99683768785 := by decide +kernel
private theorem b51 : blockEstimate 4477 943 5346 339 = 243414269843 := block_append b49 b50 rfl rfl rfl
private theorem b52 : blockEstimate 4477 943 5008 677 = 685330689830 := block_append b48 b51 rfl rfl rfl
private theorem b53 : blockEstimate 4477 943 5685 169 = 61761249443 := by decide +kernel
private theorem b54 : blockEstimate 4477 943 5854 170 = 32789783207 := by decide +kernel
private theorem b55 : blockEstimate 4477 943 5685 339 = 94551032650 := block_append b53 b54 rfl rfl rfl
private theorem b56 : blockEstimate 4477 943 6024 169 = 12359093128 := by decide +kernel
private theorem b57 : blockEstimate 4477 943 6193 170 = 1848581137 := by decide +kernel
private theorem b58 : blockEstimate 4477 943 6024 339 = 14207674265 := block_append b56 b57 rfl rfl rfl
private theorem b59 : blockEstimate 4477 943 5685 678 = 108758706915 := block_append b55 b58 rfl rfl rfl
private theorem b60 : blockEstimate 4477 943 5008 1355 = 794089396745 := block_append b52 b59 rfl rfl rfl
private theorem b61 : blockEstimate 4477 943 3653 2710 = 4704297572642 := block_append b45 b60 rfl rfl rfl
private theorem b62 : blockEstimate 4477 943 943 5420 = 10792945467574 := block_append b30 b61 rfl rfl rfl
private theorem receipt : momentEstimate 4477 943 = 10792945467574 := b62
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=3212) (B:=4477) (J:=943) (N:=975550719983616) (M:=10792945467574)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row31

namespace Row33
def bank (w : ℕ) : P1_7.Bank := ⟨⟨2790,3888,821,w⟩,640622005059584,6152853221308⟩
private theorem b0 : blockEstimate 3888 821 821 147 = 2041425309 := by decide +kernel
private theorem b1 : blockEstimate 3888 821 968 147 = 13653842601 := by decide +kernel
private theorem b2 : blockEstimate 3888 821 821 294 = 15695267910 := block_append b0 b1 rfl rfl rfl
private theorem b3 : blockEstimate 3888 821 1115 147 = 35510546568 := by decide +kernel
private theorem b4 : blockEstimate 3888 821 1262 147 = 66210690567 := by decide +kernel
private theorem b5 : blockEstimate 3888 821 1115 294 = 101721237135 := block_append b3 b4 rfl rfl rfl
private theorem b6 : blockEstimate 3888 821 821 588 = 117416505045 := block_append b2 b5 rfl rfl rfl
private theorem b7 : blockEstimate 3888 821 1409 147 = 104353427955 := by decide +kernel
private theorem b8 : blockEstimate 3888 821 1556 147 = 148423629504 := by decide +kernel
private theorem b9 : blockEstimate 3888 821 1409 294 = 252777057459 := block_append b7 b8 rfl rfl rfl
private theorem b10 : blockEstimate 3888 821 1703 147 = 193110957795 := by decide +kernel
private theorem b11 : blockEstimate 3888 821 1850 148 = 234616789470 := by decide +kernel
private theorem b12 : blockEstimate 3888 821 1703 295 = 427727747265 := block_append b10 b11 rfl rfl rfl
private theorem b13 : blockEstimate 3888 821 1409 589 = 680504804724 := block_append b9 b12 rfl rfl rfl
private theorem b14 : blockEstimate 3888 821 821 1177 = 797921309769 := block_append b6 b13 rfl rfl rfl
private theorem b15 : blockEstimate 3888 821 1998 147 = 267700275570 := by decide +kernel
private theorem b16 : blockEstimate 3888 821 2145 147 = 297017443569 := by decide +kernel
private theorem b17 : blockEstimate 3888 821 1998 294 = 564717719139 := block_append b15 b16 rfl rfl rfl
private theorem b18 : blockEstimate 3888 821 2292 147 = 321112407756 := by decide +kernel
private theorem b19 : blockEstimate 3888 821 2439 147 = 339985168131 := by decide +kernel
private theorem b20 : blockEstimate 3888 821 2292 294 = 661097575887 := block_append b18 b19 rfl rfl rfl
private theorem b21 : blockEstimate 3888 821 1998 588 = 1225815295026 := block_append b17 b20 rfl rfl rfl
private theorem b22 : blockEstimate 3888 821 2586 147 = 353635724694 := by decide +kernel
private theorem b23 : blockEstimate 3888 821 2733 147 = 362064077445 := by decide +kernel
private theorem b24 : blockEstimate 3888 821 2586 294 = 715699802139 := block_append b22 b23 rfl rfl rfl
private theorem b25 : blockEstimate 3888 821 2880 147 = 365270226384 := by decide +kernel
private theorem b26 : blockEstimate 3888 821 3027 148 = 365706421506 := by decide +kernel
private theorem b27 : blockEstimate 3888 821 2880 295 = 730976647890 := block_append b25 b26 rfl rfl rfl
private theorem b28 : blockEstimate 3888 821 2586 589 = 1446676450029 := block_append b24 b27 rfl rfl rfl
private theorem b29 : blockEstimate 3888 821 1998 1177 = 2672491745055 := block_append b21 b28 rfl rfl rfl
private theorem b30 : blockEstimate 3888 821 821 2354 = 3470413054824 := block_append b14 b29 rfl rfl rfl
private theorem b31 : blockEstimate 3888 821 3175 147 = 355948789539 := by decide +kernel
private theorem b32 : blockEstimate 3888 821 3322 147 = 343452801846 := by decide +kernel
private theorem b33 : blockEstimate 3888 821 3175 294 = 699401591385 := block_append b31 b32 rfl rfl rfl
private theorem b34 : blockEstimate 3888 821 3469 147 = 325734610341 := by decide +kernel
private theorem b35 : blockEstimate 3888 821 3616 147 = 302794215024 := by decide +kernel
private theorem b36 : blockEstimate 3888 821 3469 294 = 628528825365 := block_append b34 b35 rfl rfl rfl
private theorem b37 : blockEstimate 3888 821 3175 588 = 1327930416750 := block_append b33 b36 rfl rfl rfl
private theorem b38 : blockEstimate 3888 821 3763 147 = 274633763623 := by decide +kernel
private theorem b39 : blockEstimate 3888 821 3910 147 = 242232171846 := by decide +kernel
private theorem b40 : blockEstimate 3888 821 3763 294 = 516865935469 := block_append b38 b39 rfl rfl rfl
private theorem b41 : blockEstimate 3888 821 4057 147 = 208501454246 := by decide +kernel
private theorem b42 : blockEstimate 3888 821 4204 148 = 175833186601 := by decide +kernel
private theorem b43 : blockEstimate 3888 821 4057 295 = 384334640847 := block_append b41 b42 rfl rfl rfl
private theorem b44 : blockEstimate 3888 821 3763 589 = 901200576316 := block_append b40 b43 rfl rfl rfl
private theorem b45 : blockEstimate 3888 821 3175 1177 = 2229130993066 := block_append b37 b44 rfl rfl rfl
private theorem b46 : blockEstimate 3888 821 4352 147 = 141700298807 := by decide +kernel
private theorem b47 : blockEstimate 3888 821 4499 147 = 110631859090 := by decide +kernel
private theorem b48 : blockEstimate 3888 821 4352 294 = 252332157897 := block_append b46 b47 rfl rfl rfl
private theorem b49 : blockEstimate 3888 821 4646 147 = 82054305421 := by decide +kernel
private theorem b50 : blockEstimate 3888 821 4793 148 = 56936741598 := by decide +kernel
private theorem b51 : blockEstimate 3888 821 4646 295 = 138991047019 := block_append b49 b50 rfl rfl rfl
private theorem b52 : blockEstimate 3888 821 4352 589 = 391323204916 := block_append b48 b51 rfl rfl rfl
private theorem b53 : blockEstimate 3888 821 4941 147 = 35223970104 := by decide +kernel
private theorem b54 : blockEstimate 3888 821 5088 147 = 18615697372 := by decide +kernel
private theorem b55 : blockEstimate 3888 821 4941 294 = 53839667476 := block_append b53 b54 rfl rfl rfl
private theorem b56 : blockEstimate 3888 821 5235 147 = 7082914551 := by decide +kernel
private theorem b57 : blockEstimate 3888 821 5382 148 = 1063386475 := by decide +kernel
private theorem b58 : blockEstimate 3888 821 5235 295 = 8146301026 := block_append b56 b57 rfl rfl rfl
private theorem b59 : blockEstimate 3888 821 4941 589 = 61985968502 := block_append b55 b58 rfl rfl rfl
private theorem b60 : blockEstimate 3888 821 4352 1178 = 453309173418 := block_append b52 b59 rfl rfl rfl
private theorem b61 : blockEstimate 3888 821 3175 2355 = 2682440166484 := block_append b45 b60 rfl rfl rfl
private theorem b62 : blockEstimate 3888 821 821 4709 = 6152853221308 := block_append b30 b61 rfl rfl rfl
private theorem receipt : momentEstimate 3888 821 = 6152853221308 := b62
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=2790) (B:=3888) (J:=821) (N:=640622005059584) (M:=6152853221308)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row33

end KShort
